"""Shard an all-hyperoval cover by incidence degree and parity support."""

import argparse
import json
from pathlib import Path
from time import monotonic

from pysat.card import CardEnc, EncType
from pysat.solvers import Minisat22

from orbits import Action, permute
from pg4_degrees import constrained_degrees, parity_context
from pg4_mixed_csp import SearchSpace
from pg4_mixed_orbits import stabilizer
from pg4_regular_quartets import local_domains
from rectangle import cover_failure, mask_of, members, parse_statement
from sat_backend import audit_clauses, solve
from setcover import _formula
from subset_csp import IndexedPatterns, search


def mask_orbits(domain, mappings):
    pending = set(domain)
    while pending:
        lead = min(pending)
        pending.remove(lead)
        queue = [lead]
        for current in queue:
            for perm in mappings:
                image = permute(current,perm)
                if image not in domain:
                    raise ValueError('symmetry failed to preserve the degree domain')
                if image in pending:
                    pending.remove(image)
                    queue.append(image)
        yield lead,len(queue)


def pattern_shard(problem, support, generators):
    allowed = {}
    for row, col in constrained_degrees(problem.rows,((3,)*21,(3,)*21),14,parity_supports=(support,)):
        bit = mask_of(i for i,degree in enumerate(row) if degree>=5)
        allowed[bit] = (row,col)
    if len(allowed)<2:
        return [(s,1) for s in allowed],allowed
    fixing, order, _ = stabilizer(support,generators)
    orbits = list(mask_orbits(allowed,fixing))
    if any(order % size for _,size in orbits):
        raise ValueError('degree orbit length does not divide the stabilizer order')
    return orbits,allowed


def solve_degrees_sat(space, rows, cols, seconds):
    problem=space.problem
    clauses,decode=_formula(problem.rows,problem.cols,problem.limit,space.hyperovals,750000)
    top=max(abs(x) for c in clauses for x in c)
    for side,axis in enumerate((rows,cols)):
        for i,degree in enumerate(axis):
            choices=[x+1 for x in members(space.eligible[side][i])]
            equal=CardEnc.equals(lits=choices,bound=degree,top_id=top,encoding=EncType.seqcounter)
            clauses.extend(equal.clauses)
            top=max(top,equal.nv)
            if degree!=3:
                continue
            options=[]
            for pattern in space.choice(side,i,3,space.residual((),side,i)):
                top+=1
                options.append(top)
                clauses.extend([-top,x+1] for x in members(pattern))
            clauses.append(options)
    sat,model=solve(clauses,seconds,solver_type=Minisat22)
    witness=None
    if sat:
        audit_clauses(clauses,model)
        witness=decode(model)
    return {True:'SAT_MODEL',False:'RESTRICTED_CNF_UNSAT',None:'TIMEOUT'}[sat],witness,len(clauses)


def run(problem, actions, shard, seconds, case_seconds, skip, backend):
    generators = [a.row for a in actions]
    _, _, supports = parity_context(problem.rows)
    parity_classes = list(mask_orbits(set(supports),generators))
    result = dict(parity_classes=[{'index': i,'odd_count':len(list(members(m))),'population':n}
                                  for i,(m,n) in enumerate(parity_classes)],lean_verified=False)
    if shard is None:
        return result
    support,population = parity_classes[shard]
    start = monotonic()
    strata, allowed = pattern_shard(problem,support,generators)
    result.update(shard=shard,support=support,support_population=population,degree_patterns=len(allowed),
                  degree_orbits=len(strata),prepare_seconds=round(monotonic()-start,5),cases=[])
    if not strata:
        return result
    space = SearchSpace(problem)
    domains = local_domains(space,2,actions)[0] if backend=='subset' else None
    cells = list(space.candidates.values())
    indexed = {}
    start = monotonic()
    for index,(degree_id,orbit_size) in enumerate(strata):
        if index<skip:
            continue
        left = seconds-(monotonic()-start)
        if left<=0:
            break
        rows,cols = allowed[degree_id]
        if backend=='sat':
            status,witness,clauses=solve_degrees_sat(space,rows,cols,min(left,case_seconds))
            diagnostic={'cnf_clauses':clauses}
        else:
            degrees=[]
            for side, values in enumerate((rows,cols)):
                for i, degree in enumerate(values):
                    patterns=None
                    if degree==3:
                        patterns=space.choice(side,i,3,space.residual((),side,i))
                    elif degree==4:
                        key=side,i
                        if key not in indexed:
                            indexed[key]=IndexedPatterns(domains[side][i],space.eligible[side][i])
                        patterns=indexed[key]
                    degrees.append((space.eligible[side][i],degree,patterns))
            degrees.sort(key=lambda rule: len(rule[2]) if rule[2] is not None else 10**6)
            status,solution,nodes=search(cells,degrees,space.universe,14,min(left,case_seconds))
            witness=[space.hyperovals[i] for i in members(solution)] if solution is not None else None
            diagnostic={'nodes':nodes}
        result['cases'].append(dict(index=index,degree_id=degree_id,orbit_size=orbit_size,status=status,**diagnostic))
        if witness is not None:
            failure = cover_failure(problem,witness)
            if failure:
                raise ValueError(failure)
            if any(sum(box[side]>>i&1 for box in witness)!=degree
                   for side,axis in enumerate((rows,cols)) for i,degree in enumerate(axis)):
                raise ValueError('witness does not meet the recorded degrees')
            result['rectangles']=witness
            break
    result['search_seconds']=round(monotonic()-start,5)
    return result


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('statement',type=Path)
    cli.add_argument('generators',type=Path)
    cli.add_argument('output',type=Path)
    cli.add_argument('--shard',type=int)
    cli.add_argument('--seconds',type=float,default=1.15)
    cli.add_argument('--case-seconds',type=float,default=.11)
    cli.add_argument('--skip',type=int,default=0)
    cli.add_argument('--backend',choices=('subset','sat'),default='subset')
    args=cli.parse_args()
    problem=parse_statement(args.statement.read_text())
    if len(problem.rows)!=21 or problem.cols!=21 or problem.limit!=14 or min(args.seconds,args.case_seconds)<=0:
        cli.error('expected a 14-rectangle bound for a 21×21 projective plane')
    actions=[Action(tuple(g['rows']),tuple(g['cols'])) for g in json.loads(args.generators.read_text())['generators']]
    for action in actions:
        action.check(problem.rows,problem.cols)
    result=run(problem,actions,args.shard,args.seconds,args.case_seconds,args.skip,args.backend)
    result['backend']=args.backend
    with args.output.open('x') as out:
        json.dump(result,out,indent=2)
        out.write('\n')
    print({k:v for k,v in result.items() if k not in ('cases','rectangles')})
    print({key:sum(case['status']==key for case in result.get('cases',[])) for key in ('EXACT_SUBSET_UNSAT','RESTRICTED_CNF_UNSAT','TIMEOUT','SAT_MODEL')})


if __name__=='__main__':
    main()
