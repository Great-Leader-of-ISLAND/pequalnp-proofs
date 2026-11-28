"""Search fourteen-hyperoval covers with degree four on both shores."""

import argparse
import json
from pathlib import Path
from time import monotonic

from orbits import Action, induced_columns, permute
from pg4_mixed_csp import SearchSpace
from pg4_mixed_orbits import compose, stabilizer
from rectangle import cover_failure, members, parse_statement
from subset_csp import search


def local_quartets(space, point):
    allowed = space.eligible[0][point]
    eligible = list(members(allowed))
    target = space.full ^ space.incidence[0][point]
    boxes = space.hyperovals
    result = set()
    for slot, first in enumerate(eligible):
        for offset, second in enumerate(eligible[slot+1:], slot+1):
            pair_gap = target & ~(boxes[first][1] | boxes[second][1])
            for third in eligible[offset+1:]:
                choices = allowed & (-2 << third)
                for col in members(pair_gap & ~boxes[third][1]):
                    choices &= space.candidates[point,col]
                    if not choices:
                        break
                trio = (1 << first) | (1 << second) | (1 << third)
                result.update(trio | (1 << fourth) for fourth in members(choices))
    return result


def transfers(problem, point, actions):
    identity = tuple(range(len(problem.rows)))
    moves = {point: identity}
    queue = [point]
    for current in queue:
        for action in actions:
            hit = action.row[current]
            if hit not in moves:
                moves[hit] = compose(action.row, moves[current])
                queue.append(hit)
    if len(moves) != len(problem.rows):
        raise ValueError('supplied transformations must act transitively on points')
    return {target: induced_columns(problem.rows, problem.cols, move) for target,move in moves.items()}


def local_domains(space, point, actions):
    problem = space.problem
    hyperovals = space.hyperovals
    lookup = {box:i for i,box in enumerate(hyperovals)}

    def on_indices(action):
        return tuple(lookup[action.on_box(box)] for box in hyperovals)

    source = local_quartets(space,point)
    permutations, group_size, orbit_size = stabilizer(1 << point,[a.row for a in actions])
    preserving = [on_indices(induced_columns(problem.rows,problem.cols,p)) for p in permutations]
    pending = set(source)
    orbits = []
    while pending:
        lead = min(pending)
        pending.remove(lead)
        queue = [lead]
        for pattern in queue:
            for action in preserving:
                image = permute(pattern,action)
                if image not in source:
                    raise ValueError('stabilizer did not preserve local solutions')
                if image in pending:
                    pending.remove(image)
                    queue.append(image)
        if group_size % len(queue):
            raise ValueError('pattern orbit does not divide the stabilizer order')
        orbits.append((lead,len(queue)))
    moves = transfers(problem,point,actions)
    reverse = tuple(-i % len(problem.rows) for i in range(len(problem.rows)))
    dual = Action(reverse,reverse,dual=True)
    dual.check(problem.rows,problem.cols)
    dual_permutation = on_indices(dual)
    domains = [[],[None]*problem.cols]
    for target in range(len(problem.rows)):
        mapping = on_indices(moves[target])
        domains[0].append(tuple(permute(mask,mapping) for mask in source))
        compose_dual = compose(dual_permutation,mapping)
        domains[1][reverse[target]] = tuple(permute(mask,compose_dual) for mask in source)
    return domains,orbits,group_size,orbit_size


def run(problem, actions, seconds, case_seconds, skip):
    space = SearchSpace(problem)
    if len(space.hyperovals) != 168:
        raise ValueError('expected the 168 hyperoval rectangles')
    point = 2
    start = monotonic()
    domains,orbits,stabilizer_order,point_orbit_size = local_domains(space,point,actions)
    prep = monotonic()-start
    result = dict(local_patterns=len(domains[0][point]), anchors=len(orbits),
                  stabilizer_order=stabilizer_order, point_orbit_size=point_orbit_size,
                  prepare_seconds=round(prep,5), cases=[], lean_verified=False)
    start = monotonic()
    for index,(anchor,population) in enumerate(orbits):
        if index < skip:
            continue
        left = seconds-(monotonic()-start)
        if left <= 0:
            break
        degrees = [(space.eligible[0][point],4,(anchor,))]
        degrees.extend((space.eligible[side][i],4,pattern) for side,axis in enumerate(domains)
                       for i,pattern in enumerate(axis) if (side,i)!=(0,point))
        status,model,nodes = search(list(space.candidates.values()),degrees,space.universe,14,min(left,case_seconds))
        result['cases'].append(dict(index=index,anchor=list(members(anchor)),population=population,
                                    status=status,nodes=nodes))
        if model is not None:
            witness = [space.hyperovals[i] for i in members(model)]
            issue = cover_failure(problem,witness)
            if issue or any(sum(box[side] >> i & 1 for box in witness)!=4 for side in range(2) for i in range(21)):
                raise ValueError(issue or 'replay violated the regular degree condition')
            result['rectangles'] = witness
            break
    result['search_seconds'] = round(monotonic()-start,5)
    return result


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('statement',type=Path)
    cli.add_argument('generators',type=Path)
    cli.add_argument('output',type=Path)
    cli.add_argument('--seconds',type=float,default=1.3)
    cli.add_argument('--case-seconds',type=float,default=.18)
    cli.add_argument('--skip',type=int,default=0)
    args = cli.parse_args()
    problem = parse_statement(args.statement.read_text())
    if len(problem.rows)!=21 or problem.cols!=21 or problem.limit!=14 or min(args.seconds,args.case_seconds)<=0:
        cli.error('expected the 14-box upper bound for a 21×21 projective plane')
    actions = [Action(tuple(g['rows']),tuple(g['cols']))
               for g in json.loads(args.generators.read_text())['generators']]
    for action in actions:
        action.check(problem.rows,problem.cols)
    result = run(problem,actions,args.seconds,args.case_seconds,args.skip)
    with args.output.open('x') as output:
        json.dump(result,output,indent=2)
        output.write('\n')
    print({k:v for k,v in result.items() if k not in ('cases','rectangles')})
    print([(case['index'],case['status'],case['nodes']) for case in result['cases']])


if __name__=='__main__':
    main()
