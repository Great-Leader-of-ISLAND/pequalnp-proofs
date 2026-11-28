"""Exact bounded Hamming-neighborhood repair of a full tentative coloring."""

import argparse
from contextlib import ExitStack
from dataclasses import replace
import json
from pathlib import Path
from time import monotonic

from pysat.card import CardEnc, EncType, ITotalizer
from pysat.solvers import Glucose4

import coloring
from rectangle import cover_failure, members, parse_statement
from sat_backend import audit_clauses, limited, solve


def greedy_matching(adj, names):
    """Each disjoint same-color conflict forces one distinct recoloring."""
    used = set()
    for u, neighbors in enumerate(adj):
        if u in used:
            continue
        v = next((v for v in members(neighbors) if v not in used and names[u] == names[v]), None)
        if v is not None:
            used.update((u, v))
    return len(used)//2


def repair(problem, names, radii, seconds, *, incremental=False):
    cells, adj = coloring._conflicts(problem.rows, problem.cols)
    if len(names) != len(cells) or not all(isinstance(name, int) and 0 <= name < problem.limit for name in names):
        raise ValueError('starting colors must assign every required cell in row-major order')
    base, decode = coloring.encode(problem.rows, problem.cols, problem.limit, symmetry=False)
    minimum = greedy_matching(adj, names)
    original = sum(names[u] == names[v] for u, neighbors in enumerate(adj) for v in members(neighbors) if u < v)
    if [] in base:
        return [dict(status='CLIQUE_IMPOSSIBLE', initial_conflicts=original, lean_verified=False)]
    if not cells:
        return [dict(status='SAT_MODEL_CHECKED', rectangles=[], lean_verified=False)]
    unchanged = [variables[name] for variables, name in zip(decode.assignments, names)]
    maximum = max(abs(lit) for clause in base for lit in clause)
    outcomes = []
    moves = [-x for x in unchanged]
    with ExitStack() as context:
        if incremental:
            total = context.enter_context(ITotalizer(lits=moves, ubound=min(len(moves)-1,max(radii)), top_id=maximum))
            clauses = base + total.cnf.clauses
            engine = context.enter_context(Glucose4(bootstrap_with=clauses))
            engine.set_phases(unchanged)
        for distance in radii:
            start = monotonic()
            if incremental:
                assumption = [-total.rhs[distance]] if distance < len(moves) else []
                answer, model = limited(engine, seconds, assumption)
            else:
                rule = CardEnc.atmost(lits=moves, bound=distance, top_id=maximum, encoding=EncType.seqcounter)
                clauses = base + rule.clauses
                answer, model = solve(clauses, seconds, phases=unchanged)
            record = dict(status={True:'SAT_MODEL_CHECKED',False:'RESTRICTED_CNF_UNSAT',None:'TIMEOUT'}[answer],
                          initial_conflicts=original, forced_moves_at_least=minimum, radius=distance,
                          incremental=incremental, clauses=len(clauses),
                          seconds=round(monotonic()-start, 5), lean_verified=False)
            if answer:
                audit_clauses(clauses, model)
                actual = set(model)
                moved = sum(lit not in actual for lit in unchanged)
                witness = decode(model, preferred=names)
                if moved > distance or cover_failure(problem, witness):
                    raise ValueError('independent witness audit failed')
                record.update(rectangles=witness, changed_cells=moved)
            outcomes.append(record)
            if answer:
                break
    return outcomes


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('statement', type=Path)
    cli.add_argument('assignment', type=Path)
    cli.add_argument('output', type=Path)
    cli.add_argument('--slots', type=int, required=True)
    cli.add_argument('--radius', type=int, required=True, action='append')
    cli.add_argument('--seconds', type=float, default=1)
    cli.add_argument('--incremental',action='store_true')
    args = cli.parse_args()
    if min(args.radius) < 0 or args.seconds <= 0 or args.slots < 1:
        cli.error('positive budget and a nonnegative radius are required')
    problem = replace(parse_statement(args.statement.read_text()), limit=args.slots)
    names = json.loads(args.assignment.read_text())['colors']
    results = repair(problem, names, args.radius, args.seconds, incremental=args.incremental)
    with args.output.open('x') as log:
        json.dump(results, log, indent=2)
        log.write('\n')
    for record in results:
        print({k: v for k, v in record.items() if k != 'rectangles'})


if __name__ == '__main__':
    main()
