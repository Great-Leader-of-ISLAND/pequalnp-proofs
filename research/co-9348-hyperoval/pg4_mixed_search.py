"""Restricted full-matrix search with twelve hyperovals and one other rectangle."""

import argparse
from itertools import combinations
import json
from pathlib import Path
from time import monotonic

from pysat.card import CardEnc, EncType

from orbits import Action
from pg4_degrees import mixed_lower_degrees, mixed_patterns
from rectangle import cover_failure, maximal_rectangles, parse_statement
from run_rectangle import audit_clauses, solve
from setcover import _formula


_count = getattr(int, 'bit_count', lambda n: bin(n).count('1'))


def rectangle_orbits(problem, boxes, generators):
    for action in generators:
        action.check(problem.rows, problem.cols)
    pending = set(boxes)
    result = []
    while pending:
        root = min(pending)
        pending.remove(root)
        queue = [root]
        for box in queue:
            for action in generators:
                target = action.on_box(box)
                if target in pending:
                    queue.append(target)
                    pending.remove(target)
        result.append((root, len(queue)))
    return result


def degree_context(problem, hypers):
    full = (1 << 21) - 1
    forbidden = [problem.rows,
                 tuple(sum(1 << i for i, row in enumerate(problem.rows) if row >> j & 1)
                       for j in range(21))]
    cache = {}

    def lookup(side, vertex, fixed):
        residual = full ^ forbidden[side][vertex]
        if fixed[side] >> vertex & 1:
            residual &= ~fixed[1-side]
        key = side, vertex, residual
        if key not in cache:
            available = tuple(i for i, box in enumerate(hypers, 1) if box[side] >> vertex & 1)
            minimum = (_count(residual) + 5) // 6
            widths = [box[1-side] for box in hypers]
            for size in range(minimum, 4):
                candidates = []
                for choice in combinations(available, size):
                    union = 0
                    for index in choice:
                        union |= widths[index-1]
                    if union & residual == residual:
                        candidates.append(choice)
                if candidates:
                    break
            cache[key] = available, (size if candidates else 4), candidates
        return cache[key]

    return lookup


def add_degree_rules(formula, current, fixed, lookup, side):
    vertices = [lookup(side, vertex, fixed) for vertex in range(21)]
    baseline = sum(minimum for _, minimum, _ in vertices)
    if baseline > 72:
        formula.append([])
        return current, baseline
    low_flags = []
    for available, minimum, candidates in vertices:
        rule = CardEnc.atleast(lits=available, bound=minimum, top_id=current, encoding=EncType.seqcounter)
        formula.extend(rule.clauses)
        current = max(current, rule.nv)
        if not candidates:
            continue
        current += 1
        flag = current
        low_flags.append(flag)
        threshold = CardEnc.atleast(lits=available, bound=minimum+1, top_id=current,
                                     encoding=EncType.seqcounter)
        formula.extend([flag, *clause] for clause in threshold.clauses)
        bound = CardEnc.atmost(lits=available, bound=minimum, top_id=threshold.nv,
                                encoding=EncType.seqcounter)
        formula.extend([-flag, *clause] for clause in bound.clauses)
        current = max(current, threshold.nv, bound.nv)
        projected = []
        for choice in candidates:
            current += 1
            projected.append(current)
            formula.extend([-current, identifier] for identifier in choice)
        formula.append([-flag, *projected])
    required = len(low_flags) + baseline - 72
    if required > 0:
        low = CardEnc.atleast(lits=low_flags, bound=required, top_id=current, encoding=EncType.seqcounter)
        formula.extend(low.clauses)
        current = low.nv
    return current, baseline


def cases(problem, generators, seconds, *, strengthened=False, selected_case=None):
    boxes = maximal_rectangles(problem.rows, problem.cols, max_concepts=30000)
    hypers = [box for box in boxes if _count(box[0]) == _count(box[1]) == 6]
    other = set(boxes) - set(hypers)
    strata = rectangle_orbits(problem, other, generators)
    lookup = degree_context(problem, hypers)
    results = []
    for number, (fixed, population) in enumerate(strata, 1):
        if selected_case is not None and number != selected_case:
            continue
        start = monotonic()
        choices = hypers + [fixed]
        formula, decode = _formula(problem.rows, problem.cols, problem.limit, choices, 500000)
        formula.append([len(choices)])
        top = max(abs(lit) for constraint in formula for lit in constraint)
        required = CardEnc.atleast(lits=list(range(1, len(choices))), bound=12,
                                   top_id=top, encoding=EncType.seqcounter)
        formula.extend(required.clauses)
        current = required.nv
        baselines = []
        if strengthened:
            for side in range(2):
                current, baseline = add_degree_rules(formula, current, fixed, lookup, side)
                baselines.append(baseline)
        else:
            for side, degrees in enumerate(mixed_lower_degrees(fixed)):
                for vertex, needed in enumerate(degrees):
                    literals = [j for j, h in enumerate(hypers, 1) if h[side] >> vertex & 1]
                    rule = CardEnc.atleast(lits=literals, bound=needed, top_id=current,
                                           encoding=EncType.seqcounter)
                    formula.extend(rule.clauses)
                    current = max(current, rule.nv)
        sat, model = solve(formula, seconds)
        record = dict(case=number, fixed=fixed, shape=list(map(_count, fixed)), orbit_size=population,
                      clauses=len(formula), seconds=round(monotonic()-start, 5),
                      status={True:'SAT_MODEL_CHECKED',False:'RESTRICTED_CNF_UNSAT',None:'TIMEOUT'}[sat],
                      lean_verified=False)
        if strengthened:
            record['exact_local_minimum_sums'] = baselines
            lower = tuple(tuple(lookup(side, vertex, fixed)[1] for vertex in range(21)) for side in range(2))
            record['necessary_degree_patterns'] = sum(1 for _ in mixed_patterns(problem.rows, fixed, lower))
        if sat:
            audit_clauses(formula, model)
            witness = decode(model)
            assert cover_failure(problem, witness) is None
            record['rectangles'] = witness
        results.append(record)
        print({k:v for k,v in record.items() if k!='rectangles'}, flush=True)
        if sat:
            break
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('statement', type=Path)
    parser.add_argument('generators', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--seconds', type=float, default=.6)
    parser.add_argument('--strengthened', action='store_true')
    parser.add_argument('--case', type=int, choices=range(1, 15))
    args = parser.parse_args()
    p = parse_statement(args.statement.read_text())
    raw = json.loads(args.generators.read_text())['generators']
    if p.cols != 21 or len(p.rows) != 21 or p.limit != 13 or args.seconds <= 0:
        parser.error('expected the 21×21 at-most-13 task and a positive time budget')
    result = cases(p, [Action(tuple(item['rows']), tuple(item['cols'])) for item in raw], args.seconds,
                   strengthened=args.strengthened, selected_case=args.case)
    with args.output.open('x') as handle:
        json.dump(result, handle, indent=2)
        handle.write('\n')


if __name__ == '__main__':
    main()
