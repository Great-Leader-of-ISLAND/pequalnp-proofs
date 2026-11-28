"""Exact finite search for twelve hyperovals after degree symmetry reduction."""

import argparse
from itertools import combinations
import json
from pathlib import Path
from time import monotonic

from rectangle import cover_failure, mask_of, maximal_rectangles, members, parse_statement
from subset_csp import search


_count = getattr(int, 'bit_count', lambda n: bin(n).count('1'))


class SearchSpace:
    def __init__(self, problem):
        self.problem = problem
        self.hyperovals = [box for box in maximal_rectangles(problem.rows, problem.cols, max_concepts=30000)
                           if _count(box[0]) == _count(box[1]) == 6]
        self.universe = (1 << len(self.hyperovals)) - 1
        self.full = (1 << 21) - 1
        self.incidence = [problem.rows,
                          tuple(mask_of(i for i, row in enumerate(problem.rows) if row >> j & 1)
                                for j in range(21))]
        self.eligible = [[mask_of(i for i, box in enumerate(self.hyperovals) if box[side] >> p & 1)
                          for p in range(21)] for side in range(2)]
        self.candidates = {(i, j): self.eligible[0][i] & self.eligible[1][j]
                           for i, row in enumerate(problem.rows) for j in members(self.full ^ row)}
        self.saved = {}

    def choice(self, side, vertex, degree, required):
        if degree > 3:
            return None
        key = side, vertex, degree, required
        if key not in self.saved:
            options = []
            for subset in combinations(members(self.eligible[side][vertex]), degree):
                union = 0
                for index in subset:
                    union |= self.hyperovals[index][1-side]
                if union & required == required:
                    options.append(mask_of(subset))
            self.saved[key] = tuple(options)
        return self.saved[key]

    def residual(self, fixed, side, vertex):
        remaining = self.full ^ self.incidence[side][vertex]
        for box in fixed:
            if box[side] >> vertex & 1:
                remaining &= ~box[1-side]
        return remaining

    def run(self, fixed, pattern, seconds, *, hyperoval_count=12):
        cells = [options for (p, q), options in self.candidates.items()
                 if not any(box[0] >> p & box[1] >> q & 1 for box in fixed)]
        degrees = []
        for side, field in enumerate(('rows', 'cols')):
            for vertex, degree in enumerate(pattern[field]):
                required = self.residual(fixed, side, vertex)
                nodes = self.choice(side, vertex, degree, required)
                degrees.append((self.eligible[side][vertex], degree, nodes))
        status, mask, nodes = search(cells, degrees, self.universe, hyperoval_count, seconds)
        witness = None
        if mask is not None:
            witness = [self.hyperovals[i] for i in members(mask)] + list(map(tuple, fixed))
            failure = cover_failure(self.problem, witness)
            if failure:
                raise ValueError(failure)
            for side, field in enumerate(('rows', 'cols')):
                if any(sum(box[side] >> p & 1 for box in witness[:hyperoval_count]) != d
                       for p, d in enumerate(pattern[field])):
                    raise ValueError('found cover violates the fixed degree pattern')
        return status, witness, nodes


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('statement', type=Path)
    cli.add_argument('orbits', type=Path)
    cli.add_argument('output', type=Path)
    cli.add_argument('--seconds', type=float, default=.2, help='wall seconds per degree orbit')
    cli.add_argument('--case', type=int, action='append', required=True)
    cli.add_argument('--orbit', type=int, action='append')
    args = cli.parse_args()
    problem = parse_statement(args.statement.read_text())
    calculator = SearchSpace(problem)
    with args.output.open('x') as handle:
        for case in json.loads(args.orbits.read_text()):
            if case['case'] not in args.case:
                continue
            for index, pattern in enumerate(case['orbits'], 1):
                if args.orbit and index not in args.orbit:
                    continue
                start = monotonic()
                status, witness, nodes = calculator.run([case['fixed']], pattern, args.seconds)
                result = dict(case=case['case'], orbit=index, population=pattern['population'],
                              nodes=nodes, status=status, seconds=round(monotonic()-start, 5), lean_verified=False)
                if witness:
                    result['rectangles'] = witness
                print(json.dumps(result, separators=(',', ':')), file=handle, flush=True)
                print(result, flush=True)
                if witness:
                    return


if __name__ == '__main__':
    main()
