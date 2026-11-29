"""Bounded search for two outputs extending a fixed projective-plane star core."""

import argparse
import json
import threading
import time

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver


REPRESENTATIVES = (
    8193, 8194, 8200, 8704, 21233693, 3211303, 7340103, 23068749,
    5275731, 22020181, 19923045, 18890857, 6357127, 6553741, 6324419,
    6308041, 4751635, 21496089, 17318185, 20988233, 21004625, 17891877,
)
ROW_COUNT = 285
TARGET = (1 << 51) - 1
CASES = ((0, 12), (1, 2), (0, 1), (12, 10), (12, 1), (0, 1, 12),
         (1, 2, 3), (12, 10, 4))


def inputs():
    return [sum(1 << row for row in range(ROW_COUNT) if
                REPRESENTATIVES[(row + 1) // 13] >>
                (i // 13 * 13 + (i + 13 - (row + 1) % 13) % 13) & 1)
            for i in range(26)]


class Circuit:
    def __init__(self):
        self.wires = inputs()
        self.gates = []

    def gate(self, op, a, b):
        lhs, rhs = self.wires[a], self.wires[b]
        out = lhs & rhs if op == 'and' else lhs | rhs
        if out in self.wires:
            return self.wires.index(out)
        assert lhs & rhs != lhs and lhs & rhs != rhs
        self.gates.append((op, a, b))
        self.wires.append(out)
        return len(self.wires) - 1

    def union(self, wires):
        first, *rest = wires
        for wire in rest:
            first = self.gate('or', first, wire)
        return first

    def core(self, omitted):
        stars = []
        for line in range(13):
            if line in omitted:
                continue
            neighbors = [(line + d) % 13 for d in (0, 1, 3, 9) if line or d]
            stars.append(self.gate('and', self.union(neighbors), 13 + line))
        root = self.union(stars)
        assert self.wires[root] & ~TARGET == 0
        return root


def search(omitted, seconds):
    c = Circuit()
    core = c.core(omitted)
    fixed_count = len(c.gates)
    available_rows = [r for r in range(ROW_COUNT) if not (c.wires[core] >> r & 1)]
    patch_size = 61 - fixed_count - 2
    covered = sum(1 << r for r in available_rows)
    live = {}
    for index, value in enumerate(c.wires):
        # Relevant values are restrictions to rows not already accepted by the core.
        # Keep a representative for zero and one as well.
        live.setdefault(value & covered, index)
    base = list(live.values())
    pool = IDPool()
    rows = len(available_rows)

    def neg(value):
        return not value if isinstance(value, bool) else -value

    with Solver(name='glucose4') as solver:
        def add(*literal):
            if not any(x is True for x in literal):
                solver.add_clause([x for x in literal if x is not False])

        def fresh():
            return pool.id()

        def choose(wires):
            selection = [fresh() for _ in wires]
            solver.append_formula(CardEnc.equals(selection, vpool=pool,
                                                  encoding=EncType.seqcounter).clauses)
            output = [fresh() for _ in range(rows)]
            for selector, wire in zip(selection, wires):
                for result, value in zip(output, wire):
                    add(-selector, -result, value)
                    add(-selector, result, neg(value))
            return selection, output

        values = [[bool(c.wires[i] >> r & 1) for r in available_rows] for i in base]
        selectors = []
        for _ in range(patch_size):
            left, lhs = choose(values)
            right, rhs = choose(values)
            for a, sel_a in enumerate(left):
                for sel_b in right[:a]:
                    add(-sel_a, -sel_b)
            is_and = fresh()
            output = [fresh() for _ in range(rows)]
            for a, b, v in zip(lhs, rhs, output):
                add(-is_and, -v, a)
                add(-is_and, -v, b)
                add(-is_and, v, -a, -b)
                add(is_and, v, -a)
                add(is_and, v, -b)
                add(is_and, -v, a, b)
            values.append(output)
            selectors.append((is_and, left, right))

        first, lhs = choose(values)
        second, rhs = choose(values)
        for a, sel_a in enumerate(first):
            for sel_b in second[:a + 1]:
                add(-sel_a, -sel_b)
        for row, a, b in zip(available_rows, lhs, rhs):
            if row < 51:
                add(a)
                add(b)
            else:
                add(-a, -b)
        add(*(a for row, a in zip(available_rows, lhs) if row >= 51))
        add(*(b for row, b in zip(available_rows, rhs) if row >= 51))

        timer = threading.Timer(seconds, solver.interrupt)
        started = time.monotonic()
        timer.start()
        try:
            sat = solver.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print(json.dumps({'omitted_lines': omitted, 'fixed_gates': fixed_count,
                          'patch_gate_limit': patch_size, 'sources': len(base), 'rows': rows,
                          'variables': solver.nof_vars(), 'clauses': solver.nof_clauses(),
                          'seconds': round(time.monotonic() - started, 2),
                          'result': 'SAT' if sat else 'UNSAT' if sat is False else 'TIMEOUT'}),
              flush=True)
        if not sat:
            return False
        model = {literal for literal in solver.get_model() if literal > 0}

        def decode(selection):
            selected, = (idx for idx, lit in enumerate(selection) if lit in model)
            return base[selected]

        for is_and, left, right in selectors:
            base.append(c.gate('and' if is_and in model else 'or', decode(left), decode(right)))
        a = c.gate('or', core, decode(first))
        b = c.gate('or', core, decode(second))
        assert c.wires[a] & c.wires[b] == TARGET
        assert c.wires[a] != TARGET and c.wires[b] != TARGET
        assert len(c.gates) <= 61
        print(json.dumps({'gates': c.gates, 'outputs': [a, b], 'verified_rows': ROW_COUNT}), flush=True)
        return True


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--seconds', type=float, default=12)
    parser.add_argument('--cases', type=int, default=len(CASES))
    args = parser.parse_args()
    for omitted in CASES[:args.cases]:
        if search(omitted, args.seconds):
            break


if __name__ == '__main__':
    main()
