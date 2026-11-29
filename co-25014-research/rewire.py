"""Incremental, size-constrained synthesis around a 28-gate one-hot witness."""

import argparse
import json
from pathlib import Path
from random import Random
from threading import Timer
from time import monotonic

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver


N = 16
ROWS = 64
TARGET = 14500150567228511850


def inputs():
    return [sum(1 << r for r in range(ROWS) if
                (r // 8 == i if i < 8 else r % 8 == i - 8)) for i in range(N)]


def replay(gates, output):
    wires = inputs()
    for op, a, b in gates:
        assert op in ('and', 'or') and 0 <= a < len(wires) and 0 <= b < len(wires)
        wires.append(wires[a] & wires[b] if op == 'and' else wires[a] | wires[b])
    return wires[output]


def families():
    # Free upstream and downstream gates together. The frozen gates still see
    # the new values of their earlier wires.
    all_gates = set(range(N, 44))
    yield 'outputs only', set(range(34, 44))
    yield 'second half', set(range(28, 44))
    yield 'mixed leaf clauses', set(range(16, 24)) | {27, 32, 35, 38, 41, 42, 43}
    yield 'suffix pairs', {16, 23, 24, 25, 26, 27, 28, 32, 35, 37, 38, 41, 42, 43}
    yield 'front and middle', set(range(16, 36)) | {41, 42, 43}
    yield 'all conjunctions', {24, 27, 29, 31, 32, 33, 35, 38, 40, 41, 42, 43}
    random = Random(25014)
    for index in range(16):
        keep = {43} | set(random.sample(range(N, 43), 10 + index % 9))
        yield f'spread {index + 1}', keep
    yield 'full template', all_gates


def solve(seed, seconds, cap, control=False):
    pool = IDPool()
    original = seed['gates']
    assert len(original) == 28 and seed['output'] == N + len(original) - 1
    assert int(seed['matrix']) == TARGET
    assert replay(original, seed['output']) == TARGET
    values = [[bool(word >> r & 1) for r in range(ROWS)] for word in inputs()]
    phase = []
    config = []

    def neg(value):
        return not value if isinstance(value, bool) else -value

    with Solver(name='glucose4') as sat:
        def add(*literals):
            if not any(lit is True for lit in literals):
                sat.add_clause([lit for lit in literals if lit is not False])

        def choose():
            choices = [pool.id() for _ in values]
            exact = CardEnc.equals(choices, vpool=pool, encoding=EncType.seqcounter)
            sat.append_formula(exact.clauses)
            result = [pool.id() for _ in range(ROWS)]
            for selector, wire in zip(choices, values):
                for out, value in zip(result, wire):
                    add(-selector, -out, value)
                    add(-selector, out, neg(value))
            return choices, result

        for op, a, b in original:
            a, b = min(a, b), max(a, b)
            left, lhs = choose()
            right, rhs = choose()
            active = pool.id()
            is_and = pool.id()
            for a_index, a_literal in enumerate(left):
                for b_literal in right[:a_index]:
                    add(-a_literal, -b_literal)
                add(-active, -a_literal, -right[a_index])
            result = [pool.id() for _ in range(ROWS)]
            for u, v, out in zip(lhs, rhs, result):
                add(active, -out, u)
                add(active, out, -u)
                add(-active, -is_and, -out, u)
                add(-active, -is_and, -out, v)
                add(-active, -is_and, out, -u, -v)
                add(-active, is_and, out, -u)
                add(-active, is_and, out, -v)
                add(-active, is_and, -out, u, v)
            fixed = (active, is_and if op == 'and' else -is_and, left[a], right[b])
            phase.extend(fixed)
            config.append((active, is_and, left, right, fixed))
            values.append(result)

        sat.append_formula(CardEnc.atmost([entry[0] for entry in config], bound=cap,
                                          vpool=pool, encoding=EncType.seqcounter).clauses)
        for row, value in enumerate(values[-1]):
            add(value if TARGET >> row & 1 else -value)
        sat.set_phases(phase)
        print(json.dumps({'variables': sat.nof_vars(), 'clauses': sat.nof_clauses(),
                          'gate_cap': cap, 'seed_gates': len(original)}), flush=True)

        for family, flexible in [('seed control', set())] if control else families():
            assumptions = [lit for i, entry in enumerate(config, N) if i not in flexible
                           for lit in entry[4]]
            timer = Timer(seconds, sat.interrupt)
            started = monotonic()
            timer.start()
            try:
                found = sat.solve_limited(assumptions=assumptions, expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
                sat.clear_interrupt()
            print(json.dumps({'family': family, 'flexible': sorted(flexible),
                              'seconds': round(monotonic() - started, 3),
                              'result': 'SAT' if found else 'UNSAT' if found is False else 'TIMEOUT'}),
                  flush=True)
            if found:
                model = {literal for literal in sat.get_model() if literal > 0}
                result = []
                wire_map = list(range(N))

                def selected(choices):
                    index, = (i for i, lit in enumerate(choices) if lit in model)
                    return wire_map[index]

                for active, is_and, left, right, _ in config:
                    lhs = selected(left)
                    if active in model:
                        result.append(('and' if is_and in model else 'or', lhs, selected(right)))
                        wire_map.append(N + len(result) - 1)
                    else:
                        wire_map.append(lhs)
                output = wire_map[-1]
                assert len(result) <= cap and replay(result, output) == TARGET
                print(json.dumps({'gates': result, 'output': output, 'gate_count': len(result),
                                  'verified_rows': ROWS, 'matrix': str(TARGET)}), flush=True)
                break


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('seed', type=Path)
    parser.add_argument('--seconds', type=float, default=4.8)
    parser.add_argument('--cap', type=int, default=26)
    parser.add_argument('--control', action='store_true')
    cli = parser.parse_args()
    solve(json.loads(cli.seed.read_text()), cli.seconds, cli.cap, cli.control)
