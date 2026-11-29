"""Synthesize unions and intersections over free row and column sets."""

import argparse
from itertools import combinations
import json

from pysat.formula import IDPool
from pysat.solvers import Solver


SIDE = 5
CELLS = SIDE * SIDE


def axis_value(side, mask):
    return sum(1 << i for i in range(CELLS) if mask >> divmod(i, SIDE)[side] & 1)


def replay(gates):
    history = []
    for op, left, right in gates:
        def value(wire):
            kind, mask = wire
            return history[mask] if kind == 'gate' else axis_value(kind == 'col', mask)

        a, b = value(left), value(right)
        history.append(a & b if op == 'and' else a | b)
    return history


def synth(target, count):
    pool = IDPool()
    with Solver(name='cadical195') as sat:
        def add(*literals):
            sat.add_clause(list(literals))

        operand_users = [[] for _ in range(count)]
        records = []
        bank = []

        def operand():
            choice = [pool.id() for _ in range(2 + len(bank))]
            pixels = [pool.id() for _ in range(SIDE)]
            result = [pool.id() for _ in range(CELLS)]
            add(*choice)
            for a, b in combinations(choice, 2):
                add(-a, -b)
            for i, out in enumerate(result):
                row, col = divmod(i, SIDE)
                src = [pixels[row], pixels[col], *(wire[i] for wire in bank)]
                for sel, val in zip(choice, src):
                    add(-sel, -out, val)
                    add(-sel, out, -val)
            for wire_id, sel in enumerate(choice[2:]):
                operand_users[wire_id].append(sel)
            return choice, pixels, result

        for _ in range(count):
            lhs, left_mask, a = operand()
            rhs, right_mask, b = operand()
            for i, left in enumerate(lhs):
                for right in rhs[:i]:
                    add(-left, -right)
            is_and = pool.id()
            result = [pool.id() for _ in range(CELLS)]
            for x, y, out in zip(a, b, result):
                add(-is_and, -out, x)
                add(-is_and, -out, y)
                add(-is_and, out, -x, -y)
                add(is_and, out, -x)
                add(is_and, out, -y)
                add(is_and, -out, x, y)
            records.append((is_and, (lhs, left_mask), (rhs, right_mask)))
            bank.append(result)

        # Padding with an idempotent union preserves any shorter witness.
        for users in operand_users[:-1]:
            add(*users)
        for i, output in enumerate(bank[-1]):
            add(output if target >> i & 1 else -output)

        print(json.dumps({'target': target, 'gate_cap': count, 'variables': sat.nof_vars(),
                          'clauses': sat.nof_clauses()}), flush=True)
        if not sat.solve():
            print(json.dumps({'result': 'UNSAT', 'gate_cap': count}), flush=True)
            return
        model = {literal for literal in sat.get_model() if literal > 0}

        def decode(source):
            choice, pixels = source
            selected, = (i for i, literal in enumerate(choice) if literal in model)
            if selected >= 2:
                return 'gate', selected - 2
            return ('row' if selected == 0 else 'col',
                    sum(1 << i for i, bit in enumerate(pixels) if bit in model))

        witness = [('and' if op in model else 'or', decode(left), decode(right))
                   for op, left, right in records]
        history = replay(witness)
        assert history[-1] == target
        print(json.dumps({'result': 'SAT', 'gates': witness, 'target': target,
                          'history': history, 'verified_cells': CELLS}), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('target', type=int)
    parser.add_argument('--gates', type=int, default=6)
    cli = parser.parse_args()
    assert 0 <= cli.target < 1 << CELLS and cli.gates > 0
    synth(cli.target, cli.gates)
