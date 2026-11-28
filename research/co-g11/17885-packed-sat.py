"""Bounded exact search for a packed-test top-form circuit and terminal pairs."""

import argparse
from itertools import combinations_with_replacement
import json
from pathlib import Path
import re
from time import monotonic

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

from sat_backend import audit_clauses, solve


def input_masks(statement):
    first = statement.split('];', 1)[0]
    return tuple(map(int, re.findall(r'\((\d+) : ℕ\)', first)))


def encode(masks, gates, term_limit, positive_bits=16, negative_bits=24, minimum_and=3, *, normalized=False):
    if normalized:
        positive = (1 << positive_bits) - 1
        negative = ((1 << negative_bits) - 1) << positive_bits
        if not masks[0] & positive or not masks[0] & negative:
            raise ValueError('padding input must be dirty')
        if any(a & b & positive and a & b & negative
               for index, a in enumerate(masks) for b in masks[:index]):
            raise ValueError('a normalized AND of distinct inputs must be excluded by dirtiness')
    pool = IDPool()
    clauses = []
    truth = pool.id('true')
    clauses.append([truth])
    bit_count = positive_bits + negative_bits
    wires = [[truth if mask >> b & 1 else -truth for b in range(bit_count)] for mask in masks]
    gates_data = []
    pads = []
    consumers = [[] for _ in range(gates)]

    def add(*literals):
        rem = set(literals)
        if truth in rem or any(-literal in rem for literal in rem):
            return
        rem.discard(-truth)
        clauses.append(sorted(rem))

    def card(relation, ids, bound):
        clauses.extend(relation(lits=ids, bound=bound, vpool=pool, encoding=EncType.seqcounter).clauses)

    for i in range(gates):
        choose = [[pool.id(('source', i, axis, s)) for s in range(len(wires))] for axis in (0, 1)]
        for axis in (0, 1):
            card(CardEnc.equals, choose[axis], 1)
        for a in range(len(wires)):
            for b in range(a):
                add(-choose[0][a], -choose[1][b])
        lbits = [pool.id(('lhs', i, k)) for k in range(bit_count)]
        rbits = [pool.id(('rhs', i, k)) for k in range(bit_count)]
        output = [pool.id(('out', i, k)) for k in range(bit_count)]
        is_or = pool.id(('or', i))
        if normalized:
            pad = pool.id(('pad', i))
            if pads:
                add(-pads[-1], pad)
            pads.append(pad)
            add(-pad, -is_or)
            add(-pad, choose[0][0])
            add(-pad, choose[1][0])
            add(is_or, pad, *choose[1][len(masks):])
            for idx in range(len(wires)):
                add(pad, -choose[0][idx], -choose[1][idx])
                if idx >= len(masks):
                    consumers[idx-len(masks)].extend((choose[0][idx], choose[1][idx]))
        for idx, wire in enumerate(wires):
            for dis, mux in zip((choose[0][idx], choose[1][idx]), (lbits, rbits)):
                for v, w in zip(wire, mux):
                    add(-dis, -v, w)
                    add(-dis, v, -w)
        for a, b, c in zip(lbits, rbits, output):
            add(is_or, -a, -b, c)
            add(is_or, a, -c)
            add(is_or, b, -c)
            add(-is_or, a, b, -c)
            add(-is_or, -a, c)
            add(-is_or, -b, c)
        add(*output[:positive_bits])
        add(*output[positive_bits:])
        wires.append(output)
        gates_data.append((choose, is_or))
    card(CardEnc.atleast, [-op for _, op in gates_data], minimum_and)

    pairs = []
    cover = [[] for _ in range(positive_bits)]
    for a, b in combinations_with_replacement(range(len(wires)), 2):
        av, bv = wires[a], wires[b]
        if any(x == y == truth for x, y in zip(av[positive_bits:], bv[positive_bits:])):
            continue
        support = [i for i in range(positive_bits) if -truth not in (av[i], bv[i])]
        if not support:
            continue
        selected = pool.id(('term', a, b))
        pairs.append((a, b, selected))
        if normalized:
            for idx in {a, b}:
                if idx >= len(masks):
                    add(-selected, -pads[idx-len(masks)])
                    consumers[idx-len(masks)].append(selected)
        for x, y in zip(av[positive_bits:], bv[positive_bits:]):
            add(-selected, -x, -y)
        for i in support:
            witness = pool.id(('positive', a, b, i))
            add(-witness, selected)
            add(-witness, av[i])
            add(-witness, bv[i])
            cover[i].append(witness)
    for row in cover:
        add(*row)
    for pad, used_by in zip(pads, consumers):
        add(pad, *used_by)
    card(CardEnc.atmost, [flag for _, _, flag in pairs], term_limit)

    def decode(model):
        flags = {x for x in model if x > 0}
        circuit = [('or' if op in flags else 'and',
                    next(j for j, flag in enumerate(selects[0]) if flag in flags),
                    next(j for j, flag in enumerate(selects[1]) if flag in flags))
                   for selects, op in gates_data]
        terms = [(a, b) for a, b, flag in pairs if flag in flags]
        return circuit, terms

    return clauses, pool.top, decode


def replay(masks, circuit, terms, positive_bits=16, negative_bits=24, minimum_and=3):
    want = (1 << positive_bits) - 1
    bad = ((1 << negative_bits) - 1) << positive_bits
    wires = list(masks)
    and_count = 0
    for op, i, j in circuit:
        if not 0 <= i <= j < len(wires) or op not in ('or', 'and'):
            raise ValueError('malformed gate')
        and_count += op == 'and'
        result = wires[i] | wires[j] if op == 'or' else wires[i] & wires[j]
        if not result & want or not result & bad:
            raise ValueError('internal gate is not dirty')
        wires.append(result)
    actual = 0
    for a, b in terms:
        if not 0 <= a <= b < len(wires):
            raise ValueError('term endpoint is not a defined wire')
        actual |= wires[a] & wires[b]
    if and_count < minimum_and or actual != want:
        raise ValueError('correct gate count and exact positive mask are required')
    return wires


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('statement', type=Path)
    cli.add_argument('output', type=Path)
    cli.add_argument('--terms', type=int, choices=range(1, 10), required=True)
    cli.add_argument('--seconds', type=float, default=1.4)
    cli.add_argument('--normalized', action='store_true')
    args = cli.parse_args()
    masks = input_masks(args.statement.read_text())
    if len(masks) != 11:
        cli.error('expected eleven wire masks')
    start = monotonic()
    gates = 22 - 2 * args.terms
    clauses, variables, decode = encode(masks, gates, args.terms, normalized=args.normalized)
    encoded = monotonic()
    status, model = solve(clauses, args.seconds)
    result = dict(status={True:'SAT_MODEL_CHECKED',False:'EXACT_CNF_UNSAT',None:'TIMEOUT'}[status],
                  term_limit=args.terms, internal_gate_limit=gates, clauses=len(clauses), variables=variables,
                  encode_seconds=round(encoded-start,5), solve_seconds=round(monotonic()-encoded,5),
                  normalized=args.normalized, lean_verified=False)
    if status:
        audit_clauses(clauses, model)
        circuit, terms = decode(model)
        result['wires'] = replay(masks, circuit, terms)
        result.update(circuit=circuit, terms=terms)
    with args.output.open('x') as handle:
        json.dump(result, handle, indent=2)
        handle.write('\n')
    print(result)


if __name__ == '__main__':
    main()
