"""Minimize shared unions feeding the five verified two-clause terms."""

import argparse
import json
from itertools import combinations
from threading import Timer

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

from rewire import N, ROWS, TARGET, replay


BASES = {
    'first': (((0, 10), (1, 11), (2, 13), (3, 14), (4, 9), (5, 8), (6,), (7,), (12,), (15,)),
              ((2, 977), (8, 645), (20, 321), (384, 576), (32, 668))),
    'a': (((0, 10), (1, 14), (2, 9), (3, 11), (4, 13), (5, 12), (6,), (7,), (8,), (15,)),
          ((2, 645), (8, 145), (20, 353), (32, 578), (136, 832))),
    'b': (((0, 10), (1, 14), (2, 9), (3, 11), (4, 13), (5,), (6, 8), (7,), (12,), (15,)),
          ((2, 517), (8, 721), (20, 289), (64, 404), (416, 514))),
    'raw': (tuple((i,) for i in range(N)), ()),
}


def submasks(word):
    part = word
    while part:
        yield part
        part = (part - 1) & word


def union_values(basis):
    raw = [sum(1 << r for r in range(ROWS) if
               (r // 8 == i if i < 8 else r % 8 == i - 8)) for i in range(N)]
    basis = [raw[raw_wires[0]] | raw[raw_wires[-1]] for raw_wires in basis]
    values = [0] * (1 << len(basis))
    for word in range(1, len(values)):
        low = word & -word
        values[word] = basis[low.bit_length() - 1] | values[word ^ low]
    return values


def raw_factor_pairs(max_size):
    """A mixed OR is true on its rows or columns. Each pair yields two crosses."""
    rows = [TARGET >> (8 * i) & 255 for i in range(8)]
    rectangles = []
    for left in range(1, 256):
        right = 255
        for i, neighbors in enumerate(rows):
            if left >> i & 1:
                right &= neighbors
        rectangles.extend((left, cols) for cols in submasks(right))

    pairs = set()

    def add(a, b):
        if max(bin(a).count('1'), bin(b).count('1')) <= max_size:
            pairs.add((min(a, b), max(a, b)))

    for a, d in rectangles:
        add(a, d << 8)
    for (a, d), (c, b) in combinations(rectangles, 2):
        if not (a & c or b & d):
            add(a | b << 8, c | d << 8)
    return sorted(pairs)


def search(budget, alternative_factors, seconds, cover_terms=None, basis_name='first', max_size=7):
    basis, factors = BASES[basis_name]
    values = union_values(basis)
    choices = []
    if basis_name == 'raw':
        assert cover_terms is not None
        pairs = raw_factor_pairs(max_size)
        assert all((values[a] & values[b]) and not (values[a] & values[b] & ~TARGET) for a, b in pairs)
        choices.append(pairs)
    elif cover_terms is not None:
        choices.append([(u, v) for u, v in combinations(range(1, len(values)), 2)
                        if (values[u] & values[v]) and not (values[u] & values[v] & ~TARGET)])
    else:
        for a, b in factors:
            if alternative_factors:
                target = values[a] & values[b]
                eligible = [mask for mask, value in enumerate(values) if value & target == target
                            and bin(mask).count('1') <= 6]
                choices.append([(u, v) for u, v in combinations(eligible, 2)
                                if values[u] & values[v] == target])
            else:
                choices.append([(a, b)])
    space = {mask for group in choices for pair in group for factor in pair
             for mask in submasks(factor) if mask & (mask - 1)}
    pool = IDPool()
    use = {mask: pool.id() for mask in sorted(space)}
    derivations = {}
    print(json.dumps({'event': 'encoding', 'basis': basis_name, 'cover_terms': cover_terms,
                      'union_gate_limit': budget, 'raw_factor_size_limit': max_size,
                      'factor_pair_count': sum(map(len, choices)), 'subset_pool': len(space)}),
          flush=True)
    with Solver(name='glucose4') as solver:
        def implies_use(selector, mask):
            if mask in use:
                solver.add_clause([-selector, use[mask]])

        for mask, available in use.items():
            methods = []
            # The search is for raw OR gates with disjoint partial supports.
            for a in submasks(mask):
                b = mask ^ a
                if a >= b:
                    continue
                selector = pool.id()
                methods.append((selector, a, b))
                implies_use(selector, a)
                implies_use(selector, b)
            solver.add_clause([-available, *(x for x, _, _ in methods)])
            derivations[mask] = methods

        term_selectors = []
        for group in choices:
            options = []
            for a, b in group:
                selector = pool.id()
                implies_use(selector, a)
                implies_use(selector, b)
                options.append((selector, a, b))
            term_selectors.append(options)
            if cover_terms is None:
                solver.add_clause([x for x, _, _ in options])
        if cover_terms is not None:
            options, = term_selectors
            for row in range(ROWS):
                if TARGET >> row & 1:
                    solver.add_clause([x for x, a, b in options if (values[a] & values[b]) >> row & 1])
            terms_cap = CardEnc.atmost([x for x, _, _ in options], bound=cover_terms,
                                       vpool=pool, encoding=EncType.seqcounter)
            solver.append_formula(terms_cap.clauses)

        cap = CardEnc.atmost(list(use.values()), bound=budget, vpool=pool,
                            encoding=EncType.seqcounter)
        solver.append_formula(cap.clauses)
        timer = Timer(seconds, solver.interrupt)
        timer.start()
        try:
            found = solver.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print(json.dumps({'basis': basis_name, 'alternative_factors': alternative_factors, 'union_gate_limit': budget,
                          'cover_terms': cover_terms,
                          'raw_factor_size_limit': max_size if basis_name == 'raw' else None,
                          'term_options': [len(group) for group in choices], 'subset_pool': len(space),
                          'clauses': solver.nof_clauses(),
                          'result': 'SAT' if found else 'UNSAT' if found is False else 'TIMEOUT'}),
              flush=True)
        if not found:
            return False
        model = {literal for literal in solver.get_model() if literal > 0}

    gates = []

    def gate(op, a, b):
        gates.append((op, a, b))
        return N + len(gates) - 1

    wires = {1 << i: raw_wires[0] if len(raw_wires) == 1 else gate('or', *raw_wires)
             for i, raw_wires in enumerate(basis)}
    basis_cost = len(gates)

    def wire(mask):
        if mask not in wires:
            a, b = next((a, b) for selector, a, b in derivations[mask] if selector in model)
            wires[mask] = gate('or', wire(a), wire(b))
        return wires[mask]

    picked = [[(a, b) for selector, a, b in group if selector in model] for group in term_selectors]
    factors = [group[0] for group in picked] if cover_terms is None else picked[0]
    terms = [gate('and', wire(a), wire(b)) for a, b in factors]
    output, *tail = terms
    for term in tail:
        output = gate('or', output, term)
    assert replay(gates, output) == TARGET
    assert len(gates) <= basis_cost + 2 * len(terms) - 1 + budget
    print(json.dumps({'gates': gates, 'output': output, 'gate_count': len(gates),
                      'verified_rows': ROWS, 'matrix': str(TARGET)}), flush=True)
    return True


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--seconds', type=float, default=0.5)
    parser.add_argument('--budget', type=int, default=11)
    parser.add_argument('--alternative-factors', action='store_true')
    parser.add_argument('--cover-terms', type=int)
    parser.add_argument('--basis', default='first', choices=BASES)
    parser.add_argument('--max-factor-size', type=int, default=7)
    args = parser.parse_args()
    search(args.budget, args.alternative_factors, args.seconds, args.cover_terms,
           args.basis, args.max_factor_size)
