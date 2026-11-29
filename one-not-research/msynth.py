#!/usr/bin/env python3
"""msynth.py: exact MONOTONE circuit synthesis by SAT on the critical rows only.

Gate model as in synth.py: AND / OR of two distinct earlier wires, every gate counted, output = last gate, no NOT.
A monotone circuit computes a monotone f iff it is right on the minimal true points and the maximal false points
(any true x lies above a minimal true point, any false y below a maximal false point, and the circuit is monotone).
So only those rows are encoded: for the edge function of a graph, the edges and the maximal independent sets.
This is exact (UNSAT = no monotone circuit with s gates); every SAT answer is re-checked on all 2^n rows.

usage: python3 -E msynth.py <n> <edges a-b,...> <s> [timeout_s]   (env NODISTINCT=1: drop the distinct-wire rule)
"""
import sys, itertools, time
from pysat.solvers import Cadical153, Solver
import synth

def critical_rows(n, tt):
    """minimal true points and maximal false points of the monotone function tt (bit r = value at r)"""
    R = 1 << n
    val = lambda r: (tt >> r) & 1
    rows = []
    for r in range(R):
        if val(r):
            if all(not val(r & ~(1 << i)) for i in range(n) if r >> i & 1): rows.append((r, 1))
        else:
            if all(val(r | (1 << i)) for i in range(n) if not r >> i & 1): rows.append((r, 0))
    return rows

def msynth(n, tt, s, timeout=None, symbreak=True, distinct=True):
    rows = critical_rows(n, tt)
    nv = [0]
    def new():
        nv[0] += 1; return nv[0]
    cls = []
    val = {(n + t, i): new() for t in range(s) for i in range(len(rows))}
    def lit(j, i):
        return bool((rows[i][0] >> j) & 1) if j < n else val[(j, i)]
    def add(clause):
        out = []
        for l in clause:
            if l is True: return
            if l is False: continue
            out.append(l)
        cls.append(out)
    neg = lambda l: (not l) if isinstance(l, bool) else -l
    sel = {}; op = {}
    for t in range(s):
        g = n + t; op[g] = new()
        for a in range(g):
            for b in range(a + 1, g): sel[(g, a, b)] = new()
        ch = [sel[(g, a, b)] for a in range(g) for b in range(a + 1, g)]
        cls.append(ch)
        for x, y in itertools.combinations(ch, 2): cls.append([-x, -y])
        for a in range(g):
            for b in range(a + 1, g):
                x = sel[(g, a, b)]; o = op[g]
                for i in range(len(rows)):
                    v = val[(g, i)]; va = lit(a, i); vb = lit(b, i)
                    add([-x, -o, -v, va]); add([-x, -o, -v, vb]); add([-x, -o, v, neg(va), neg(vb)])
                    add([-x, o, v, neg(va)]); add([-x, o, v, neg(vb)]); add([-x, o, -v, va, vb])
    last = n + s - 1
    for i, (r, b) in enumerate(rows): cls.append([val[(last, i)]] if b else [-val[(last, i)]])
    for t in range(s - 1):                         # every gate but the last is read by a later gate
        g = n + t
        cls.append([sel[k] for k in sel if k[0] > g and g in k[1:]])
    if distinct:
        # In a least monotone circuit no two wires agree on all critical rows and no gate is constant there:
        # replacing wire h by an equal earlier wire g (or a constant) keeps the circuit right on the critical rows,
        # hence everywhere (it stays monotone), and h becomes dead, so the circuit was not least.  The last gate is
        # the output and only needs to differ from the inputs (it equals the target there by construction).
        Rn = len(rows)
        for t in range(s):
            g = n + t
            cls.append([val[(g, i)] for i in range(Rn)])           # not constant 0
            cls.append([-val[(g, i)] for i in range(Rn)])          # not constant 1
            for j in range(n):                                     # differs from input j
                cls.append([(-val[(g, i)] if rows[i][0] >> j & 1 else val[(g, i)]) for i in range(Rn)])
            for t2 in range(t):                                    # differs from earlier gate
                h = n + t2; d = []
                for i in range(Rn):
                    x = new(); d.append(x)
                    cls.append([-x, val[(g, i)], val[(h, i)]]); cls.append([-x, -val[(g, i)], -val[(h, i)]])
                cls.append(d)
    if symbreak:                                   # same adjacent-swap rule as synth.py
        for t in range(1, s - 1):
            g = n + t; h = g - 1
            oh = [(a, b) for a in range(h) for b in range(a + 1, h)]
            rank = {key: i for i, key in enumerate(oh)}
            for a in range(g):
                for b in range(a + 1, g):
                    if h in (a, b): continue
                    rb = rank[(a, b)]
                    for ka in oh:
                        if rank[ka] > rb: cls.append([-sel[(h,) + ka], -sel[(g, a, b)]])
    t0 = time.time()
    with (Solver(name='glucose4', bootstrap_with=cls) if timeout else Cadical153(bootstrap_with=cls)) as S:
        if timeout:
            import threading
            tm = threading.Timer(timeout, lambda: S.interrupt()); tm.start()
            ok = S.solve_limited(expect_interrupt=True); tm.cancel()
        else:
            ok = S.solve()
        model = S.get_model() if ok else None
    dt = time.time() - t0
    if ok is None: return 'timeout', dt, len(cls), len(rows)
    if not ok: return None, dt, len(cls), len(rows)
    ms = set(l for l in model if l > 0)
    gates = [('and' if op[g] in ms else 'or', a, b) for (g, a, b), x in sorted(sel.items()) if x in ms]
    assert synth.check(n, tt, gates), 'circuit fails on some row'
    return gates, dt, len(cls), len(rows)

if __name__ == '__main__':
    n = int(sys.argv[1]); E = [tuple(map(int, p.split('-'))) for p in sys.argv[2].split(',')]; s = int(sys.argv[3])
    to = float(sys.argv[4]) if len(sys.argv) > 4 and float(sys.argv[4]) > 0 else None
    import os
    g, dt, nc, nr = msynth(n, synth.graph_tt(E, n), s, to, distinct=not os.environ.get('NODISTINCT'))
    print('n', n, 's', s, 'rows', nr, 'TIMEOUT' if g == 'timeout' else ('SAT' if g else 'UNSAT'), '%.1fs' % dt, 'clauses', nc)
    if g and g != 'timeout': print(g)
