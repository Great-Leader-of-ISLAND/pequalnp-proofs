#!/usr/bin/env python3
"""Exact circuit synthesis by SAT (pysat / CaDiCaL): is there a circuit of exactly s gates (AND, OR of two
distinct earlier wires, NOT of one earlier wire; inputs 0..n-1, gates n..n+s-1, output = last gate) computing the
truth table tt (bit r = value at the input whose bit i is x_i), with at most k NOT gates?
This is the gate model of the pequalnp statements (fan-in <= 2, every gate counted).  A circuit using a gate twice
or a constant can always be shortened, so these restrictions lose nothing for minimum size.

usage: python3 -I synth.py tt <n> <hex tt> <s> <k> [timeout]
       python3 -I synth.py graph <edges a-b,...> <s> <k> [timeout]      (8-vertex edge function)
"""
import sys, itertools, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType

def synth(n, tt, s, k, timeout=None, verbose=False, symbreak=True):
    R = 1 << n
    nv = [0]
    def new():
        nv[0] += 1; return nv[0]
    cls = []
    # value literal of node j at row r: inputs are constants (True/False), gates are variables
    val = {}
    for t in range(s):
        for r in range(R):
            val[(n + t, r)] = new()
    def lit(j, r):
        if j < n:
            return bool((r >> j) & 1)
        return val[(j, r)]
    sel = {}; nsel = {}; op = {}
    for t in range(s):
        g = n + t
        op[g] = new()     # true = AND, false = OR
        for a in range(g):
            for b in range(a + 1, g):
                sel[(g, a, b)] = new()
            if k > 0:
                nsel[(g, a)] = new()
        choices = [sel[(g, a, b)] for a in range(g) for b in range(a + 1, g)] + ([nsel[(g, a)] for a in range(g)] if k > 0 else [])
        cls.append(choices)
        for x, y in itertools.combinations(choices, 2):
            cls.append([-x, -y])
    def add(clause):
        # clause: list of ints or bools; drop False, skip if any True
        out = []
        for l in clause:
            if l is True:
                return
            if l is False:
                continue
            out.append(l)
        cls.append(out)
    def neg(l):
        return (not l) if isinstance(l, bool) else -l
    for t in range(s):
        g = n + t
        for a in range(g):
            for b in range(a + 1, g):
                x = sel[(g, a, b)]; o = op[g]
                for r in range(R):
                    v = val[(g, r)]; va = lit(a, r); vb = lit(b, r)
                    # AND
                    add([-x, -o, -v, va]); add([-x, -o, -v, vb]); add([-x, -o, v, neg(va), neg(vb)])
                    # OR
                    add([-x, o, v, neg(va)]); add([-x, o, v, neg(vb)]); add([-x, o, -v, va, vb])
            if k > 0:
                x = nsel[(g, a)]
                for r in range(R):
                    v = val[(g, r)]; va = lit(a, r)
                    add([-x, -v, neg(va)]); add([-x, v, va])
    # output = last gate
    last = n + s - 1
    for r in range(R):
        cls.append([val[(last, r)]] if (tt >> r) & 1 else [-val[(last, r)]])
    # every gate but the last is used by a later gate
    for t in range(s - 1):
        g = n + t
        users = [sel[key] for key in sel if key[0] > g and (key[1] == g or key[2] == g)] + [nsel[key] for key in nsel if key[0] > g and key[1] == g]
        cls.append(users)
    # at most k NOT gates
    if k > 0 and k < s:
        card = CardEnc.atmost(lits=list(nsel.values()), bound=k, top_id=nv[0], encoding=EncType.seqcounter)
        nv[0] = max(nv[0], card.nv); cls.extend(card.clauses)
    # symmetry breaking: if gate g does not read gate g-1, the two gates could be swapped; keep them in increasing
    # order of their choice index (choices are listed in a fixed order per gate)
    if symbreak:
        order = {}
        for t in range(s):
            g = n + t
            lst = [((a, b), sel[(g, a, b)]) for a in range(g) for b in range(a + 1, g)] + ([((a, -1), nsel[(g, a)]) for a in range(g)] if k > 0 else [])
            order[g] = lst
        for t in range(1, s - 1):          # the last gate is the output and never moves
            g = n + t; h = g - 1
            rank_h = {key: i for i, (key, _) in enumerate(order[h])}
            for (kb, xb) in order[g]:
                if h in kb:
                    continue
                rb = rank_h.get(kb)
                for (ka, xa) in order[h]:
                    if rb is not None and rank_h[ka] > rb:
                        cls.append([-xa, -xb])
    t0 = time.time()
    from pysat.solvers import Solver
    # CaDiCaL cannot be interrupted through pysat; time-limited calls use Glucose 4
    with (Solver(name='glucose4', bootstrap_with=cls) if timeout else Cadical153(bootstrap_with=cls)) as S:
        if timeout:
            import threading
            tm = threading.Timer(timeout, lambda: S.interrupt()); tm.start()
            ok = S.solve_limited(expect_interrupt=True); tm.cancel()
        else:
            ok = S.solve()
        model = S.get_model() if ok else None
    dt = time.time() - t0
    if ok is None:
        return 'timeout', dt, len(cls)
    if not ok:
        return None, dt, len(cls)
    ms = set(l for l in model if l > 0)
    gates = []
    for t in range(s):
        g = n + t
        for (gg, a, b), x in sel.items():
            if gg == g and x in ms:
                gates.append(('and' if op[g] in ms else 'or', a, b))
        for (gg, a), x in nsel.items():
            if gg == g and x in ms:
                gates.append(('not', a, a))
    assert check(n, tt, gates)
    return gates, dt, len(cls)

def check(n, tt, gates):
    for r in range(1 << n):
        w = [(r >> i) & 1 for i in range(n)]
        for opn, a, b in gates:
            w.append(w[a] & w[b] if opn == 'and' else (w[a] | w[b] if opn == 'or' else 1 - w[a]))
        if w[-1] != (tt >> r) & 1:
            return False
    return True

def graph_tt(E, n=8):
    tt = 0
    for r in range(1 << n):
        if any((r >> a) & 1 and (r >> b) & 1 for a, b in E):
            tt |= 1 << r
    return tt

if __name__ == '__main__':
    if sys.argv[1] == 'tt':
        n = int(sys.argv[2]); tt = int(sys.argv[3], 0); s = int(sys.argv[4]); k = int(sys.argv[5])
    else:
        E = [tuple(map(int, p.split('-'))) for p in sys.argv[2].split(',')]; n = 8; tt = graph_tt(E)
        s = int(sys.argv[3]); k = int(sys.argv[4])
    g, dt, nc = synth(n, tt, s, k, timeout=float(sys.argv[-1]) if len(sys.argv) > (6 if sys.argv[1] == 'tt' else 5) else None)
    print('n', n, 's', s, 'k', k, 'TIMEOUT' if g == 'timeout' else ('SAT' if g else 'UNSAT'), '%.1fs' % dt, 'clauses', nc)
    if g and g != 'timeout':
        print(g)
