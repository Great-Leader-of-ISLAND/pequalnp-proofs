#!/usr/bin/env python3
"""Per-graph data generator for the Trey Kind / koolkao one-NOT engine (see kchk.py).

Given the edge list of an 8-vertex graph it builds
  * the sample points: 64 single true points, then the pair set
      minT x ({0} u maxF)  u  {(x, x - e_i) : x true, x - e_i false}
    laid out twice: grouped by true point (X segments) and by false point (Y segments),
  * NN, AA, HX, HY, segsX, segsY, rawP, TG exactly in the format of L_meta_27001,
  * the restriction tables rt3, rt2, rt1 (largest L with okE, bottom-up),
  * the largest root bounds:  K0 with chk(K0, t) false for all t <= K0   (=> Imp [] 0 (K0+1))
                              K1 with chk(K1, t) false for all 1 <= t <= K1 (=> one-NOT circuits need K1+1 gates).
The one-NOT statement with a monotone witness of m gates needs K0 >= m-2 and K1 >= m-1.

Usage: python3 -I kgen.py <edges a-b,...> [m]
"""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import kchk
from kchk import Inst, Engine, FF, pr, okE, sub

def func(E):
    def f(x):
        return any((x >> a) & 1 and (x >> b) & 1 for a, b in E)
    return f

PAIR_RULE = 'base'   # 'base' (as in L_meta_27001) or extensions: 'minT_allF', 'h2', 'T_maxF'

def layout(E, fpm_rule='weight', pair_rule=None):
    pair_rule = pair_rule or PAIR_RULE
    f = func(E)
    T = [x for x in range(256) if f(x)]
    F = [x for x in range(256) if not f(x)]
    minT = [x for x in T if all(not f(x & ~(1 << i)) for i in range(8) if (x >> i) & 1)]
    maxF = [x for x in F if all(f(x | (1 << i)) for i in range(8) if not (x >> i) & 1)]
    P = set()
    for x in minT:
        P.add((x, 0))
        for y in maxF:
            P.add((x, y))
    for x in T:
        for i in range(8):
            if (x >> i) & 1 and not f(x ^ (1 << i)):
                P.add((x, x ^ (1 << i)))
    if 'minT_allF' in pair_rule:
        for x in minT:
            for y in F:
                if (y & x) != x:
                    P.add((x, y))
    if 'h2' in pair_rule:
        for x in T:
            for i in range(8):
                for j in range(i + 1, 8):
                    y = x & ~(1 << i) & ~(1 << j)
                    if (x >> i) & 1 and (x >> j) & 1 and not f(y):
                        P.add((x, y))
    if 'T_maxF' in pair_rule:
        for x in T:
            if bin(x).count('1') <= 3:
                for y in maxF:
                    P.add((x, y))
    P = sorted(P)
    used = set(x for x, _ in P)
    rest = [x for x in T if x not in used]
    if fpm_rule.startswith('rand:'):
        import random
        rg = random.Random(int(fpm_rule[5:]))
        cand = rg.sample(rest, len(rest)) + rg.sample(sorted(used), len(used))
    elif fpm_rule == 'weight':
        cand = sorted(rest, key=lambda x: (bin(x).count('1'), x)) + sorted(used, key=lambda x: (bin(x).count('1'), x))
    else:
        cand = sorted(rest) + sorted(used)
    fpm = cand[:64]
    assert len(fpm) == 64, 'fewer than 64 true points'
    lo = {}; hi = {}
    for j, x in enumerate(fpm):
        lo[j] = x
    AA = 0
    p = 63
    segX = []
    byT = {}
    for x, y in P:
        byT.setdefault(x, []).append(y)
    for x in sorted(byT):
        s1 = p
        for y in sorted(byT[x]):
            p += 1; lo[p] = x; hi[p] = y; AA |= 1 << p
        p += 1
        segX.append((s1, p))
    segY = []
    byF = {}
    for x, y in P:
        byF.setdefault(y, []).append(x)
    for y in sorted(byF):
        s1 = p
        for x in sorted(byF[y]):
            p += 1; lo[p] = x; hi[p] = y; AA |= 1 << p
        p += 1
        segY.append((s1, p))
    NN = p + 1
    rawP = []
    for i in range(8):
        w = 0
        for j, x in lo.items():
            if (x >> i) & 1:
                w |= 1 << j
        for j, y in hi.items():
            if (y >> i) & 1:
                w |= 1 << (NN + j)
        rawP.append(w)
    HX = 0
    for _, b in segX:
        HX |= 1 << b
    HY = 0
    for _, b in segY:
        HY |= 1 << b
    TG = AA | ((1 << 64) - 1)
    I = Inst(NN, AA, HX, HY, rawP, TG)
    return I, segX, segY, dict(T=T, F=F, minT=minT, maxF=maxF, P=P, fpm=fpm)

def best_L(eng, Q, Z, lo=1, hi=15):
    """largest L in [lo, hi] with okE(Q, (Z, L)); 0 if none."""
    best = 0
    for L in range(lo, hi + 1):
        if okE(eng, Q, (Z, L)):
            best = L
        else:
            break
    return best

def tables(eng, verbose=False, cap=15):
    rt = {3: [], 2: [], 1: []}
    for k in (3, 2, 1):
        above = [e for kk in range(3, k, -1) for e in rt[kk]]
        for Z in range(256):
            if bin(Z).count('1') != k:
                continue
            Q = pr(above, Z)
            if not eng.pOk(Z, Q):
                continue
            L = best_L(eng, Q, Z, hi=cap)
            if L > 0:
                rt[k].append((Z, L))
        if verbose:
            print('rt%d' % k, rt[k], flush=True)
    return rt

def root_bounds(eng, rt_all, kmax=15):
    """K0 = max K with chk(K, t) false for every t in 0..K; K1 = same for t in 1..K."""
    def ok(K, ts):
        return all(not eng.chk([], rt_all, 0, K, t, FF, 1) for t in ts)
    K0 = None
    for K in range(1, kmax):
        if ok(K, range(K + 1)):
            K0 = K
        else:
            break
    K1 = None
    for K in range(max(1, (K0 or 1)), kmax):
        if ok(K, range(1, K + 1)):
            K1 = K
        else:
            break
    return K0, K1

def run(E, m=None, verbose=False):
    t0 = time.time()
    I, segX, segY, info = layout(E)
    eng = Engine(I)
    rt = tables(eng, verbose)
    rt_all = rt[1] + rt[2] + rt[3]
    assert eng.pOk(0, rt_all)
    K0, K1 = root_bounds(eng, rt_all)
    res = dict(NN=I.NN, pairs=len(info['P']), K0=K0, K1=K1, rt=rt, secs=round(time.time() - t0, 1))
    if m is not None:
        res['ok'] = (K0 is not None and K1 is not None and K0 >= m - 2 and K1 >= m - 1)
    return res, I, segX, segY, info

if __name__ == '__main__':
    E = [tuple(map(int, p.split('-'))) for p in sys.argv[1].split(',')]
    m = int(sys.argv[2]) if len(sys.argv) > 2 else None
    res, I, segX, segY, info = run(E, m, verbose=('-v' in sys.argv))
    print('NN', res['NN'], 'pairs', res['pairs'], 'K0', res['K0'], 'K1', res['K1'], 'free-NOT bound', (res['K0'] or 0) + 1,
          'one-NOT bound', (res['K1'] or 0) + 1, 'm', m, 'ok', res.get('ok'), '%ss' % res['secs'],
          'rt sizes', [len(res['rt'][k]) for k in (3, 2, 1)])
