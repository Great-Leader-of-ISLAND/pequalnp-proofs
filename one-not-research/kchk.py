#!/usr/bin/env python3
"""Line-by-line Python port of the `chk` search of the Trey Kind engine
(PEqualNP.Outside.L_meta_1673, Apache-2.0), as used in koolkao's merged
PEqualNP.Outside.L_meta_27001 and danielchin's L_meta_29252 (one-NOT wrapper).

Every function mirrors the Lean definition of the same name (section `core`,
plus avl/anySub/startv/topC/chk).  Lean `Bool.rec e t c` is written
`t if c else e`; `Nat.sub` is truncated subtraction `sub`.  Results must agree
with `decide +kernel` on the Lean side; use `selftest` to check this against a
merged file.

Usage:
  python3 -I kchk.py selftest <lean file>      # re-run every root/rt check of a merged file
  python3 -I kchk.py chk <lean file> Z K t     # one chk call with Q = pr(rt, Z)
"""
import re, sys, time

sys.setrecursionlimit(1000000)

def sub(a, b):
    return a - b if a > b else 0

# ---------------------------------------------------------------- data
class Inst:
    """Per-graph data: NN, AA, HX, HY, rawP, TG (and optional rt tables)."""
    def __init__(self, NN, AA, HX, HY, rawP, TG):
        self.NN, self.AA, self.HX, self.HY, self.rawP, self.TG = NN, AA, HX, HY, rawP, TG
        self.FULL = (1 << NN) - 1
        self.FPM = (1 << 64) - 1

def parse_lean(path):
    src = open(path).read()
    def num(expr):
        return int(''.join('%016x' % int(h, 16) if i else '%x' % int(h, 16)
                           for i, h in enumerate(re.findall(r'0x[0-9a-f]+', expr))), 16) if 'Nat.lor' in expr \
            else int(re.search(r'0x[0-9a-f]+', expr).group(0), 16)
    big = {}
    for m in re.finditer(r'^def bigNat_(\d+) : Nat := (.*)$', src, re.M):
        e = m.group(2)
        if 'Nat.lor' in e:
            v = 0
            for h in re.findall(r'0x[0-9a-f]+', e):
                v = (v << 64) | int(h, 16)
        else:
            v = int(re.search(r'0x[0-9a-f]+', e).group(0), 16)
        big[int(m.group(1))] = v
    def get(name):
        m = re.search(r'^def ' + name + r' : (?:Nat|ℕ) := (.*)$', src, re.M)
        if not m:
            return None
        e = m.group(1).strip()
        if e.isdigit():
            return int(e)
        mm = re.match(r'bigNat_(\d+)$', e)
        if mm:
            return big[int(mm.group(1))]
        raise ValueError(name + ': ' + e[:80])
    sfx = '' if get('NN') is not None else '0'   # danielchin's parametrised files use NN0, AA0, ...
    NN = get('NN' + sfx); AA = get('AA' + sfx); HX = get('HX' + sfx); HY = get('HY' + sfx); TG = get('TG' + sfx)
    m = re.search(r'^def rawP' + sfx + r' : List ℕ := \[(.*)\]', src, re.M)
    rawP = [big[int(i)] for i in re.findall(r'bigNat_(\d+)', m.group(1))]
    rts = {}
    for m in re.finditer(r'^def (rt\d+)0? : List \(ℕ × ℕ\) := \[(.*)\]', src, re.M):
        rts[m.group(1)] = [(int(a), int(b)) for a, b in re.findall(r'\((\d+), (\d+)\)', m.group(2))]
    return Inst(NN, AA, HX, HY, rawP, TG), rts, src

# ---------------------------------------------------------------- core
class W:
    __slots__ = ('s', 'a', 'b', 'c', 'r')
    def __init__(self, s, a, b, c, r):
        self.s, self.a, self.b, self.c, self.r = s, a, b, c, r

class X:
    __slots__ = ('w', 's', 'q', 'u')
    def __init__(self, w, s, q, u):
        self.w, self.s, self.q, self.u = w, s, q, u

MM = 214
STATS = {'node': 0}

class Engine:
    def __init__(self, I):
        self.I = I
        self.NN, self.AA, self.HX, self.HY = I.NN, I.AA, I.HX, I.HY
        self._cache = {}

    def sp(self, d, l, s):
        return (s ^ ((s >> self.NN) & l)) & (l if d else (s & l))

    def cov(self, d, l, v):
        x = 0
        for w in v:
            x |= self.sp(d, l, w.s)
        return x

    def twice(self, d, l, v):
        # List.rec 0 (fun w t ih => (sp w &&& cov t) ||| ih)
        out = 0
        n = len(v)
        for i in range(n):
            out |= self.sp(d, l, v[i].s) & self.cov(d, l, v[i + 1:])
        return out

    def hit(self, f, e):
        x = f & e
        return (x & self.HX) != 0 and (x & self.HY) != 0

    def hits(self, f, m):
        for e in m:
            if self.hit(f, e):
                return True
        return False

    def flag(self, d, l, o, w):
        return (self.sp(d, l, w.s) & o) + self.AA

    def rect(self, d, l, o, v):
        m = []
        for w in v:
            f = self.flag(d, l, o, w)
            if self.hits(f, m):
                return True
            m = [f] + m
        return False

    def join(self, k, f, cs, S, O, R):
        if not cs:
            return k([(S, O)] + R)
        c = cs[0]; rest = cs[1:]
        ca, cb = c
        if self.hits(f, ca):
            if self.hits(f, cb):
                return True
            return self.join(k, f, rest, cb + S, ca + O, R)
        else:
            if self.hits(f, cb):
                return self.join(k, f, rest, ca + S, cb + O, R)
            return self.join(k, f, rest, S, O, [c] + R)

    def bip(self, l, o, v, cs):
        if not v:
            return False
        f = self.flag(False, l, o, v[0])
        rest = v[1:]
        return self.join(lambda cs2: self.bip(l, o, rest, cs2), f, cs, [f], [], [])

    def anyE(self, m):
        for i, f in enumerate(m):
            if self.hits(f, m[i + 1:]):
                return True
        return False

    def rmF(self, f, m):
        return [e for e in m if not self.hit(f, e)]

    def star(self, m):
        for i, f in enumerate(m):
            t = m[i + 1:]
            if self.hits(f, t):
                if self.anyE(t):
                    r = self.rmF(f, t)
                    if self.hits(f, r):
                        return False
                    return not self.anyE(r)
                return True
        return True

    def flk(self, l, o, v, k):
        return k([self.flag(False, l, o, w) for w in v])

    def mkX(self, d, l, o, v):
        NN = self.NN
        return [X(w, w.s, w.s >> NN, self.sp(d, l, w.s) & o) for w in v]

    @staticmethod
    def rm(x, y, v, h):
        return h([w for w in v if w.s != x and w.s != y])

    @staticmethod
    def ins(o, v, h):
        for i, w in enumerate(v):
            if w.s <= o.s:
                if o.s == w.s:
                    return False
                return h(v[:i] + [o] + v[i:])
        return h(v + [o])

    @staticmethod
    def child(f, g, mk, z):
        # f is the curried Lean `f : Nat → List W → Bool`, taken here as f(z, v)
        if (z & g) == g:
            return mk(lambda v: f(z, v))
        return False

    def put(self, m, s, x, y, v, h):
        if s == 0:
            return False
        if s == m:
            return False
        return self.ins(W(s, x, y, x | y, 0), v, h)

    def kids(self, c, e, n, z, x, y, a, c_, oa, oc, mk):
        rm = self.rm
        if oa and oc and c(lambda h: mk(lambda r: rm(a, c_, r, h)), z):
            return True
        if n + 1 <= e:
            if oc and c(lambda h: mk(lambda r: rm(c_, c_, r, h)), sub(z, x)):
                return True
            if oa and c(lambda h: mk(lambda r: rm(a, a, r, h)), sub(z, y)):
                return True
        if n + 2 <= e:
            return c(mk, sub(sub(z, x), y))
        return False

    def mid(self, f, m, g, e, n, z, v, a, c, da, dc, s, x, y):
        z2 = sub(z + (a.c & c.c), x | y)
        if (z2 & g) == g:
            return self.kids(lambda mk, zz: self.child(f, g, mk, zz), e, n, z2, a.c, c.c, a.s, c.s,
                             da == 0, dc == 0, lambda h: self.put(m, s, x, y, v, h))
        return False

    @staticmethod
    def pair(h, A, C):
        a, s, q, u = A.w, A.s, A.q, A.u
        c, s2, q2, u2 = C.w, C.s, C.q, C.u
        if h(a, c, (u & s2) ^ u, (u2 & s) ^ u2, s & s2, a.a | c.a, a.b & c.b):
            return True
        return h(a, c, u & q2, u2 & q, s | s2, a.a & c.a, a.b | c.b)

    @staticmethod
    def scan(p, xs):
        for c in xs:
            if p(c):
                return True
        return False

    @staticmethod
    def pairs(h, xs):
        n = len(xs)
        for i in range(n):
            a = xs[i]
            for j in range(i + 1, n):
                if h(a, xs[j]):
                    return True
        return False

    @staticmethod
    def pairsP(q, h, xs):
        for a in xs:
            if a.s == q:
                for c in xs:
                    if c.s != q and h(a, c):
                        return True
        return False

    @staticmethod
    def pairsQ(q, q2, h, xs):
        for a in xs:
            if a.s == q:
                for c in xs:
                    if c.s == q2 and h(a, c):
                        return True
        return False

    @staticmethod
    def fr(xs):
        return [a for a in xs if a.w.r == 0]

    @staticmethod
    def fs(xs):
        return [a for a in xs if a.w.r != 0]

    def pairsN(self, h, xs):
        r = self.fr(xs)
        if self.pairs(h, r):
            return True
        s = self.fs(xs)
        for a in r:
            for c in s:
                if h(a, c):
                    return True
        return False

    def pairsS(self, h, xs):
        return self.pairs(h, self.fs(xs))

    def nots(self, f, m, g, e, n, z, q, v, r):
        for a in r:
            if a.s + 1 == q:
                continue
            s = a.s ^ m
            z2 = sub(z, a.c)          # Lean: st (Nat.sub z a.c) (fun z => ...) rebinds z
            def k(v2, a=a, s=s, z2=z2):
                fs_ = lambda zz, vv: f(s, zz, vv)
                if n <= e and self.child(fs_, g, lambda h: self.rm(a.s, a.s, v2, h), z2):
                    return True
                if n + 1 <= e:
                    return self.child(fs_, g, lambda h: h(v2), sub(z2, a.c))
                return False
            if self.ins(W(s, a.b, a.a, a.c, 0), v, k):
                return True
        return False

    @staticmethod
    def pos(t):
        return t > 0

    def wst(self, d, l, v):
        return l ^ self.twice(d, l, v)

    def node(self, f, d, l, m, g, e, n, z, v, go):
        STATS['node'] += 1
        h = lambda a, c, da, dc, s, x, y: self.mid(f, m, g, e, sub(n, 1), z, v, a, c, da, dc, s, x, y)
        xs = self.mkX(d, l, self.wst(d, l, v), v)
        if n <= e:
            if n + 1 <= e:
                hh = h                                                   # f2
            else:
                hh = lambda a, c, da, dc, s, x, y: (da * dc == 0) and h(a, c, da, dc, s, x, y)   # f1
        else:
            hh = lambda a, c, da, dc, s, x, y: ((da | dc) == 0) and h(a, c, da, dc, s, x, y)    # f0
        return go(lambda A, C: self.pair(hh, A, C), xs)

    @staticmethod
    def prd(t, h):
        if t == 0:
            return False
        return h(t - 1)

    def cv(self, d, l, v, b):
        # b is passed lazily as a thunk
        if d:
            return b()
        if self.cov(d, l, v) == l:
            return b()
        return False

    def tst(self, d, l, e, v, F):
        n = len(v)
        if n == e:
            if self.rect(d, l, self.wst(d, l, v), v):
                return False
            return F(0)
        if n + 1 == e:
            o = self.wst(d, l, v)
            if self.bip(l, o, v, []):
                return False
            if self.flk(l, o, v, self.star):
                return F(0)
            return F(1)
        return F(0)

    def mv(self, F, l, m, g, k, t, z, v, y):
        n = len(v)
        pos = self.pos
        if self.node(lambda zz, vv: F(sub(k, 1), t, zz, vv), pos(t), l, m, g, sub(sub(k, t), y), n, z, v, self.pairsN):
            return True
        def lvl1(s):
            def f1(q, z1, v1):
                def g1(y1):
                    if self.node(lambda zz, vv: F(sub(k, 2), s, zz, vv), pos(s), l, m, g,
                                 sub(sub(sub(k, 1), s), y1), len(v1), z1, v1,
                                 lambda h, xs: self.pairsP(q, h, xs)):
                        return True
                    def lvl2(s2):
                        def f2(q2, z2, v2):
                            def g2(y2):
                                return self.node(lambda zz, vv: F(sub(k, 3), s2, zz, vv), pos(s2), l, m, g,
                                                 sub(sub(sub(k, 2), s2), y2), len(v2), z2, v2,
                                                 lambda h, xs: self.pairsQ(q, q2, h, xs))
                            return self.cv(pos(s2), l, v2, lambda: self.tst(pos(s2), l, sub(sub(k, 1), s2), v2, g2))
                        return self.nots(f2, m, g, sub(sub(sub(k, 1), s2), y1), len(v1), z1, q + 1, v1, v1)
                    return self.prd(s, lvl2)
                return self.cv(pos(s), l, v1, lambda: self.tst(pos(s), l, sub(k, s), v1, g1))
            return self.nots(f1, m, g, sub(sub(k, s), y), n, z, 0, v, v)
        return self.prd(t, lvl1)

    def look(self, l, m, g, fuel):
        key = ('look', l, m, g, fuel)
        if key in self._cache:
            return self._cache[key]
        F = self._look(l, m, g, fuel)
        self._cache[key] = F
        return F

    def _look(self, l, m, g, fuel):
        if fuel == 0:
            return lambda k, t, z, v: True
        ih = self.look(l, m, g, fuel - 1)
        def F(k, t, z, v):
            if len(v) <= 1:
                return True
            return self.tst(self.pos(t), l, sub(k + 1, t), v, lambda y: self.mv(ih, l, m, g, k, t, z, v, y))
        return F

    def look1(self, l, m, g, K, fuel):
        if fuel == 0:
            return lambda k, t, z, v: True
        ih = self.look1(l, m, g, K, fuel - 1)
        def F(k, t, z, v):
            if len(v) <= 1:
                return True
            def body(y):
                if self.node(lambda zz, vv: ih(sub(k, 1), t, zz, vv), self.pos(t), l, m, g, sub(sub(k, t), y), len(v), z, v, self.pairsS):
                    return True
                return self.mv(self.look(l, m, g, K), l, m, g, k, t, z, v, y)
            return self.tst(self.pos(t), l, sub(k + 1, t), v, body)
        return F

    # ------------------------------------------------------------ top level
    @staticmethod
    def hb(H, x):
        return (H >> (x % MM)) & 1 == 1

    def pairsC(self, H, h, xs):
        n = len(xs)
        for i in range(n):
            a = xs[i]
            for j in range(i + 1, n):
                x = xs[j]
                if self.hb(H, a.s + x.s) and h(a, x):
                    return True
        return False

    def topC(self, l, m, g, K, H, ph, k, t, z, v):
        if len(v) <= 1:
            return True
        def body(y):
            L1 = self.look1(l, m, g, K, K)
            if self.node(lambda zz, vv: L1(sub(k, 1), t, zz, vv), self.pos(t), l, m, g, sub(sub(k, t), y), len(v), z, v,
                         lambda h, xs: self.pairsC(H, h, self.fs(xs))):
                return True
            if ph == 1:
                return self.mv(self.look(l, m, g, K), l, m, g, k, t, z, v, y)
            return False
        return self.tst(self.pos(t), l, sub(k + 1, t), v, body)

    @staticmethod
    def hasP(p, v):
        if p == 0:
            return True
        return any(w.s == p for w in v)

    def startv(self, l, m, g, B, K, t, p, H, ph, v):
        if not self.hasP(p, v):
            return False
        if not (len(v) <= sub(K + 1, t)):
            return False
        return self.child(lambda z, r: self.topC(l, m, g, K, H, ph, K, t, z, r), g, lambda h: h(v),
                          sub(B, sum(w.c for w in v)))

    def anySub(self, d, l, v, c, h):
        if not v:
            return h([])
        w = v[0]; t = v[1:]
        if self.anySub(d, l, t, c | self.sp(d, l, w.s), lambda r: h([w] + r)):
            return True
        if (c | self.cov(d, l, t)) == l:
            return self.anySub(d, l, t, c, h)
        return False

    # restrictions
    def kz(self, Z):
        I = self.I
        x = 0
        for i in range(8):
            if (Z >> i) & 1:
                p = I.rawP[i] if i < len(I.rawP) else 0
                x |= (p | (p >> I.NN)) & I.FULL
        return x

    def lz(self, Z):
        return self.AA & (self.kz(Z) ^ self.I.FULL)

    def fz(self, Z):
        return self.I.FPM & (self.kz(Z) ^ self.I.FULL)

    def mz(self, Z):
        return self.lz(Z) | self.fz(Z) | (self.lz(Z) << self.NN)

    def tz(self, Z):
        return self.I.TG & self.mz(Z)

    @staticmethod
    def pL(L):
        x = 0
        for d in reversed(L):
            x = (x << 5) + d
        return x

    def mkW(self, P, s):
        a = self.pL([1 if (s & n) == 0 else 0 for n in P])
        b = self.pL([1 if (s & n) == n else 0 for n in P])
        return W(s, a, b, a | b, 3)

    @staticmethod
    def addS(o, v):
        out = []
        for i, w in enumerate(v):
            if w.s <= o.s:
                if o.s == w.s:
                    return out + v[i:]
                return out + [o] + v[i:]
            out.append(w)
        return out + [o]

    def avl(self, P, m, L):
        acc = []
        for w in reversed(L):
            x = w & m
            if x == 0 or x == m:
                continue
            acc = self.addS(self.mkW(P, x), acc)
        return acc

    def chk(self, E, Q, Z, K, t, H, ph):
        assert E == [], 'only E = [] (six = []) is supported'
        l = self.lz(Z); m = self.mz(Z)
        P = [self.mz(e[0]) for e in Q]
        g = self.pL([16 for _ in Q])
        B = self.pL([16 + sub(K, e[1]) for e in Q])
        p = 0
        v = self.avl(P, m, list(self.I.rawP))
        return self.anySub(self.pos(t), l, v, 0, lambda r: self.startv(l, m, g, B, K, t, p, H, ph, r))

    def pOk(self, Z, Q):
        tzZ, mzZ = self.tz(Z), self.mz(Z)
        if tzZ == 0 or tzZ == mzZ:
            return False
        for e in Q:
            me = self.mz(e[0])
            if (me & mzZ) != me or self.tz(e[0]) == 0 or self.tz(e[0]) == me:
                return False
        return True

FF = (1 << MM) - 1

def pr(T, Z):
    return [e for e in T if (Z & e[0]) == Z and Z != e[0]]

def okT(eng, Q, Z, L, ts, log=None):
    for t in ts:
        t0 = time.time(); n0 = STATS['node']
        r = eng.chk([], Q, Z, sub(L, 1), t, FF, 1)
        if log is not None:
            log.append((Z, L, t, r, round(time.time() - t0, 2), STATS['node'] - n0))
        if r:
            return False
    return True

def okE(eng, Q, e, log=None):
    if not (eng.pOk(e[0], Q) and e[1] <= 15):
        return False
    if any(e[1] <= x[1] for x in Q):
        return True
    return okT(eng, Q, e[0], e[1], range(e[1]), log)

def selftest(path):
    I, rts, src = parse_lean(path)
    eng = Engine(I)
    print('NN', I.NN, 'rt tables', {k: len(v) for k, v in rts.items()})
    order = sorted([k for k in rts if k != 'rt'], key=lambda k: -int(k[2:]))   # rt3, rt2, rt1
    done = []
    for name in order:
        for e in rts[name]:
            log = []
            t0 = time.time()
            ok = okE(eng, pr(done, e[0]), e, log)
            print(name, e, 'okE', ok, '%.1fs' % (time.time() - t0), 'nodes', sum(x[5] for x in log), flush=True)
            if not ok:
                print('   FAIL', log)
        done = rts[name] + done
    rt = [e for k in sorted(rts, key=lambda k: int(k[2:]) if k[2:] else 99) for e in rts[k] if k != 'rt']
    print('pOk 0 rt', eng.pOk(0, rt))
    for m in re.finditer(r'theorem (\w+) : chk \[\] rt0? (\d+) (\d+) (\d+) FF 1 = false', src):
        t0 = time.time(); n0 = STATS['node']
        r = eng.chk([], rt, int(m.group(2)), int(m.group(3)), int(m.group(4)), FF, 1)
        print(m.group(1), 'chk', r, '(expect False)', '%.1fs' % (time.time() - t0), 'nodes', STATS['node'] - n0, flush=True)
    for m in re.finditer(r'theorem (\w+) : okT \[\] rt0? (\d+) (\d+) \[([\d, ]+)\] = true', src):
        t0 = time.time(); log = []
        r = okT(eng, rt, int(m.group(2)), int(m.group(3)), [int(x) for x in m.group(4).split(',')], log)
        print(m.group(1), 'okT', r, '(expect True)', '%.1fs' % (time.time() - t0), [(x[2], x[4]) for x in log], flush=True)

if __name__ == '__main__':
    if sys.argv[1] == 'selftest':
        selftest(sys.argv[2])
    elif sys.argv[1] == 'chk':
        I, rts, src = parse_lean(sys.argv[2])
        eng = Engine(I)
        rt = [e for k in rts if k != 'rt' for e in rts[k]]
        Z, K, t = map(int, sys.argv[3:6])
        t0 = time.time()
        print(eng.chk([], pr(rt, Z), Z, K, t, FF, 1), '%.1fs' % (time.time() - t0), STATS)
