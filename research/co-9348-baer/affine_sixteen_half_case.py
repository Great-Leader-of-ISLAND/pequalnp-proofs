"""Exact SAT for one normalized 4+4+4+2+2 scalar-orbit calibration case."""

import argparse
from dataclasses import replace
from itertools import combinations, permutations
import json
from pathlib import Path
import resource
from time import process_time

from rectangle import parse_statement, cover_failure, mask_of
from sat_backend import audit_clauses, solve


class Formula:
    def __init__(self):
        self.clauses = [[1]]
        self.top = 1
        self.cache = {}

    def var(self):
        self.top += 1
        return self.top

    def both(self, literals):
        items = frozenset(literals) - {1}
        if -1 in items or any(-v in items for v in items):
            return -1
        if not items:
            return 1
        if len(items) == 1:
            return next(iter(items))
        if items not in self.cache:
            z = self.var()
            self.cache[items] = z
            self.clauses.extend([v, -z] for v in items)
            self.clauses.append([z] + [-v for v in items])
        return self.cache[items]

    def either(self, literals):
        return -self.both(-v for v in literals)

    def different(self, u, v):
        return self.either((self.both((u, -v)), self.both((-u, v))))


POINTS = tuple((x, y) for x in range(5) for y in range(5))
LINES = tuple((j, b) for j in range(6) for b in range(5))


def scale(k, p):
    return (k*p[0] % 5, k*p[1] % 5)


def radial(j):
    return (0, 1) if j == 5 else (1, j)


def intercept(j, p):
    return p[0] if j == 5 else (p[1]-j*p[0]) % 5


def directions(case):
    # Normalize the labelled edges 01,02,03 using PGL2(5).
    tail = list(permutations((2, 3, 4)))[case]
    edges = list(combinations(range(4), 2))
    return dict(zip(edges, (0, 1, 5) + tail))


def encode(case, required=None):
    edge = directions(case)
    form = Formula()
    bases = []
    for g, period in enumerate((4, 4, 4, 2, 2)):
        A = {p: -1 for p in POINTS}
        if g == 0:
            i = edge[2, 3]
            A[0, 0] = 1
            A[radial(i)] = A[scale(2, radial(i))] = 1
            for j in range(6):
                if j == i:
                    continue
                vals = [form.var() for _ in range(4)]
                for k, v in enumerate(vals, 1):
                    A[scale(k, radial(j))] = v
                # At most one antipodal class on each other ray. All four
                # singleton subsets and both complete opposite pairs survive.
                for a in (vals[0], vals[3]):
                    for b in (vals[1], vals[2]):
                        form.clauses.append([-a, -b])
        else:
            rays = sorted(j for e, j in edge.items() if g-1 in e)
            for j in rays:
                if period == 2:
                    a, b = form.var(), form.var()
                    vals = [a, b, b, a]
                else:
                    vals = [form.var() for _ in range(4)]
                for k, v in enumerate(vals, 1):
                    A[scale(k, radial(j))] = v
                form.clauses.append(list(dict.fromkeys(vals)))
            # An orbit may independently choose any rotated initial base.
            form.clauses.append([A[radial(rays[0])]])
            factor = 4 if period == 4 else 2
            form.clauses.append([form.either(
                form.different(A[p], A[scale(factor, p)]) for p in POINTS)])
        # Enlarging B to all affine lines missing A keeps both incidence
        # soundness and the period, which is already exact on its point side.
        B = {(j, b): form.both(-A[p] for p in POINTS if intercept(j, p) == b)
             for j, b in LINES}
        form.clauses.append([form.either(B.values())])
        bases.append((A, B, period))

    # The six origin-line-class cells at the origin, plus 24 cells at each
    # of the six ray representatives, give one representative per zero orbit.
    reps = [((0, 0), (j, 1)) for j in range(6)]
    reps += [(radial(i), (j, b)) for i in range(6) for j, b in LINES
             if intercept(j, radial(i)) != b]
    assert len(reps) == 150
    form.cell_hits = {}
    for p, (j, b) in reps:
        hit = []
        for A, B, period in bases:
            for k in range(period):
                inv = pow(3, k, 5)
                hit.append(form.both((A[scale(inv, p)], B[j, b*inv % 5])))
        literal = form.either(hit)
        form.cell_hits[p, (j, b)] = literal
        if required is None or (p, (j, b)) in required:
            form.clauses.append([literal])
    return form, bases


def public_cover(model, bases, problem, labels):
    true = set(model)
    assert sorted(labels) == list(range(25))
    signatures = {tuple(row >> c & 1 for row in problem.rows): c for c in range(30)}
    cols = {}
    for j, b in LINES:
        signature = [0] * 25
        for n, p in enumerate(POINTS):
            signature[labels[n]] = int(intercept(j, p) == b)
        cols[j, b] = signatures[tuple(signature)]
    if len(set(cols.values())) != 30:
        raise ValueError("affine lines disagree with public calibration matrix")
    rectangles = []
    for A, B, period in bases:
        orbit = []
        for n in range(period):
            h = pow(2, n, 5)
            pts = [scale(h, p) for p in POINTS if A[p] in true]
            rows = mask_of(labels[5*x+y] for x, y in pts)
            lines = mask_of(cols[j, b*h % 5] for j, b in LINES if B[j, b] in true)
            orbit.append((rows, lines))
        if len(set(orbit)) != period:
            raise ValueError("decoded orbit size disagrees with prescribed period")
        rectangles.extend(orbit)
    if len(set(rectangles)) != 16:
        raise ValueError("expected 16 different physical rectangles")
    err = cover_failure(replace(problem, limit=16), rectangles)
    if err:
        raise ValueError(err)
    return rectangles


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--case", required=True, type=int, choices=range(6))
    cli.add_argument("--seconds", default=1.0, type=float)
    cli.add_argument("--output", type=Path, required=True)
    args = cli.parse_args()
    base = Path(__file__).resolve().parent / "evidence"
    if not 0 < args.seconds <= 1.75:
        cli.error("use a solver allowance in (0, 1.75] seconds")
    # Includes construction, SAT, and decoding. The timer normally returns
    # control before this hard, single-process CPU ceiling is reached.
    resource.setrlimit(resource.RLIMIT_CPU, (2, 2))
    start = process_time()
    form, bases = encode(args.case)
    built = process_time()
    status, model = solve(form.clauses, args.seconds)
    result = {"scope": "affine scalar intermediate 16, exact labelled 4+4+4+2+2 case",
              "case": args.case, "directions": list(directions(args.case).values()),
              "variables": form.top, "clauses": len(form.clauses),
              "build_cpu": round(built-start, 6),
              "status": {True: "SAT", False: "REPRESENTATIVE_UNSAT", None: "TIMEOUT"}[status],
              "lean_verified": False}
    if status:
        audit_clauses(form.clauses, model)
        problem = parse_statement((base / "affine-10027-statement.txt").read_text())
        labels = json.loads((base / "affine-isomorphism.json").read_text())
        result["rectangles"] = public_cover(model, bases, problem, labels["canonical_cell_to_public_row"])
        result["verified_public_cells"] = 750
    result["cpu_seconds"] = round(process_time()-start, 6)
    with args.output.open("x") as f:
        json.dump(result, f, indent=2)
        f.write("\n")
    print({k: v for k, v in result.items() if k != "rectangles"})


if __name__ == "__main__":
    main()
