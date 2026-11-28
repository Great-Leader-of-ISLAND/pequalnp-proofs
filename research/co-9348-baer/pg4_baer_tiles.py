"""Exact Frobenius-pair extensions of a fixed Fano tiling for the public 14-box problem."""

import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import resource
from time import process_time

from affine_sixteen_half_case import Formula
from rectangle import cover_failure, mask_of, parse_statement
from sat_backend import audit_clauses, solve


N = 21


def pull_action(problem, source):
    rows = problem.rows
    for entry in source["generators"]:
        g, h = entry["rows"], entry["cols"]
        if (sorted(g) != list(range(N)) or sorted(h) != list(range(N))
                or any(g[g[i]] != i or h[h[i]] != i for i in range(N))):
            continue
        P = tuple(i for i in range(N) if g[i] == i)
        L = tuple(i for i in range(N) if h[i] == i)
        if len(P) != 7 or len(L) != 7:
            continue
        assert all(((rows[i] >> j) & 1) == ((rows[g[i]] >> h[j]) & 1)
                   for i in range(N) for j in range(N))
        assert all(sum((rows[p] >> l) & 1 for l in L) == (3 if p in P else 1)
                   for p in range(N))
        assert all(sum((rows[p] >> l) & 1 for p in P) == (3 if l in L else 1)
                   for l in range(N))
        assert all(sum((rows[p] >> l) & (rows[q] >> l) & 1 for l in L) == 1
                   for p, q in combinations(P, 2))
        return entry["name"], g, h, P, L
    raise ValueError("no checked Baer involution in the supplied concrete generators")


def fixed_tiles(problem, P, L, layout, index):
    transpose = layout.endswith("col")
    X, Y = (L, P) if transpose else (P, L)

    def inc(x, y):
        p, l = (y, x) if transpose else (x, y)
        return (problem.rows[p] >> l) & 1

    pair_points = {x for x in X if inc(x, Y[index])} if layout.startswith("mixed") else set()
    tiles = [({x}, {y for y in Y if not inc(x,y)}) for x in X if x not in pair_points]
    for x, z in combinations(sorted(pair_points), 2):
        tiles.append(({x,z}, {y for y in Y if not inc(x,y) and not inc(z,y)}))
    if transpose:
        tiles = [(b,a) for a,b in tiles]
    mult = Counter((p,l) for a,b in tiles for p in a for l in b)
    assert len(tiles) == 7 and all(len(a)*len(b) == 4 for a,b in tiles)
    assert mult == Counter((p,l) for p in P for l in L if not ((problem.rows[p] >> l) & 1))
    return tiles


def encode(problem, action, layout, index):
    _, g, h, P, L = action
    tiles = fixed_tiles(problem, P, L, layout, index)
    F = Formula()
    choices = []
    for left, right in tiles:
        # Direct public incidence constraints include both orientations of each
        # outer matching. No unstated one-sign assumption is needed.
        A = [int(p in left)*2-1 if p in P else F.var() for p in range(N)]
        B = [int(l in right)*2-1 if l in L else F.var() for l in range(N)]
        for p, row in enumerate(problem.rows):
            for l in range(N):
                if row >> l & 1:
                    F.clauses.append([-A[p], -B[l]])
        different = []
        for vals, perm in ((A,g), (B,h)):
            for i in range(N):
                if i < perm[i]:
                    # Lexicographically orient each pair of conjugate boxes.
                    F.clauses.append(different[:] + [vals[i], -vals[perm[i]]])
                    different.append(F.different(vals[i], vals[perm[i]]))
        F.clauses.append(different)
        choices.append((A,B))
    reps = [(p,l) for p in range(N) for l in range(N)
            if not ((problem.rows[p] >> l) & 1) and (p,l) <= (g[p],h[l])]
    assert len(reps) == 182
    for p,l in reps:
        hits = []
        for A,B in choices:
            hits.extend((F.both((A[p], B[l])), F.both((A[g[p]], B[h[l]]))))
        F.clauses.append([F.either(hits)])
    return F,choices


def decode(problem, action, choices, model):
    _, g, h, _, _ = action
    pos = set(model)
    result = []
    for A,B in choices:
        X = [i for i in range(N) if A[i] in pos]
        Y = [j for j in range(N) if B[j] in pos]
        result.extend([(mask_of(X),mask_of(Y)),
                       (mask_of(g[i] for i in X),mask_of(h[j] for j in Y))])
    if len(set(result)) != 14:
        raise ValueError("a conjugate pair or a Fano tile was duplicated")
    fail = cover_failure(problem, result)
    if fail:
        raise ValueError(fail)
    return result


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("layout", choices=["star-row","star-col","mixed-row","mixed-col"])
    cli.add_argument("--index",type=int,choices=range(7),default=0)
    cli.add_argument("--seconds",type=float,default=1.1)
    cli.add_argument("--output",type=Path,required=True)
    args = cli.parse_args()
    if not 0 < args.seconds <= 1.65:
        cli.error("use a wall allowance in (0,1.65]")
    resource.setrlimit(resource.RLIMIT_CPU, (2,2))
    start = process_time()
    folder = Path(__file__).resolve().parent / "evidence"
    problem = parse_statement((folder/"9348-statement.txt").read_text())
    assert len(problem.rows) == 21 and problem.cols == 21 and problem.limit == 14
    action = pull_action(problem, json.loads((folder/"9341-hyperoval-generators.json").read_text()))
    F, choices = encode(problem,action,args.layout,args.index)
    built = process_time()
    sat, model = solve(F.clauses, args.seconds)
    data = {"unit":"L-meta-9348", "scope":"seven nonfixed pairs under one verified Baer involution",
            "layout":args.layout, "index":args.index, "action":action[0],
            "fixed_rows":action[3], "fixed_cols":action[4], "zero_cell_orbits":182,
            "variables":F.top, "clauses":len(F.clauses),
            "status":{True:"SAT",False:"SCOPED_UNSAT",None:"TIMEOUT"}[sat],
            "build_cpu":round(built-start,6), "lean_verified":False}
    if sat:
        audit_clauses(F.clauses,model)
        data.update(rectangles=decode(problem,action,choices,model),verified_public_cells=441)
    data["cpu_seconds"] = round(process_time()-start,6)
    with args.output.open("x") as f:
        json.dump(data,f,indent=2)
        f.write("\n")
    print({k:v for k,v in data.items() if k!="rectangles"})


if __name__ == "__main__":
    main()
