"""Four Baer pairs and at most six invariant boxes. Read the actual 9348 matrix."""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import product
import json
from pathlib import Path
import resource
from time import process_time

from pysat.card import CardEnc, EncType

from pg4_baer_tiles import pull_action
from rectangle import cover_failure, members, mask_of, parse_statement
from sat_backend import audit_clauses, solve


count = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def permute(mask, perm):
    return mask_of(perm[i] for i in members(mask))


def geometry(problem, action):
    _, g, h, fixed_rows, fixed_cols = action
    outer_rows = [i for i in range(21) if i < g[i]]
    outer_cols = [i for i in range(21) if i < h[i]]
    types = []
    for i, x in enumerate(outer_rows):
        for j, y in enumerate(outer_cols):
            direct = problem.rows[x] >> y & 1
            reverse = problem.rows[x] >> h[y] & 1
            if direct == reverse:
                assert not direct
                continue
            allowed = h[y] if direct else y
            types.append((i, j, direct, x, allowed))
    assert len(types) == 28 and len(fixed_rows) == len(fixed_cols) == 7
    reps = [(i,j) for i,row in enumerate(problem.rows) for j in range(21)
            if not row >> j & 1 and (i,j) <= (g[i], h[j])]
    assert len(reps) == 182
    return types, reps


def outer_oracle(types):
    bycol = [[(flag,i,sign) for flag,(i,j,sign,_,_) in enumerate(types) if j == col]
             for col in range(7)]
    footprints = set()
    for rows in product((-1,0,1), repeat=7):
        # Changing the chosen representative complements every selected sign.
        if next((v for v in rows if v != -1), -1) != 0:
            continue
        footprint = 0
        for entries in bycol:
            halves = [0,0]
            for flag,i,sign in entries:
                if rows[i] != -1:
                    halves[sign ^ rows[i]] |= 1 << flag
            if not (halves[0] and halves[1]):
                footprint |= halves[0] | halves[1]
        if count(footprint) >= 4:
            footprints.add(footprint)
    frames = sorted(footprints, key=lambda x:(-count(x), x))
    assert frames and count(frames[0]) == 8
    maximal = []
    for frame in frames:
        if not any(frame & ~old == 0 for old in maximal):
            maximal.append(frame)
    by_flag = [mask_of(idx for idx,f in enumerate(maximal) if f >> flag & 1)
               for flag in range(28)]
    counts = [count(m) for m in by_flag]
    order = sorted(range(28), key=counts.__getitem__)
    all_types = (1 << 28)-1

    @lru_cache(maxsize=100000)
    def fit(missing, budget):
        if not missing:
            return True
        if not budget or count(missing) > 8 * budget:
            return False
        flags = [f for f in order if missing >> f & 1]
        pool = by_flag[flags[0]]
        if budget == 1:
            for f in flags[1:]:
                pool &= by_flag[f]
                if not pool:
                    return False
            return bool(pool)
        for idx in members(pool):
            pending = missing & ~maximal[idx]
            if count(pending) <= 8 * (budget-1) and fit(pending, budget-1):
                return True
        return False

    return all_types, maximal, fit


def maximal_rectangles(problem):
    """All Galois-closed nonempty boxes, with no numerical area cutoff."""
    full = (1 << problem.cols) - 1
    columns = {full}
    for row in problem.rows:
        allowed = full ^ row
        columns.update([b & allowed for b in columns])
    for b in sorted(columns):
        if b:
            a = mask_of(i for i,row in enumerate(problem.rows) if not (row & b))
            if a:
                yield a,b


def box_image(box, g,h):
    return permute(box[0],g), permute(box[1],h)


def hits(box,r,c):
    return box[0] >> r & box[1] >> c & 1


def catalog(problem, action, types, all_types, fit):
    _,g,h,_,_ = action
    fixed = []
    paired = []
    counts = Counter()
    for box in maximal_rectangles(problem):
        other = box_image(box,g,h)
        if other < box:
            continue
        if other == box:
            fixed.append(box)
            continue
        s = mask_of(k for k,(_,_,_,r,c) in enumerate(types)
                    if hits(box,r,c) or hits(other,r,c))
        counts[count(s)] += 1
        if count(s) >= 4 and fit(all_types ^ s,3):
            paired.append((box,other,s))
    return fixed,paired,dict(sorted(counts.items()))


def anchor_reps(paired, action, generators):
    """Cheap, explicitly checked subgroup; smaller orbits are harmless."""
    _,g,h,_,_ = action
    dense = {p[0] for p in paired if count(p[2]) >= 7}
    commuting = [(a['rows'],a['cols']) for a in generators
                 if all(g[a['rows'][i]] == a['rows'][g[i]]
                        and h[a['cols'][i]] == a['cols'][h[i]] for i in range(21))]
    representatives = []
    while dense:
        start = min(dense)
        dense.remove(start)
        representatives.append(start)
        work = [start]
        while work:
            box = work.pop()
            for u,v in commuting:
                image = box_image(box,u,v)
                image = min(image, box_image(image,g,h))
                if image in dense:
                    dense.remove(image)
                    work.append(image)
    return representatives


def exact_case(rep, fixed, paired, all_types, fit, cells, seconds, problem):
    A,B,anchor = next(p for p in paired if p[0]==rep)
    rest = [(a,b,s) for a,b,s in paired if a!=A and fit(all_types & ~(s|anchor),2)]
    covered = {(r,c) for r,c in cells if hits(A,r,c) or hits(B,r,c)}
    still = [rc for rc in cells if rc not in covered]
    physical = [(f,) for f in fixed] + [(a,b) for a,b,_ in rest]
    clauses = [[i+1 for i,orbit in enumerate(physical)
                if any(hits(t,r,c) for t in orbit)] for r,c in still]
    top = len(physical)
    for numbers,limit in ((list(range(1,len(fixed)+1)),6),
                          (list(range(len(fixed)+1,len(physical)+1)),3)):
        if len(numbers) > limit:
            card = CardEnc.atmost(lits=numbers,bound=limit,top_id=top,
                                  encoding=EncType.seqcounter)
            clauses.extend(card.clauses)
            top = card.nv
    sat, model = solve(clauses,seconds)
    report = dict(anchor=rep,area=count(rep[0])*count(rep[1]),
                  anchor_flags=count(anchor), fixed_candidates=len(fixed),
                  other_pair_candidates=len(rest), clauses=len(clauses), variables=top,
                  status={True:'SAT',False:'SCOPED_UNSAT',None:'TIMEOUT'}[sat])
    if sat:
        audit_clauses(clauses,model)
        positive = set(model)
        boxes = [A,B]+[r for k,orbit in enumerate(physical,1) if k in positive for r in orbit]
        error = cover_failure(problem,boxes)
        if error:
            raise ValueError(error)
        report.update(rectangles=boxes,verified_public_cells=441)
    return report


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--case',type=int,help='zero-based exact physical anchor orbit')
    ap.add_argument('--seconds',type=float,default=0.55)
    ap.add_argument('--catalog',action='store_true',help='generate all physical anchor representatives')
    ap.add_argument('--output',type=Path,required=True)
    options = ap.parse_args()
    if not 0 < options.seconds <= 1.4 or (options.case is not None and options.case<0):
        ap.error('expected a nonnegative case and a wall limit in (0,1.4]')
    resource.setrlimit(resource.RLIMIT_CPU,(2,2))
    t = process_time()
    evidence = Path(__file__).resolve().parent/'evidence'
    p = parse_statement((evidence/'9348-statement.txt').read_text())
    assert len(p.rows)==p.cols==21 and p.limit==14
    source = json.loads((evidence/'9341-hyperoval-generators.json').read_text())
    action = pull_action(p,source)
    types,cells = geometry(p,action)
    all_types,frames,fit = outer_oracle(types)
    possible = fit(all_types,4)
    result = dict(unit='L-meta-9348',scope='four Baer pairs and at most six fixed boxes',
                  action=action[0],maximal_special_footprints=len(frames),
                  special_histogram=dict(sorted(Counter(count(f) for f in frames).items())),
                  outer_cover_possible=possible,lean_verified=False)
    if not possible:
        result.update(status='SCOPED_UNSAT_OUTER')
    elif options.catalog or options.case is not None:
        fixed,paired,hist = catalog(p,action,types,all_types,fit)
        for a in source['generators']:
            g,h = a['rows'],a['cols']
            assert sorted(g)==sorted(h)==list(range(21))
            assert all((p.rows[i] >> j & 1)==(p.rows[g[i]] >> h[j] & 1)
                       for i in range(21) for j in range(21))
        anchors = anchor_reps(paired,action,source['generators'])
        result.update(fixed=len(fixed),paired_after_filter=len(paired),
                      raw_pair_histogram=hist,anchor_orbits=len(anchors),anchors=anchors)
        if not anchors:
            result.update(status='SCOPED_UNSAT_NO_ANCHOR')
        if options.case is not None and anchors:
            if options.case >= len(anchors):
                ap.error('case index exceeds the actual orbit list')
            result['case'] = exact_case(anchors[options.case],fixed,paired,
                                        all_types,fit,cells,options.seconds,p)
    result['cpu_seconds']=round(process_time()-t,6)
    with options.output.open('x') as fp:
        json.dump(result,fp,indent=2)
        fp.write('\n')
    print({k:v for k,v in result.items() if k not in ('anchors','case')})
    if 'case' in result:
        print({k:v for k,v in result['case'].items() if k!='rectangles'})


if __name__=='__main__':
    main()
