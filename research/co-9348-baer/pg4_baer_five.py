"""P=5/F=4 Baer covers, with an exact high-footprint physical anchor per case."""
import argparse
from collections import Counter, deque
from itertools import permutations
import json
from pathlib import Path
import resource
from time import process_time

from affine_sixteen_half_case import Formula
from pg4_baer_four import count, geometry, maximal_rectangles, permute
from pg4_baer_tiles import pull_action
from rectangle import cover_failure, mask_of, parse_statement
from sat_backend import audit_clauses, solve


def centralizer(rows, action):
    """Lift generators of all fixed-Fano automorphisms via exterior sign equations."""
    _,g,h,P,L = action
    LP = {frozenset(p for p in P if rows[p] >> l & 1):l for l in L}
    S = tuple(LP)
    orbit_r = {l:next(i for i in range(21) if i < g[i] and rows[i] >> l & 1) for l in L}
    orbit_c = {p:next(j for j in range(21) if j < h[j] and rows[p] >> j & 1) for p in P}
    gens, fano_gens = [], []
    identity = tuple(range(7))
    reached = {identity}
    for perm in permutations(range(7)):
        if perm in reached:
            continue
        fp = dict(zip(P,(P[i] for i in perm)))
        target = [frozenset(fp[p] for p in lset) for lset in S]
        if any(t not in LP for t in target):
            continue
        fl = {LP[s]:LP[t] for s,t in zip(S,target)}
        equations = [(l,p, (rows[orbit_r[l]] >> orbit_c[p] & 1)
                           ^ (rows[orbit_r[fl[l]]] >> orbit_c[fp[p]] & 1))
                     for l in L for p in P if not (rows[p] >> l & 1)]
        er,ec = {L[0]:0},{}
        for _ in range(14):
            for l,p,v in equations:
                if l in er:
                    ec[p]=er[l]^v
                if p in ec:
                    er[l]=ec[p]^v
        assert len(er)==len(ec)==7 and all(er[l]^ec[p]==v for l,p,v in equations)
        u,v = list(range(21)),list(range(21))
        for p in P:
            u[p]=fp[p]
            y = orbit_c[fp[p]]
            v[orbit_c[p]]=h[y] if ec[p] else y
            v[h[orbit_c[p]]]=h[v[orbit_c[p]]]
        for l in L:
            v[l]=fl[l]
            x=orbit_r[fl[l]]
            u[orbit_r[l]]=g[x] if er[l] else x
            u[g[orbit_r[l]]]=g[u[orbit_r[l]]]
        assert sorted(u)==sorted(v)==list(range(21))
        assert all((rows[i]>>j&1)==(rows[u[i]]>>v[j]&1) for i in range(21) for j in range(21))
        assert all(g[u[i]]==u[g[i]] and h[v[i]]==v[h[i]] for i in range(21))
        gens.append((u,v))
        fano_gens.append(perm)
        reached={identity}
        work=[identity]
        while work:
            a=work.pop()
            for b in fano_gens:
                c=tuple(b[i] for i in a)
                if c not in reached:
                    reached.add(c)
                    work.append(c)
    assert len(reached)==168
    return gens


def chunks(perm, scale=1):
    return [[mask_of(scale*perm[7*k+i] for i in range(7) if sub>>i&1)
             for sub in range(128)] for k in range(3)]


def use(mask,table):
    return table[0][mask&127] | table[1][mask>>7&127] | table[2][mask>>14&127]


def anchors(problem,action,types):
    _,g,h,_,_=action
    T,U=chunks(g),chunks(h)
    spread=chunks(list(range(21)),21)
    special=mask_of(21*r+c for _,_,_,r,c in types)
    high={}
    histogram=Counter()
    for a,b in maximal_rectangles(problem):
        ar,br=use(a,T),use(b,U)
        if (a,b)>=(ar,br):
            continue
        union=use(a,spread)*b | use(ar,spread)*br
        flags=count(special & union)
        assert flags<=8
        histogram[flags]+=1
        if flags>=6:
            high[a,b]=flags
    generators=[(chunks(u),chunks(v)) for u,v in centralizer(problem.rows,action)]
    reps=[]
    while high:
        start=next(iter(high))
        flags=high.pop(start)
        q=deque([start])
        orbit=[start]
        while q:
            a,b=q.popleft()
            for t,u in generators:
                image=(use(a,t),use(b,u))
                other=(use(image[0],T),use(image[1],U))
                image=min(image,other)
                if image in high:
                    assert high.pop(image)==flags
                    q.append(image)
                    orbit.append(image)
        reps.append((flags,min(orbit),len(orbit)))
    reps.sort(key=lambda x:(-x[0],-count(x[1][0])*count(x[1][1]),x[1]))
    return reps,dict(sorted(histogram.items()))


def lex_le(F,left,right):
    """Clause before appending the first differing bit, order 0<1."""
    diff=[]
    for a,b in zip(left,right):
        if a==b:
            continue
        F.clauses.append(diff[:] + [-a,b])
        diff.append(F.different(a,b))
    return diff


def exact(problem,action,types,cells,box,score,seconds):
    _,g,h,_,_=action
    F=Formula()
    axes=[]
    for moving in [True]*4+[False]*4:
        sides=[]
        for perm in (g,h):
            v=[None]*21
            for i in range(21):
                if v[i] is None:
                    v[i]=F.var()
                    if not moving:
                        v[perm[i]]=v[i]
            sides.append(v)
        A,B=sides
        # C=A^perp and A=C^perp give all maximal nonempty boxes.
        for i,row in enumerate(problem.rows):
            neighbors=[B[j] for j in range(21) if row>>j&1]
            for b in neighbors:
                F.clauses.append([-A[i],-b])
            F.clauses.append([A[i]]+neighbors)
        for j in range(21):
            F.clauses.append([B[j]]+[A[i] for i,row in enumerate(problem.rows) if row>>j&1])
        F.clauses.extend([A[:],B[:]])
        if moving:
            diff=lex_le(F,A+B,[A[g[i]] for i in range(21)]+[B[h[j]] for j in range(21)])
            F.clauses.append(diff)
        axes.append(sides)
    for group in (axes[:4],axes[4:]):
        for (_,B),(_,C) in zip(group,group[1:]):
            # C uniquely determines its closed box. Preserve order equivalence.
            lex_le(F,B,C)
    a,b=box
    ar,br=permute(a,g),permute(b,h)
    special={(r,c) for _,_,_,r,c in types}
    actual=[[] for _ in range(4)]
    for r,c in cells:
        hit=[]
        for k,(A,B) in enumerate(axes):
            t=F.both((A[r],B[c]))
            if k<4:
                t=F.either((t,F.both((A[g[r]],B[h[c]]))))
                if (r,c) in special:
                    actual[k].append(t)
            hit.append(t)
        if not ((a>>r & b>>c & 1) or (ar>>r & br>>c & 1)):
            F.clauses.append(hit)
    # Every cover has an anchor of maximal matching score. The lower score
    # bound per remaining moving box only uses the independently proved P=4
    # obstruction; coverage by four plus any fixed boxes cannot suffice.
    from pysat.card import CardEnc,EncType
    for hits in actual:
        assert len(hits)==28
        F.clauses.append(hits)
        counter=CardEnc.atmost(lits=hits,bound=score,top_id=F.top,encoding=EncType.seqcounter)
        F.top=counter.nv
        F.clauses.extend(counter.clauses)
    sat,model=solve(F.clauses,seconds)
    result=dict(status={True:'SAT',False:'SCOPED_UNSAT',None:'TIMEOUT'}[sat],
                variables=F.top,clauses=len(F.clauses))
    if sat:
        audit_clauses(F.clauses,model)
        positive=set(model)
        boxes=[box,(ar,br)]
        for k,(A,B) in enumerate(axes):
            aa=mask_of(i for i in range(21) if A[i] in positive)
            bb=mask_of(j for j in range(21) if B[j] in positive)
            boxes.append((aa,bb))
            if k<4:
                boxes.append((permute(aa,g),permute(bb,h)))
        error=cover_failure(problem,boxes)
        if error:
            raise ValueError(error)
        result.update(rectangles=boxes,verified_public_cells=441)
    return result


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    mode=cli.add_mutually_exclusive_group()
    mode.add_argument('--case',type=int)
    mode.add_argument('--batch',action='store_true',
                      help='use a single catalog, solve anchors serially and flush JSONL')
    cli.add_argument('--start',type=int,default=0,help='first batch case inclusive')
    cli.add_argument('--stop',type=int,help='first batch case excluded')
    cli.add_argument('--seconds',type=float,default=0.65,help='per-case solver wall seconds')
    cli.add_argument('--output',type=Path,required=True)
    args=cli.parse_args()
    if not 0<args.seconds<=(3.0 if args.batch else 1.2):
        cli.error('use a positive allowance at most 3.0s per batch case, 1.2s otherwise')
    if not args.batch and (args.start or args.stop is not None):
        cli.error('--start/--stop are only for --batch')
    cap=180 if args.batch else 2
    resource.setrlimit(resource.RLIMIT_CPU,(cap,cap))
    time0=process_time()
    folder=Path(__file__).resolve().parent/'evidence'
    p=parse_statement((folder/'9348-statement.txt').read_text())
    assert len(p.rows)==p.cols==21 and p.limit==14
    actions=json.loads((folder/'9341-hyperoval-generators.json').read_text())
    action=pull_action(p,actions)
    types,cells=geometry(p,action)
    A,census=anchors(p,action,types)
    data=dict(unit='L-meta-9348',action=action[0],budget='5 moving pairs + 4 fixed rectangles',
              high_anchor_orbits=A,full_nonfixed_maximal_orbit_score_histogram=census,
              catalog_cpu=round(process_time()-time0,6),lean_verified=False)
    if args.batch:
        stop=len(A) if args.stop is None else args.stop
        if not 0<=args.start<stop<=len(A):
            cli.error('batch range must be nonempty and contained in the anchor catalog')
        counts=Counter()
        completed=0
        with args.output.open('x',buffering=1) as out:
            def emit(row):
                line=json.dumps(row,separators=(',',':'))
                print(line,file=out,flush=True)
                # The public-run log contains the whole witness without requiring
                # a paid artifact and can reproduce exactly the output JSONL.
                print(line,flush=True)
            emit(dict(data,record='catalog',start=args.start,stop=stop,seconds=args.seconds))
            for index in range(args.start,stop):
                score,box,sz=A[index]
                before=process_time()
                res=exact(p,action,types,cells,box,score,args.seconds)
                counts[res['status']]+=1
                completed+=1
                emit(dict(res,record='case',case=index,anchor=box,orbit_size=sz,score=score,
                          cpu_seconds=round(process_time()-before,6)))
                if res['status']=='SAT':
                    break
            emit(dict(record='summary',start=args.start,stop=stop,completed=completed,
                      statuses=counts,whole_subclass_excluded=counts['SCOPED_UNSAT']==len(A),
                      cpu_seconds=round(process_time()-time0,6)))
        return
    if args.case is not None:
        if not 0<=args.case<len(A):
            cli.error('out-of-range anchor case')
        score,box,sz=A[args.case]
        data['case']=args.case
        data['test']=exact(p,action,types,cells,box,score,args.seconds)
    data['cpu_seconds']=round(process_time()-time0,6)
    with args.output.open('x') as out:
        json.dump(data,out,indent=2)
        out.write('\n')
    print(dict(anchor_orbits=len(A),anchor_scores=dict(Counter(x[0] for x in A)),
               cpu=data['cpu_seconds'],test=data.get('test',{}).get('status')))


if __name__=='__main__':
    main()
