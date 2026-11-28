"""Serial free-fork recipe. Total host + reaped-child CPU budget is 75 seconds."""
import argparse
from dataclasses import replace
import json
from math import floor
from pathlib import Path
import resource
import subprocess
from time import monotonic,process_time

from rectangle import cover_failure,mask_of,members
from run_10025_norm_six import read_geometry


def consumed():
    s=resource.getrusage(resource.RUSAGE_CHILDREN)
    return process_time()+s.ru_utime+s.ru_stime


def capped(args,seconds,wall,stdin='',cwd=None):
    def limit():
        resource.setrlimit(resource.RLIMIT_CPU,(seconds,seconds))
    return subprocess.run(args,cwd=cwd,text=True,input=stdin,capture_output=True,
                          preexec_fn=limit,timeout=wall)


def main():
    q=argparse.ArgumentParser(description=__doc__)
    q.add_argument('--out',type=Path,required=True)
    args=q.parse_args()
    output=args.out.resolve()
    output.mkdir(exist_ok=False,parents=True)
    start=consumed();wall_start=monotonic()
    wd=Path(__file__).resolve().parent
    geometry=read_geometry()
    p,labels,cols,T,H,stdin=geometry
    binary=output/'fiveone'
    compile=capped(['c++','-std=c++17','-O3','-mpopcnt','affine_10025_elliptic_fiveone.cpp',
                    '-o',str(binary)],12,18,cwd=wd)
    if compile.returncode:
        raise RuntimeError(compile.stderr[-1400:])
    toy=capped([str(binary),'--join-control'],2,3,stdin)
    if toy.returncode or json.loads(toy.stdout)!=dict(synthetic_projected_positive=True,
                                                       synthetic_projected_negative=True):
        raise RuntimeError('paired synthetic controls failed')
    print(toy.stdout.strip(),flush=True)
    solved=set()
    runs=[]
    witness=None
    def evaluate(first,stop,attempt):
        nonlocal witness
        # Leave 1.5 CPU seconds for process accounting, result checking and output.
        cap=min(6,floor(75-(consumed()-start)-1.5))
        if cap<2 or monotonic()-wall_start>87:return False
        budget=cap-.8
        cmd=[str(binary),str(first),str(stop),'4',str(budget)]
        rec=dict(first=first,stop=stop,cap=cap,attempt=attempt)
        try:
            proc=capped(cmd,cap,min(9,cap+2),stdin)
        except subprocess.TimeoutExpired:
            rec['status']='WALL_TIMEOUT';proc=None
        if proc is not None:
            if proc.returncode<0:
                rec.update(status='SIGNAL',signal=-proc.returncode)
            elif proc.returncode:
                raise RuntimeError(f'head range {first}..{stop} code {proc.returncode}, {proc.stderr[-500:]}')
            else:
                data=json.loads(proc.stdout)
                assert data['heads']==59 and (data['start'],data['stop'])==(first,stop)
                n=data['completed'];assert 0<=n<=stop-first
                assert [r['head'] for r in data['results']]==list(range(first,first+len(data['results'])))
                solved.update(range(first,first+n))
                rec.update(status='RANGE_EXCLUDED' if n==stop-first else 'TIMEOUT',completed=n,
                           solver_cpu=data['cpu_seconds'],results=data['results'])
                if 'canonical_seeds' in data:
                    boxes=[]
                    for k,(a,b) in enumerate(data['canonical_seeds']):
                        for _ in range(3 if k<4 else 1):
                            boxes.append((mask_of(labels[i] for i in members(a)),
                                          mask_of(cols[j] for j in members(b))))
                            a=mask_of(T[i] for i in members(a));b=mask_of(H[j] for j in members(b))
                    boxes=list(dict.fromkeys(boxes))
                    if cover_failure(replace(p,limit=16),boxes):raise ValueError('16-box public replay failed')
                    if len(boxes)<=15 and cover_failure(p,boxes):raise ValueError('15-box public replay failed')
                    witness=boxes;rec.update(status='PUBLIC_15_WITNESS' if len(boxes)<=15
                                                   else 'INTERMEDIATE_16_WITNESS',
                                              public_rectangles=boxes,verified_public_cells=750)
        name=f'heads-{first:02d}-{stop:02d}-{attempt}.json'
        with (output/name).open('x') as f: json.dump(rec,f,separators=(',',':'));f.write('\n')
        runs.append(name)
        print(json.dumps({k:v for k,v in rec.items() if k!='results'},separators=(',',':')),flush=True)
        return True
    # Five heads per initial chunk. Retry genuinely unresolved spans once if
    # budget remains, without ever using a timeout as evidence of exclusion.
    for first in range(1,59,5):
        if witness or not evaluate(first,min(first+5,59),1):break
    for h in sorted(set(range(1,59))-solved):
        if witness or not evaluate(h,h+1,2):break
    summary=dict(start=1,stop=59,head0='previously excluded',checked=sorted(solved),
                 remaining=sorted(set(range(1,59))-solved),all_59_excluded=(len(solved)==58),
                 runs=runs,cpu_seconds=round(consumed()-start,3),wall_seconds=round(monotonic()-wall_start,3))
    with (output/'summary.json').open('x') as fp:json.dump(summary,fp,separators=(',',':'));fp.write('\n')
    print(json.dumps({k:v for k,v in summary.items() if k not in ('runs','checked')},separators=(',',':')),flush=True)


if __name__=='__main__':
    main()
