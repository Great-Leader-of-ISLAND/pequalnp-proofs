"""Standard-library only. Run the six remaining elliptic norm phases, serially."""
import argparse
from dataclasses import replace
import json
from pathlib import Path
import resource
import subprocess
from time import monotonic

from rectangle import mask_of,members,parse_statement,cover_failure


PHASES=('0001','0011','0110','0111','0121','1111')
PTS=tuple((x,y) for x in range(5) for y in range(5))


def read_geometry():
    folder=Path(__file__).resolve().parent/'evidence'
    p=parse_statement((folder/'10025-statement.txt').read_text())
    assert len(p.rows)==25 and p.cols==30 and p.limit==15
    labels=json.loads((folder/'affine-isomorphism.json').read_text())['canonical_cell_to_public_row']
    assert sorted(labels)==list(range(25))
    shapes=[mask_of(i for i,(x,y) in enumerate(PTS)
                    if (x if j==5 else (y-j*x)%5)==b) for j in range(6) for b in range(5)]
    cols={mask_of(i for i,row in enumerate(p.rows) if row>>j&1):j for j in range(30)}
    rename=lambda a,perm: mask_of(perm[i] for i in members(a))
    pub=[cols[rename(line,labels)] for line in shapes]
    assert sorted(pub)==list(range(30))
    T=[5*((-y)%5)+(x-y)%5 for x,y in PTS]
    H=[shapes.index(rename(line,T)) for line in shapes]
    assert all(T[T[T[i]]]==i for i in range(25)) and all(H[H[H[j]]]==j for j in range(30))
    canonical=[mask_of(j for j,c in enumerate(pub) if p.rows[labels[i]]>>c&1) for i in range(25)]
    return p,labels,pub,T,H,' '.join(map(str,canonical))


def apply_cpu_cap():
    resource.setrlimit(resource.RLIMIT_CPU,(12,12))


def run_one(binary,phase,geometry):
    p,labels,cols,T,H,stdin=geometry
    try:
        r=subprocess.run([str(binary),phase,'4','10.6'],input=stdin,text=True,capture_output=True,
                         timeout=14,preexec_fn=apply_cpu_cap)
    except subprocess.TimeoutExpired:
        return dict(phase=phase,status='WALL_TIMEOUT')
    if r.returncode<0:
        return dict(phase=phase,status='SIGNAL',signal=-r.returncode)
    if r.returncode:
        raise RuntimeError(f'case {phase} failed with code {r.returncode}: {r.stderr[-500:]}')
    data=json.loads(r.stdout)
    data.update(phase=phase,official_budget=15,intermediate_budget=16,
                status='SCOPED_UNSAT' if data['exhausted'] else 'TIMEOUT',lean_verified=False)
    seeds=data.pop('canonical_seeds',None)
    if seeds is not None:
        boxes=[]
        rename=lambda a,perm: mask_of(perm[i] for i in members(a))
        for k,(a,b) in enumerate(seeds):
            for _ in range(3 if k<4 else 1):
                boxes.append((rename(a,labels),rename(b,cols)))
                a,b=rename(a,T),rename(b,H)
        boxes=list(dict.fromkeys(boxes))
        fail=cover_failure(replace(p,limit=16),boxes)
        if fail:
            raise ValueError(fail)
        if len(boxes)<=15 and cover_failure(p,boxes):
            raise ValueError('strict public replay failed')
        data.update(status='PUBLIC_15_WITNESS' if len(boxes)<=15 else 'INTERMEDIATE_16_WITNESS',
                    verified_public_cells=750,public_rectangles=boxes)
    return data


def main():
    q=argparse.ArgumentParser(description=__doc__)
    q.add_argument('--binary',type=Path,required=True)
    q.add_argument('--output-directory',type=Path,required=True)
    args=q.parse_args();binary=args.binary.resolve()
    geometry=read_geometry()
    args.output_directory.mkdir(parents=True,exist_ok=True)
    statuses={};start=monotonic()
    for phase in PHASES:
        out=args.output_directory/('norm-'+phase+'.json')
        if out.exists():
            # Old evidence must be explicitly preserved; choose a fresh output
            # directory or resume just the uncompleted cases.
            data=json.loads(out.read_text())
            if data['phase']!=phase or 'status' not in data:raise ValueError('invalid checkpoint')
        else:
            if monotonic()-start>81:break
            data=run_one(binary,phase,geometry)
            with out.open('x') as f:
                json.dump(data,f,separators=(',',':'));f.write('\n')
        statuses[phase]=data['status']
        log={k:data[k] for k in ('phase','status','cpu_seconds','projected_pairs','physical_joins',
                                 'verified_public_cells','public_rectangles') if k in data}
        print(json.dumps(log,separators=(',',':')),flush=True)
        if data['status']=='PUBLIC_15_WITNESS':break
    print(json.dumps(dict(statuses=statuses,elapsed=round(monotonic()-start,3)),separators=(',',':')),flush=True)


if __name__=='__main__':
    main()
