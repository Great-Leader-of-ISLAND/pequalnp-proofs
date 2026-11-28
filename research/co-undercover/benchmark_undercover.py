"""Run a pinned external BMF solver and independently recover rectangle covers."""

import argparse
import csv
from dataclasses import replace
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

from rectangle import Problem, cover_failure, mask_of, parse_statement
from rectangle_exchange import replay


def read_binary(path):
    with path.open() as source:
        raw=list(csv.reader(source))
    if any(bit.strip() not in ('0','1','0.0','1.0') for row in raw for bit in row):
        raise ValueError('factor contains a nonbinary entry')
    return [[int(float(bit)) for bit in row] for row in raw]


def benchmark(binary, problem, slots, method, seconds):
    flags={'fast':[],'OptiBlock':['--OptiBlock'],'optimal':['--optimal']}[method]
    with TemporaryDirectory(prefix='co-undercover-') as directory:
        work=Path(directory)
        with (work/'matrix.csv').open('w') as target:
            stream=csv.writer(target,lineterminator='\n')
            for row in problem.rows:
                stream.writerow(int(not row >> i & 1) for i in range(problem.cols))
        start=monotonic()
        try:
            step=subprocess.run([str(binary),'-k',str(slots),'--seed','29','-v','0',*flags,
                                 'fromFile','-o','factors','matrix.csv'],cwd=work,text=True,
                                capture_output=True,timeout=seconds)
        except subprocess.TimeoutExpired:
            return dict(status='TIMEOUT',elapsed=round(monotonic()-start,4))
        elapsed=round(monotonic()-start,4)
        if step.returncode:
            return dict(status='PROCESS_ERROR',code=step.returncode,elapsed=elapsed,
                        diagnostic=(step.stderr or step.stdout)[-500:])
        left,right=[read_binary(work/f'factors.{which}.csv') for which in ('A','B')]
    if len(left)!=len(problem.rows) or any(len(row)!=slots for row in left) or len(right)!=slots or any(len(row)!=problem.cols for row in right):
        raise ValueError('external factor shape differs from the requested rectangle budget')
    candidates=[(mask_of(i for i,row in enumerate(left) if row[k]),mask_of(j for j,b in enumerate(right[k]) if b))
                for k in range(slots)]
    candidates=list(dict.fromkeys((a,b) for a,b in candidates if a and b))
    missing=replay(problem,candidates)
    if not missing and cover_failure(replace(problem,limit=slots),candidates):
        raise ValueError('external full cover failed the shared verifier')
    count=len(problem.rows)*problem.cols-sum(bin(row).count('1') for row in problem.rows)
    return dict(status='PARTIAL' if missing else 'WITNESS',actual_boxes=len(candidates),elapsed=elapsed,
                covered=count-len(missing),required=count,rectangles=candidates)


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('binary',type=Path)
    cli.add_argument('affine',type=Path)
    cli.add_argument('projective',type=Path)
    args=cli.parse_args()
    binary=args.binary.resolve()
    affine,projective=[parse_statement(path.read_text()) for path in (args.affine,args.projective)]
    control=benchmark(binary,Problem((0,0),2,1,''),1,'fast',4)
    if control['status']!='WITNESS' or control['covered']!=4:
        raise ValueError(f'external solver failed the factor orientation control: {control}')
    print('BMF_RESULT',json.dumps({'case':'control',**control},separators=(',',':')),flush=True)
    for case,problem,slots,method,seconds in (
        ('10025-fast15',affine,15,'fast',8),('10025-fast16',affine,16,'fast',8),
        ('10025-OptiBlock16',affine,16,'OptiBlock',24),('9348-OptiBlock14',projective,14,'OptiBlock',18),
    ):
        result=benchmark(binary,problem,slots,method,seconds)
        print('BMF_RESULT',json.dumps({'case':case,'slots':slots,'method':method,'lean_verified':False,**result},
                                      separators=(',',':')),flush=True)
        if result['status']=='WITNESS' and slots==problem.limit:
            break


if __name__=='__main__':
    main()
