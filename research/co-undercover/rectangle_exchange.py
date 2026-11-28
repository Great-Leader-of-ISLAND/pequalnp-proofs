"""Run one bounded native rectangle-exchange experiment and replay its output."""

import argparse
from dataclasses import replace
import json
from pathlib import Path
import subprocess

from rectangle import cover_failure, members, parse_statement


def replay(problem, boxes):
    covered = [0] * len(problem.rows)
    for row_mask, col_mask in boxes:
        if not 0 < row_mask < 1 << len(problem.rows) or not 0 < col_mask < 1 << problem.cols:
            raise ValueError('rectangle is empty or exceeds the matrix dimensions')
        for r in members(row_mask):
            if problem.rows[r] & col_mask:
                raise ValueError(f'rectangle hits a forbidden cell in row {r}')
            covered[r] |= col_mask
    full = (1 << problem.cols) - 1
    return [(r,c) for r, seen in enumerate(covered) for c in members(full & ~(seen | problem.rows[r]))]


def experiment(problem, source, binary, pool, slots, seconds, rng, breakout):
    seed = list(map(tuple, source))
    replay(problem, seed)
    if len(seed) < slots:
        raise ValueError('seed must supply at least as many rectangles as the target')
    while len(seed) > slots:
        seed = min((seed[:i] + seed[i+1:] for i in range(len(seed))), key=lambda boxes: len(replay(problem, boxes)))
    initial = len(replay(problem, seed))
    stream = [f'{len(problem.rows)} {problem.cols} {slots}', ' '.join(map(str, problem.rows))]
    stream.extend(f'{a} {b}' for a,b in seed)
    command = [str(binary.resolve()), str(seconds), str(rng), str(pool.resolve())]
    if breakout:
        command.append('breakout')
    run = subprocess.run(command, input='\n'.join(stream)+'\n', text=True, capture_output=True,
                         check=True, timeout=seconds+5)
    data = json.loads(run.stdout)
    boxes = data['rectangles']
    missing = replay(problem, boxes)
    if len(boxes) != slots or len(missing) != data['missing'] or initial != data['initial_missing']:
        raise ValueError('native score disagrees with independent replay')
    if not missing and cover_failure(replace(problem, limit=slots), boxes):
        raise ValueError('complete cover did not pass the shared verifier')
    required = sum(problem.cols - len(list(members(row))) for row in problem.rows)
    data.update(status='PARTIAL' if missing else 'WITNESS', covered=required-len(missing),
                required=required, uncovered=missing, rng=rng, lean_verified=False)
    return data


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('statement', type=Path)
    cli.add_argument('seed', type=Path)
    cli.add_argument('binary', type=Path)
    cli.add_argument('pool', type=Path)
    cli.add_argument('output', type=Path)
    cli.add_argument('--slots', type=int)
    cli.add_argument('--seconds', type=float, default=1.5)
    cli.add_argument('--rng', type=int, default=1002515)
    cli.add_argument('--breakout', action='store_true')
    args = cli.parse_args()
    problem = parse_statement(args.statement.read_text())
    slots = problem.limit if args.slots is None else args.slots
    if min(slots, args.seconds, args.rng) <= 0:
        cli.error('positive bound, time, and seed required')
    source = json.loads(args.seed.read_text())['rectangles']
    result = experiment(problem, source, args.binary, args.pool, slots, args.seconds, args.rng, args.breakout)
    with args.output.open('x') as output:
        json.dump(result, output, indent=2)
        output.write('\n')
    print({key: value for key,value in result.items() if key != 'rectangles'})


if __name__ == '__main__':
    main()
