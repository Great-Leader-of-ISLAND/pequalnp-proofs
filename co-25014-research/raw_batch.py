"""Run independent, resource-capped raw-cell searches."""

import json
from pathlib import Path
import subprocess
import sys


CASES = ((5, 8, 32), (6, 7, 27), (7, 6, 25), (4, 8, 22))


if __name__ == '__main__':
    for terms, radius, seconds in CASES:
        log = Path(f'terms-{terms}.log')
        status = subprocess.run([
            sys.executable, 'bounded-process.py', '--seconds', str(seconds),
            '--grace', '1', '--memory-mib', '1024', '--log', str(log), '--',
            sys.executable, '-u', 'factor_or.py', '--basis', 'raw', '--cover-terms', str(terms),
            '--budget', str(27 - 2 * terms), '--max-factor-size', str(radius),
            '--seconds', str(seconds - 2),
        ], check=False).returncode
        print(json.dumps({'terms': terms, 'exit_status': status}), flush=True)
        lines = log.read_text(errors='replace').splitlines()
        for line in lines:
            print(line, flush=True)
        if any(line.startswith('{"gates":') for line in lines):
            break
