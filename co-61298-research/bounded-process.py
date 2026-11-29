#!/usr/bin/env python3
"""Run a research subprocess with an independent wall clock and a bounded log."""

import argparse
import json
import math
import os
from pathlib import Path
import resource
import subprocess
import sys
import time


def limit(kind, requested):
    _, hard = resource.getrlimit(kind)
    ceiling = requested if hard == resource.RLIM_INFINITY else min(requested, hard)
    resource.setrlimit(kind, (ceiling, ceiling))


def run(args):
    def limits():
        limit(resource.RLIMIT_CPU, math.ceil(args.seconds + args.grace) + 1)
        limit(resource.RLIMIT_FSIZE, args.log_kib * 1024)
        if args.memory_mib is not None:
            limit(resource.RLIMIT_AS, args.memory_mib * 1024 * 1024)

    def signal_owned(child, signaller):
        if child.poll() is not None:
            return
        try:
            if os.getpgid(child.pid) != child.pid:
                raise RuntimeError(f'process identity changed for watchdog child {child.pid}')
        except ProcessLookupError:
            return
        signaller()

    started = time.monotonic()
    timed_out = False
    with args.log.open('wb') as log:
        child = subprocess.Popen(args.command, stdin=subprocess.DEVNULL, stdout=log,
                                 stderr=subprocess.STDOUT, start_new_session=True,
                                 preexec_fn=limits)
        print(json.dumps({'event': 'started', 'pid': child.pid, 'deadline_seconds': args.seconds,
                          'log': str(args.log)}), flush=True)
        try:
            child.wait(timeout=args.seconds)
        except subprocess.TimeoutExpired:
            timed_out = True
            signal_owned(child, child.terminate)
            try:
                child.wait(timeout=args.grace)
            except subprocess.TimeoutExpired:
                signal_owned(child, child.kill)
                child.wait()

    print(json.dumps({'event': 'timeout' if timed_out else 'finished', 'pid': child.pid,
                      'exit_status': child.returncode,
                      'elapsed_seconds': round(time.monotonic() - started, 3)}), flush=True)
    if timed_out:
        return 124
    return child.returncode if child.returncode >= 0 else 128 - child.returncode


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--seconds', type=float, required=True)
    parser.add_argument('--grace', type=float, default=2)
    parser.add_argument('--memory-mib', type=int)
    parser.add_argument('--log-kib', type=int, default=64)
    parser.add_argument('--log', type=Path, required=True)
    parser.add_argument('command', nargs=argparse.REMAINDER)
    args = parser.parse_args()
    if args.command and args.command[0] == '--':
        args.command = args.command[1:]
    if not args.command or not (args.seconds > 0 and args.grace > 0 and args.log_kib > 0):
        parser.error('a command and positive time and log limits are required')
    if args.memory_mib is not None and (args.memory_mib <= 0 or not sys.platform.startswith('linux')):
        parser.error('an address-space limit requires Linux and a positive size')
    raise SystemExit(run(args))
