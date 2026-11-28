"""Bounded experiments. The output deliberately distinguishes SAT and Lean status."""

import argparse
from dataclasses import replace
import hashlib
import json
from pathlib import Path
import time

import cegis
import coloring
import direct
import orbits
from rectangle import cover_failure, emit_lean, maximal_rectangles, parse_reference, parse_statement
from sat_backend import audit_clauses, solve
import setcover


def read_reference(path, number):
    statement, boxes = parse_reference(path.read_text(), number)
    return parse_statement(statement), boxes


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('method', choices=['setcover', 'guided', 'coloring', 'direct', 'cegis', 'orbit', 'emit'])
    cli.add_argument('input', type=Path, help='an exact statement text or a public .lean reference')
    cli.add_argument('--reference', type=int, help='the theorem number when the input is a public .lean file')
    cli.add_argument('--number', help='target theorem number for emit')
    cli.add_argument('--seconds', type=float, default=3)
    cli.add_argument('--witness', type=Path, help='JSON file with integer mask pairs, or a result record')
    cli.add_argument('--replay', action='store_true', help='test the published positive witness when supported')
    cli.add_argument('--warm-start', action='store_true', help='use seed phases for direct and CEGIS search')
    cli.add_argument('--step', type=int, default=1, help='simultaneous cyclic row/column shift for orbit')
    cli.add_argument('--affine-axis', type=int, choices=(0, 1), help='use a checked affine grid translation for orbit')
    cli.add_argument('--max-concepts', type=int, default=15000)
    cli.add_argument('--output', type=Path)
    args = cli.parse_args()
    if args.seconds <= 0:
        cli.error('--seconds must be positive')

    if args.reference:
        problem, seed = read_reference(args.input, args.reference)
    else:
        problem, seed = parse_statement(args.input.read_text().strip()), None
    if args.witness:
        seed = json.loads(args.witness.read_text())
        if isinstance(seed, dict):
            seed = seed['rectangles']
    if args.warm_start and (args.method not in ('direct', 'cegis') or not seed or
                            cover_failure(replace(problem, limit=len(seed)), seed)):
        cli.error('warm start requires direct or CEGIS and a valid reference or witness')
    if args.method == 'emit':
        if seed is None or args.number is None or args.output is None:
            cli.error('emit requires a reference or a witness, --number and --output')
        lean = emit_lean(problem, args.number, seed)
        with args.output.open('x') as handle:
            handle.write(lean)
        print(json.dumps(dict(status='LEAN_GENERATED_UNCHECKED', bytes=len(lean.encode()),
                              sha256=hashlib.sha256(lean.encode()).hexdigest())))
        return

    if args.method == 'orbit':
        if args.affine_axis is None:
            action = orbits.cyclic_translation(problem.rows, problem.cols, args.step)
        else:
            action = orbits.affine_translations(problem.rows, problem.cols)[args.affine_axis]
        start = time.monotonic()
        try:
            candidates = maximal_rectangles(problem.rows, problem.cols, max_concepts=args.max_concepts)
        except OverflowError as exc:
            print(json.dumps(dict(status='ENCODING_BUDGET', detail=str(exc))))
            return
        target, options = orbits.quotient(problem.rows, problem.cols, action, candidates)
        status, boxes, nodes = orbits.choose_cover(target, options, problem.limit, args.seconds)
        result = dict(status=status, maximal_rectangles=len(candidates), quotient_boxes=len(options),
                      quotient_cells=bin(target).count('1'), visited=nodes, elapsed_seconds=round(time.monotonic()-start, 5),
                      lean_verified=False)
        if boxes is not None:
            failure = cover_failure(problem, boxes)
            if failure:
                raise ValueError(failure)
            result['rectangles'] = boxes
        if args.output:
            with args.output.open('x') as handle:
                json.dump(result, handle, indent=2)
                handle.write('\n')
        print(json.dumps({key: value for key, value in result.items() if key != 'rectangles'}))
        return

    if args.method == 'cegis':
        result = cegis.solve(problem, args.seconds, seed=seed if args.warm_start else ())
        result['warm_start'] = args.warm_start
        result['statement_sha256'] = hashlib.sha256(problem.statement.encode()).hexdigest()
        if args.output:
            with args.output.open('x') as handle:
                json.dump(result, handle, indent=2)
                handle.write('\n')
        print(json.dumps({key: value for key, value in result.items() if key != 'rectangles'}))
        return

    start = time.monotonic()
    method = {'setcover': setcover, 'coloring': coloring, 'direct': direct}.get(args.method)
    if args.method == 'guided' and (not seed or cover_failure(replace(problem, limit=len(seed)), seed)):
        cli.error('guided requires a valid initial cover in --witness, or a public reference')
    try:
        if args.method == 'guided':
            clauses, decode = setcover.guided(problem.rows, problem.cols, problem.limit, seed)
        else:
            if args.method == 'setcover':
                clauses, decode = method.encode(problem.rows, problem.cols, problem.limit,
                                                 max_concepts=args.max_concepts)
            else:
                clauses, decode = method.encode(problem.rows, problem.cols, problem.limit)
    except OverflowError as exc:
        data = dict(method=args.method, status='ENCODING_BUDGET', detail=str(exc),
                    encode_seconds=round(time.monotonic() - start, 5), lean_verified=False)
        if args.output:
            with args.output.open('x') as handle:
                json.dump(data, handle, indent=2)
                handle.write('\n')
        print(json.dumps(data))
        return
    encode_seconds = time.monotonic() - start
    start = time.monotonic()
    if args.replay:
        if seed is None or cover_failure(problem, seed):
            cli.error('--replay requires a valid witness of the input statement')
        if hasattr(decode, 'model_for'):
            model = decode.model_for(seed)
            status = True
        elif hasattr(decode, 'selectors_for'):
            status, model = solve(clauses, args.seconds, decode.selectors_for(seed))
        else:
            cli.error('this encoder does not expose a witness-to-model transform')
    else:
        status, model = solve(clauses, args.seconds,
                              phases=decode.hints_for(seed) if args.warm_start else ())
    solve_seconds = time.monotonic() - start
    negative = 'RESTRICTED_CNF_UNSAT' if args.method == 'guided' else 'CNF_UNSAT'
    evidence = dict(method=args.method, status={True: 'SAT_MODEL_CHECKED', False: negative, None: 'TIMEOUT'}[status],
                    replay=args.replay, warm_start=args.warm_start,
                    variables=max((abs(lit) for clause in clauses for lit in clause), default=0),
                    clauses=len(clauses), rectangles_enumerated=getattr(decode, 'rectangle_count', None),
                    encode_seconds=round(encode_seconds, 5), solve_seconds=round(solve_seconds, 5),
                    statement_sha256=hashlib.sha256(problem.statement.encode()).hexdigest(), lean_verified=False)
    if status:
        audit_clauses(clauses, model)
        boxes = decode(model)
        error = cover_failure(problem, boxes)
        if error:
            raise ValueError(error)
        evidence['rectangles'] = boxes
    data = json.dumps(evidence, indent=2) + '\n'
    if args.output:
        with args.output.open('x') as handle:
            handle.write(data)
    print(json.dumps({key: value for key, value in evidence.items() if key != 'rectangles'}))


if __name__ == '__main__':
    main()
