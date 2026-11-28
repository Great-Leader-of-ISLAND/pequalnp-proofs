"""Group necessary mixed-cover degrees under a maximal rectangle's stabilizer."""

import argparse
import json
from pathlib import Path

from orbits import Action, permute
from pg4_degrees import mixed_patterns
from pg4_mixed_search import degree_context, rectangle_orbits
from rectangle import maximal_rectangles, parse_statement


def compose(left, right):
    return tuple(left[i] for i in right)


def inverse(permutation):
    result = [0] * len(permutation)
    for i, target in enumerate(permutation):
        result[target] = i
    return tuple(result)


def stabilizer(root, generators):
    """Schreier generators for the setwise point stabilizer."""
    identity = tuple(range(len(generators[0])))
    transport = {root: identity}
    queue = [root]
    for point_set in queue:
        for generator in generators:
            target = permute(point_set, generator)
            if target not in transport:
                transport[target] = compose(generator, transport[point_set])
                queue.append(target)

    reverse = {key: inverse(path) for key, path in transport.items()}
    subgroup = {identity}
    chosen = []
    for point_set, path in transport.items():
        for generator in generators:
            target = permute(point_set, generator)
            step = compose(reverse[target], compose(generator, path))
            if step in subgroup:
                continue
            if permute(root, step) != root:
                raise ValueError('Schreier generator does not preserve the rectangle')
            chosen.append(step)
            closure = list(subgroup)
            for current in closure:
                for move in chosen:
                    candidate = compose(move, current)
                    if candidate not in subgroup:
                        closure.append(candidate)
                        subgroup.add(candidate)
    return chosen, len(subgroup), len(transport)


def group_patterns(patterns, generators):
    pending = dict(patterns)
    result = []
    while pending:
        degree = min(pending)
        opposite = pending.pop(degree)
        queue = [degree]
        for current in queue:
            for apply in generators:
                target = tuple(current[i] for i in apply)
                if target in pending:
                    pending.pop(target)
                    queue.append(target)
        result.append(dict(rows=degree, cols=opposite, population=len(queue)))
    return result


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('statement', type=Path)
    cli.add_argument('generators', type=Path)
    cli.add_argument('output', type=Path)
    cli.add_argument('--case', type=int, action='append')
    args = cli.parse_args()
    problem = parse_statement(args.statement.read_text())
    data = json.loads(args.generators.read_text())['generators']
    actions = [Action(tuple(g['rows']), tuple(g['cols'])) for g in data]
    count = getattr(int, 'bit_count', lambda n: bin(n).count('1'))
    boxes = maximal_rectangles(problem.rows, problem.cols, max_concepts=30000)
    hypers = [box for box in boxes if count(box[0]) == count(box[1]) == 6]
    ordinary = set(boxes) - set(hypers)
    lookup = degree_context(problem, hypers)
    result = []
    for case, (fixed, orbit_size) in enumerate(rectangle_orbits(problem, ordinary, actions), 1):
        if args.case and case not in args.case:
            continue
        local = tuple(tuple(lookup(side, vertex, fixed)[1] for vertex in range(21)) for side in range(2))
        patterns = list(mixed_patterns(problem.rows, fixed, local))
        generators, subgroup_size, point_orbit_size = stabilizer(fixed[0], [a.row for a in actions])
        if orbit_size != point_orbit_size:
            raise ValueError('the rectangle is not determined by its point set')
        orbits = group_patterns(patterns, generators)
        if any(subgroup_size % entry['population'] for entry in orbits):
            raise ValueError('a degree orbit size does not divide the group order')
        summary = dict(case=case, fixed=fixed, rectangle_shape=list(map(count, fixed)),
                       group_size=subgroup_size*point_orbit_size, stabilizer_size=subgroup_size,
                       degree_patterns=len(patterns), degree_orbits=len(orbits))
        print(summary, flush=True)
        result.append(dict(**summary, orbits=orbits))
    with args.output.open('x') as handle:
        json.dump(result, handle, separators=(',', ':'))
        handle.write('\n')


if __name__ == '__main__':
    main()
