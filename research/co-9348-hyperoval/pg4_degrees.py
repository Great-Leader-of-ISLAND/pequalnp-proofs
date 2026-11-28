"""Necessary multiplicity patterns for covers using thirteen hyperovals."""

from collections import Counter
from functools import lru_cache
from rectangle import mask_of, members

_count = getattr(int, 'bit_count', lambda x: bin(x).count('1'))


def line_vectors(columns, size, parity):
    """Solve the incidence equations Aᵀx=parity over F₂."""
    rhs = (1 << size) if parity else 0
    equations = [col | rhs for col in columns]
    pivots = []
    for column in range(size):
        pivot = next((i for i in range(len(pivots), len(equations)) if equations[i] >> column & 1), None)
        if pivot is None:
            continue
        current = len(pivots)
        equations[current], equations[pivot] = equations[pivot], equations[current]
        for i in range(len(equations)):
            if i != current and equations[i] >> column & 1:
                equations[i] ^= equations[current]
        pivots.append(column)
    if 1 << size in equations[len(pivots):]:
        return
    free = [i for i in range(size) if i not in pivots]
    for assignment in range(1 << len(free)):
        bits = (1 << size) | mask_of(free[i] for i in members(assignment))
        for i, pivot in enumerate(pivots):
            if _count(equations[i] & bits) % 2:
                bits |= 1 << pivot
        yield bits ^ (1 << size)


def patterns(rows, parity=None):
    if len(rows) != 21 or any(_count(row) != 5 for row in rows):
        raise ValueError('expected the incidence matrix of PG(2,4)')
    columns = [mask_of(i for i, row in enumerate(rows) if row >> j & 1) for j in range(21)]
    incidence = [tuple(members(row)) for row in rows]

    def extend(positions, cap, need, twice, start=0):
        if not need:
            yield twice
            return
        for j in range(start, len(positions)-need+1):
            p = positions[j]
            lines = incidence[p]
            if min(cap[line] for line in lines) == 0:
                continue
            for line in lines:
                cap[line] -= 1
            yield from extend(positions, cap, need-1, twice | (1 << p), j+1)
            for line in lines:
                cap[line] += 1

    for once in line_vectors(columns, 21, 1):
        count = _count(once)
        if parity is not None:
            parity[count] += 1
        remaining = (15-count)//2
        if remaining < 0 or 2*remaining+count != 15:
            continue
        cap = [(5-_count(col & once))//2 for col in columns]
        for twice in extend([i for i in range(21) if not once>>i&1], cap, remaining, 0):
            yield once, twice


def excesses(rows, once, twice):
    columns = [mask_of(i for i, row in enumerate(rows) if row >> j & 1) for j in range(21)]
    row_excess = [(once >> i & 1) + 2*(twice >> i & 1) for i in range(21)]
    col_excess = [(5-_count(col & once)-2*_count(col & twice))//2 for col in columns]
    assert sum(col_excess) == 15 and all(0 <= e <= 2 for e in col_excess)
    assert all(sum(col_excess[j] for j in members(row))+2*row_excess[i] == 5
               for i, row in enumerate(rows))
    return row_excess, col_excess


def mixed_lower_degrees(fixed):
    """Minimum H-degree per point or line with one fixed ordinary rectangle."""
    return tuple(tuple((21 - (_count(fixed[1-side]) if fixed[side] >> i & 1 else 0)) // 6
                       for i in range(21)) for side in (0, 1))


def mixed_patterns(rows, fixed, lower=None):
    """Enumerate necessary H-degree vectors for twelve H and a fixed rectangle."""
    yield from constrained_degrees(rows, lower if lower is not None else mixed_lower_degrees(fixed), 12)


@lru_cache(maxsize=2)
def parity_context(rows):
    incidence = tuple(tuple(members(row)) for row in rows)
    columns = tuple(mask_of(i for i, row in enumerate(rows) if row >> j & 1) for j in range(21))
    return incidence, columns, tuple(line_vectors(columns, 21, 0))


def constrained_degrees(rows, minimum, hyperoval_count, *, parity_supports=None):
    """Solve the necessary degree equations with prescribed local lower bounds."""
    incidence, columns, parity_vectors = parity_context(tuple(rows))
    lower_rows, lower_cols = minimum
    initial = mask_of(i for i, lower in enumerate(lower_rows) if lower % 2)
    slack = 6 * hyperoval_count - sum(lower_rows)
    raw_caps = tuple(2 * (hyperoval_count - degree) - sum(lower_rows[i] for i in members(col))
                     for degree, col in zip(lower_cols, columns))
    upper = tuple(hyperoval_count - (sum(lower_cols[j] for j in line) + 1) // 2 for line in incidence)
    if slack < 0 or min(raw_caps) < 0 or any(lo > hi for lo, hi in zip(lower_rows, upper)):
        return
    tight = mask_of(i for i, (lo, hi) in enumerate(zip(lower_rows, upper)) if lo == hi)

    def extend(degrees, cap, need, start=0):
        if not need:
            yield tuple(degrees), tuple(lower_cols[j] + cap[j] for j in range(21))
            return
        for i in range(start, 21):
            if degrees[i] + 2 > upper[i] or any(cap[j] == 0 for j in incidence[i]):
                continue
            degrees[i] += 2
            for j in incidence[i]:
                cap[j] -= 1
            yield from extend(degrees, cap, need - 1, i)
            degrees[i] -= 2
            for j in incidence[i]:
                cap[j] += 1

    for odd in parity_vectors if parity_supports is None else parity_supports:
        flip = initial ^ odd
        left = slack - _count(flip)
        if left < 0 or left % 2 or tight & flip:
            continue
        cap = [(raw - _count(col & flip)) // 2 for raw, col in zip(raw_caps, columns)]
        if min(cap) >= 0:
            degree = [lower + (flip >> i & 1) for i, lower in enumerate(lower_rows)]
            yield from extend(degree, cap, left // 2)


def analyze(rows):
    frequencies = Counter()
    parity = Counter()
    examples = {}
    for once, twice in patterns(rows, parity):
        count = _count(twice)
        frequencies[count] += 1
        examples[count] = (once, twice)
    examples = {count: excesses(rows, *masks) for count, masks in examples.items()}
    return dict(parity_masks=sorted(parity.items()), degree_five_patterns=sorted(frequencies.items()), examples=examples)


def degree_orbits(rows, generators):
    """Classify the necessary degree patterns under verified collineations."""
    from orbits import induced_columns

    for generator in generators:
        induced_columns(rows, 21, tuple(generator))
    maps = [[tuple(mask_of(generator[8*byte+i] for i in members(mask) if 8*byte+i < 21)
                   for mask in range(256)) for byte in range(3)] for generator in generators]

    def move(bits, mapping):
        m0, m1, m2 = mapping
        return m0[bits & 255] | m1[bits >> 8 & 255] | m2[bits >> 16]

    bounded_mask = (1 << 21) - 1
    pending = {once | twice << 21 for once, twice in patterns(rows)}
    output = []
    while pending:
        start = min(pending)
        pending.remove(start)
        queue = [start]
        for key in queue:
            a, b = key & bounded_mask, key >> 21
            for mapping in maps:
                moved = move(a, mapping) | move(b, mapping) << 21
                if moved in pending:
                    pending.remove(moved)
                    queue.append(moved)
        a, b = start & bounded_mask, start >> 21
        output.append(dict(once=a, twice=b, size=len(queue), degree_five=_count(b)))
    return output
