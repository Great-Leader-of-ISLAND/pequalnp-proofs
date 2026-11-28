"""Certified automorphism checks and finite rectangle orbits for positive search."""

from dataclasses import dataclass
from itertools import permutations
from time import monotonic

from rectangle import mask_of, members


def permute(mask, permutation):
    return mask_of(permutation[i] for i in members(mask))


@dataclass(frozen=True)
class Action:
    row: tuple
    col: tuple
    dual: bool = False

    def check(self, rows, cols):
        if sorted(self.row) != list(range(len(rows))) or sorted(self.col) != list(range(cols)):
            raise ValueError('row and column maps must be permutations')
        if self.dual:
            if len(rows) != cols or any((rows[i] >> j & 1) != (rows[self.row[j]] >> self.col[i] & 1)
                                        for i in range(len(rows)) for j in range(cols)):
                raise ValueError('the duality does not preserve the supplied matrix')
        elif any(permute(mask, self.col) != rows[self.row[i]] for i, mask in enumerate(rows)):
            raise ValueError('permutations do not preserve the supplied matrix')

    def on_box(self, box):
        a, b = reversed(box) if self.dual else box
        return permute(a, self.row), permute(b, self.col)

    def on_cell(self, i, j):
        return (self.row[j], self.col[i]) if self.dual else (self.row[i], self.col[j])


def cyclic_translation(rows, cols, step):
    if not rows or not cols:
        raise ValueError('cyclic action requires nonempty axes')
    action = Action(tuple((i + step) % len(rows) for i in range(len(rows))),
                    tuple((j + step) % cols for j in range(cols)))
    action.check(rows, cols)
    return action


def induced_columns(rows, cols, row_permutation):
    """Extend an independently proposed row automorphism when columns are distinct."""
    column_masks = [mask_of(i for i, mask in enumerate(rows) if mask >> j & 1)
                    for j in range(cols)]
    indices = {mask: i for i, mask in enumerate(column_masks)}
    if len(indices) != cols:
        raise ValueError('column masks are not distinct')
    try:
        perm = tuple(indices[permute(v, row_permutation)] for v in column_masks)
    except KeyError:
        raise ValueError('row permutation does not induce a column permutation') from None
    action = Action(tuple(row_permutation), perm)
    action.check(rows, cols)
    return action


def affine_translations(rows, cols):
    """Recover two order-q translations for a small labeled affine incidence table."""
    q = next((n for n in range(2, 8) if len(rows) == n * n and cols == n * (n + 1)), None)
    if q is None:
        raise ValueError('expected a small square affine plane incidence matrix')
    columns = [mask_of(i for i, row in enumerate(rows) if row >> j & 1) for j in range(cols)]
    classes = sorted({tuple(k for k, other in enumerate(columns) if k == j or not (col & other))
                      for j, col in enumerate(columns)})
    if len(classes) != q + 1 or any(len(group) != q for group in classes):
        raise ValueError('could not recover parallel classes')
    groups = classes[:2]
    points = []
    for row in rows:
        labels = [[a for a, col in enumerate(group) if row >> col & 1] for group in groups]
        if any(len(label) != 1 for label in labels):
            raise ValueError('parallel classes do not partition the rows')
        points.append(tuple(label[0] for label in labels))
    positions = {pair: i for i, pair in enumerate(points)}
    if len(positions) != len(rows):
        raise ValueError('grid coordinates do not identify distinct points')
    actions = []
    for axis in range(2):
        for order in permutations(range(1, q)):
            cycle = (0, *order)
            successor = dict(zip(cycle, (*order, 0)))
            move = tuple(positions[(successor[x], y) if axis == 0 else (x, successor[y])]
                         for x, y in points)
            try:
                chosen = induced_columns(rows, cols, move)
            except ValueError:
                continue
            actions.append(chosen)
            break
        else:
            raise ValueError('the complete matrix did not have a translation on either axis')
    return actions


def orbit(action, box):
    cycle = [box]
    step = action.on_box(box)
    while step != box:
        cycle.append(step)
        step = action.on_box(step)
    return tuple(sorted(cycle))


def cell_orbits(rows, cols, action):
    """Label each permitted cell by its orbit under a verified action."""
    action.check(rows, cols)
    full = (1 << cols) - 1
    cell_class = {}
    count = 0
    for i, forbidden in enumerate(rows):
        for j in members(full ^ forbidden):
            if (i, j) in cell_class:
                continue
            cell_class[i, j] = count
            r, c = action.on_cell(i, j)
            while (r, c) != (i, j):
                cell_class[r, c] = count
                r, c = action.on_cell(r, c)
            count += 1
    return (1 << count) - 1, cell_class


def quotient(rows, cols, action, rectangles):
    """Return quotient cell coverage -> explicit orbit, choosing the lowest cost.

    A choice of quotient boxes represents their full orbit union. This is a
    restriction on admissible covers, so a failure is only a symmetric search result.
    """
    target, cell_class = cell_orbits(rows, cols, action)

    seen = set()
    options = {}
    for box in rectangles:
        if not 0 < box[0] < (1 << len(rows)) or not 0 < box[1] < (1 << cols):
            raise ValueError('proposed rectangle is empty or outside the matrix')
        if box in seen:
            continue
        choices = orbit(action, box)
        seen.update(choices)
        try:
            cover = mask_of(cell_class[i, j] for i in members(box[0]) for j in members(box[1]))
        except KeyError:
            raise ValueError('proposed rectangle is out of bounds or contains a forbidden cell') from None
        if cover and (cover not in options or len(choices) < len(options[cover])):
            options[cover] = choices
    return target, options


def choose_cover(target, options, limit, seconds):
    """Cover quotient cells using explicit orbits within a rectangle budget."""
    deadline = monotonic() + seconds
    count_bits = getattr(int, 'bit_count', lambda n: bin(n).count('1'))
    covering = {cell: [] for cell in members(target)}
    footprints = [cover for cover, boxes in options.items() if len(boxes) <= limit]
    if not target:
        return 'ORBIT_WITNESS', [], 1
    if not footprints:
        return 'ORBIT_CANDIDATES_EXHAUSTED', None, 1
    minimum_cost = min(len(options[cover]) for cover in footprints)
    index = dict.fromkeys(covering, 0)
    price = [0] * (limit + 1)
    for i, cover in enumerate(footprints):
        bit = 1 << i
        price[len(options[cover])] |= bit
        for cell in members(cover):
            covering[cell].append(cover)
            index[cell] |= bit
    for budget in range(1, len(price)):
        price[budget] |= price[budget-1]
    failed = {}
    visited = 0

    def search(missing, budget):
        nonlocal visited
        if monotonic() >= deadline:
            raise TimeoutError
        visited += 1
        if not missing:
            return []
        if budget < minimum_cost or budget <= failed.get(missing, 0):
            return None
        if budget < 2 * minimum_cost:
            eligible = price[budget]
            for cell in members(missing):
                eligible &= index[cell]
                if not eligible:
                    break
            if eligible:
                return [footprints[(eligible & -eligible).bit_length()-1]]
            failed[missing] = budget
            return None
        pivot = min(members(missing), key=lambda cell: len(covering[cell]))
        choices = [cover for cover in covering[pivot] if len(options[cover]) <= budget]
        # Try the high-coverage orbits first without pruning any feasible choice.
        choices.sort(key=lambda cover: -count_bits(cover & missing) / len(options[cover]))
        for cover in choices:
            rest = search(missing & ~cover, budget - len(options[cover]))
            if rest is not None:
                return [cover, *rest]
        failed[missing] = budget
        return None

    try:
        covering_orbits = search(target, limit)
    except TimeoutError:
        return 'TIMEOUT', None, visited
    if covering_orbits is None:
        return 'ORBIT_CANDIDATES_EXHAUSTED', None, visited
    boxes = [box for cover in covering_orbits for box in options[cover]]
    return 'ORBIT_WITNESS', boxes, visited
