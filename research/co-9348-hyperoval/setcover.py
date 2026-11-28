"""SAT set cover of the zero cells by maximal zero rectangles."""

from pysat.card import CardEnc, EncType

from rectangle import maximal_rectangles, members


def encode(rows, cols, limit, *, max_concepts=15000, max_links=1000000):
    if cols < 0 or limit < 0 or any(row < 0 or row.bit_length() > cols for row in rows):
        raise ValueError('invalid matrix or rectangle limit')
    boxes = maximal_rectangles(rows, cols, max_concepts=max_concepts)
    return _formula(rows, cols, limit, boxes, max_links)


def guided(rows, cols, limit, seed, *, max_links=1000000):
    """Search a proper subset of closed rectangles around a known cover."""
    return _formula(rows, cols, limit, neighborhood(rows, cols, seed), max_links)


def neighborhood(rows, cols, seed):
    """Include the seed closures and their one-row or one-column changes."""
    full = (1 << cols) - 1
    all_rows = (1 << len(rows)) - 1
    allowed = [full ^ row for row in rows]
    allowed_columns = [sum(1 << i for i, row in enumerate(allowed) if row >> j & 1)
                       for j in range(cols)]

    def intersection(mask, spaces, whole):
        for index in members(mask):
            whole &= spaces[index]
        return whole

    def from_rows(left):
        if left:
            right = intersection(left, allowed, full)
            if right:
                boxes.add((intersection(right, allowed_columns, all_rows), right))

    def from_cols(right):
        if right:
            left = intersection(right, allowed_columns, all_rows)
            if left:
                boxes.add((left, intersection(left, allowed, full)))

    boxes = set()
    for left, right in seed:
        from_rows(left)
        from_cols(right)
        for i in range(len(rows)):
            from_rows(left ^ (1 << i))
        for j in range(cols):
            from_cols(right ^ (1 << j))
    return sorted(boxes)


def _formula(rows, cols, limit, boxes, max_links):
    full = (1 << cols) - 1
    coverers = {(i, j): [] for i, row in enumerate(rows) for j in members(full ^ row)}
    links = 0
    for number, (left, right) in enumerate(boxes, 1):
        columns = tuple(members(right))
        for i in members(left):
            links += len(columns)
            if links > max_links:
                raise OverflowError(f'cell-to-rectangle link budget of {max_links} exhausted')
            for j in columns:
                coverers[i, j].append(number)
    clauses = list(coverers.values())
    selectors = list(range(1, len(boxes) + 1))
    if limit < len(selectors):
        if 2 * len(selectors) * limit > max_links:
            raise OverflowError('sequential cardinality encoding exceeds its clause budget')
        clauses.extend(CardEnc.atmost(lits=selectors, bound=limit, encoding=EncType.seqcounter).clauses)

    def decode(model):
        return [boxes[lit - 1] for lit in model if 1 <= lit <= len(boxes)]

    def selectors_for(witness):
        # Unique maximal extension of a supplied row mask.
        by_box = {box: i for i, box in enumerate(boxes, 1)}
        selected = set()
        for left, right in witness:
            columns = full
            for i in members(left):
                columns &= ~rows[i]
            if not left or not right or columns & right != right:
                raise ValueError('expected a nonempty legal rectangle')
            closure = sum(1 << i for i, row in enumerate(rows) if not (row & columns))
            selected.add(by_box[closure, columns])
        if len(selected) > limit:
            raise ValueError('seed exceeds the rectangle limit')
        return sorted(selected)

    decode.selectors_for = selectors_for
    decode.rectangle_count = len(boxes)
    return clauses, decode
