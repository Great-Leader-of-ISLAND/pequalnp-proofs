"""Cover the zeros of a Boolean matrix by at most k all-zero rectangles.

encode returns DIMACS clauses and a decoder taking an iterable of signed
DIMACS model literals. Row bit j is one for a forbidden cell in column j.
The returned rectangles are pairs of integer (row_mask, column_mask).
"""

_popcount = getattr(int, "bit_count", lambda n: bin(n).count("1"))


def _indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def _conflicts(rows, cols):
    cells = []
    row_cells = [0] * len(rows)
    col_cells = [0] * cols
    full = (1 << cols) - 1
    for i, row in enumerate(rows):
        for j in _indices(full ^ row):
            bit = 1 << len(cells)
            cells.append((i, j))
            row_cells[i] |= bit
            col_cells[j] |= bit

    # For cells (i,j) and (r,s), one of the two cross-corners must be
    # forbidden for an edge. The masks in each individual sum are disjoint.
    by_row = [sum(col_cells[j] for j in _indices(row)) for row in rows]
    by_col = [sum(row_cells[i] for i, row in enumerate(rows) if row >> j & 1)
              for j in range(cols)]
    return cells, [by_row[i] | by_col[j] for i, j in cells]


def _anchor(adj, limit):
    """Find a clique used only for valid color symmetry breaking."""
    degrees = [_popcount(v) for v in adj]
    starts = sorted(range(len(adj)), key=lambda v: (-degrees[v], v))[:6]
    best = []
    for start in starts:
        clique = [start]
        candidates = adj[start]
        while candidates and len(clique) <= limit:
            v = max(_indices(candidates), key=lambda w: (
                _popcount(adj[w] & candidates), degrees[w], -w))
            clique.append(v)
            candidates &= adj[v]
        if len(clique) > len(best):
            best = clique
        if len(best) > limit:
            break
    return best


def _order(adj, anchor):
    """A greedy DSATUR order. Its tentative colors impose no restrictions."""
    saturation = [0] * len(adj)
    remaining = (1 << len(adj)) - 1
    order = list(anchor)
    for color, v in enumerate(anchor):
        remaining &= ~(1 << v)
        for w in _indices(adj[v]):
            saturation[w] |= 1 << color
    degrees = [_popcount(neighbors) for neighbors in adj]
    while remaining:
        v = max(_indices(remaining), key=lambda w: (
            _popcount(saturation[w]), degrees[w], -w))
        order.append(v)
        remaining &= ~(1 << v)
        missing = saturation[v] + 1
        color_bit = missing & -missing
        for w in _indices(adj[v] & remaining):
            saturation[w] |= color_bit
    return order


def encode(rows, cols, limit, *, factor_conflicts=True, symmetry=True):
    """Construct a CNF and decode a satisfying model to a verified cover."""
    rows = tuple(rows)
    if cols < 0 or limit < 0 or any(r < 0 or r.bit_length() > cols for r in rows):
        raise ValueError("negative size or row mask outside the matrix")
    cells, adj = _conflicts(rows, cols)
    if not cells:
        return [], lambda model: []

    def impossible(model):
        raise ValueError("the bounds make this instance unsatisfiable")

    k = min(limit, len(cells))
    if not k:
        return [[]], impossible
    anchor = _anchor(adj, k)
    if len(anchor) > k:
        return [[]], impossible
    if not symmetry:
        anchor = []
    order = _order(adj, anchor) if symmetry else list(range(len(cells)))
    m = len(anchor)
    domains = [0] * len(cells)
    primary = [[k*v+c+1 for c in range(k)] for v in range(len(cells))]
    negated = [[-x for x in row] for row in primary]
    clauses = []
    seen = {}
    prefix_unions = []
    last_var = k * len(cells)
    for i, v in enumerate(order):
        if not symmetry:
            choices = (1 << k) - 1
        elif i < m:
            choices = 1 << i
        else:
            choices = (1 << min(k, i+1)) - 1
            for c, w in enumerate(anchor):
                if adj[v] >> w & 1:
                    choices &= ~(1 << c)
        domains[v] = choices
        clauses.append([primary[v][c] for c in _indices(choices)])
        if not symmetry:
            continue

        # Introduce the unanchored color names in first-use order. Record
        # earlier uses before adding any occurrences in the current vertex.
        for c in _indices(choices):
            if c > m:
                prev = seen.get(c-1)
                clause = [negated[v][c]]
                if prev is not None:
                    clause.append(prev)
                clauses.append(clause)
        for c in _indices(choices):
            if m <= c < k-1:
                x = primary[v][c]
                prev = seen.get(c)
                if prev is None:
                    seen[c] = x
                else:
                    last_var += 1
                    z = last_var
                    clauses.extend(([-prev, z], [-x, z], [prev, x, -z]))
                    prefix_unions.append((z, prev, x))
                    seen[c] = z

    projections = []
    if factor_conflicts:
        # A forbidden cross cell excludes the entire product of its row and column.
        # Factor those many pairwise conflicts through one activity bit per axis/color.
        row_activity = {}
        col_activity = {}
        for v, (i, j) in enumerate(cells):
            for c in _indices(domains[v]):
                if (i, c) not in row_activity:
                    last_var += 1
                    row_activity[i, c] = last_var
                if (j, c) not in col_activity:
                    last_var += 1
                    col_activity[j, c] = last_var
                source = primary[v][c]
                r, s = row_activity[i, c], col_activity[j, c]
                clauses.extend(([-source, r], [-source, s]))
                projections.append((source, r, s))
        for i, forbidden in enumerate(rows):
            for j in _indices(forbidden):
                for c in range(k):
                    r, s = row_activity.get((i, c)), col_activity.get((j, c))
                    if r is not None and s is not None:
                        clauses.append([-r, -s])
    else:
        for v, neighbors in enumerate(adj):
            for w in _indices(neighbors & ~((1 << (v+1))-1)):
                for c in _indices(domains[v] & domains[w]):
                    clauses.append([negated[v][c], negated[w][c]])

    def decode(model, preferred=None):
        positive = {lit for lit in model if lit > 0}
        used_rows = [0] * k
        used_cols = [0] * k
        for v, (i, j) in enumerate(cells):
            # Multiple true colors are harmless: all selected vertices of
            # any color already form an independent set in the conflict graph.
            c = preferred[v] if preferred is not None and primary[v][preferred[v]] in positive else None
            if c is None:
                c = next((c for c in _indices(domains[v]) if primary[v][c] in positive), None)
            if c is None:
                raise ValueError(f"model leaves zero cell {(i, j)} uncolored")
            used_rows[c] |= 1 << i
            used_cols[c] |= 1 << j
        rectangles = [(rr, cc) for rr, cc in zip(used_rows, used_cols) if rr]
        for rr, cc in rectangles:
            if any(rows[i] & cc for i in _indices(rr)):
                raise ValueError("decoded rectangle touches a forbidden cell")
        return rectangles

    def model_for(rectangles):
        rectangles = list(rectangles)
        if len(rectangles) > k:
            raise ValueError("cover exceeds the color budget")

        def choices(v):
            i, j = cells[v]
            return [r for r, (rr, cc) in enumerate(rectangles)
                    if rr >> i & 1 and cc >> j & 1]

        # The anchored vertices form a clique, hence their covering boxes are distinct.
        names = {}
        for c, v in enumerate(anchor):
            options = choices(v)
            if not options or options[0] in names:
                raise ValueError("cover does not give distinct boxes for the clique")
            names[options[0]] = c
        positive = set()
        for i, v in enumerate(order):
            options = choices(v)
            if not options:
                raise ValueError(f"cover misses {cells[v]}")
            box = options[0]
            c = i if i < m else names.setdefault(box, len(names))
            positive.add(primary[v][c])
        for vertex, left, right in prefix_unions:
            if left in positive or right in positive:
                positive.add(vertex)
        for source, row, column in projections:
            if source in positive:
                positive.update((row, column))
        return [lit if lit in positive else -lit for lit in range(1, last_var + 1)]

    decode.model_for = model_for
    decode.assignments = primary
    return clauses, decode
