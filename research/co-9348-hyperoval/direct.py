"""Direct CNF for covering every zero of a Boolean matrix by at most k rectangles.

Bit j of rows[i] is one for a forbidden cell. Rectangle masks use the same
least-significant-bit convention on both axes. encode returns DIMACS clauses
and a callable decoder. decode.model_for(rectangles) constructs a full signed
DIMACS assignment from a cover, including all auxiliary variables.

Every nonempty rectangle can grow to a maximal rectangle: take all columns
compatible with its rows, then all rows compatible with those columns. The
second step preserves precisely the chosen columns. This also works on empty
padding rectangles. Thus both closure implications preserve existence.
"""

__all__ = ["encode"]


def _mask(value, width):
    if not isinstance(value, int) or value < 0 or value.bit_length() > width:
        raise ValueError(f"expected a nonnegative {width}-bit mask")
    return value


def _negative(literal):
    return not literal if isinstance(literal, bool) else -literal


class _Formula:
    def __init__(self):
        self.size = 0
        self.clauses = []

    def variable(self):
        self.size += 1
        return self.size

    def clause(self, *literals):
        if any(literal is True for literal in literals):
            return
        self.clauses.append([literal for literal in literals if literal is not False])


# Python 3.9 on the local Mac predates int.bit_count.
_count = getattr(int, "bit_count", lambda n: bin(n).count("1"))


def _anchors(rows, cols, cells, limit):
    """Select pairwise incompatible zeros by a greedy clique in the conflict graph."""
    row_cells = [0] * len(rows)
    col_cells = [0] * cols
    for k, (i, j) in enumerate(cells):
        row_cells[i] |= 1 << k
        col_cells[j] |= 1 << k

    # These unions are disjoint within each axis. If (i,j) and (a,b)
    # are chosen together, either forbidden cross cell certifies a conflict.
    bad_columns = [sum(group for j, group in enumerate(col_cells) if row >> j & 1)
                   for row in rows]
    bad_rows = [sum(group for group, row in zip(row_cells, rows) if row >> j & 1)
                for j in range(cols)]
    conflict = [bad_columns[i] | bad_rows[j] for i, j in cells]
    active = (1 << len(cells)) - 1
    anchors = []
    while active:
        remaining = active
        best_score = -1
        while remaining:
            bit = remaining & -remaining
            k = bit.bit_length() - 1
            score = _count(conflict[k] & active)
            if score > best_score:
                best = k
                best_score = score
            remaining ^= bit
        anchors.append(cells[best])
        if len(anchors) > limit:
            break
        active &= conflict[best]
    return anchors


class _Decoder:
    def __init__(self, rows, cols, limit):
        self.rows = rows
        self.cols = cols
        self.limit = limit
        self.all_cols = (1 << cols) - 1
        self.cnf = _Formula()
        self.anchors = []
        self.slots = []
        self.witness_vars = []
        self.prefix_vars = []
        self.active_cells = set()

    def _validate(self, rectangles):
        if len(rectangles) > self.limit:
            raise ValueError("too many rectangles")
        covered = [0] * len(self.rows)
        for row_mask, col_mask in rectangles:
            _mask(row_mask, len(self.rows))
            _mask(col_mask, self.cols)
            for i, forbidden in enumerate(self.rows):
                if row_mask >> i & 1:
                    if forbidden & col_mask:
                        raise ValueError(f"rectangle hits a forbidden cell in row {i}")
                    covered[i] |= col_mask
        for i, row in enumerate(self.rows):
            if covered[i] != self.all_cols ^ row:
                raise ValueError(f"uncovered cell in row {i}")

    def __call__(self, model):
        """Read signed DIMACS integers (a positive-variable set also suffices)."""
        rectangles = self.partial(model)
        self._validate(rectangles)
        return rectangles

    def partial(self, model):
        positive = {v for v in model if v > 0}

        def read(literals):
            return sum(1 << i for i, lit in enumerate(literals)
                       if lit is True or (lit is not False and lit in positive))

        rectangles = []
        for row_lits, col_lits in self.slots:
            rect = (read(row_lits), read(col_lits))
            if rect[0] and rect[1] and rect not in rectangles:
                rectangles.append(rect)
        return rectangles

    def add_cells(self, cells):
        """Add exact hit constraints for each selected zero cell."""
        start = len(self.cnf.clauses)
        for i, j in cells:
            if not 0 <= i < len(self.rows) or not 0 <= j < self.cols or self.rows[i] >> j & 1:
                raise ValueError('a coverage constraint must name a zero cell')
            if (i, j) in self.active_cells:
                continue
            self.active_cells.add((i, j))
            if any(r[i] is True and c[j] is True for r, c in self.slots):
                continue
            hits = []
            for t, (left, right) in enumerate(self.slots):
                r, c = left[i], right[j]
                if r is False or c is False:
                    continue
                if r is True or c is True:
                    hits.append(c if r is True else r)
                else:
                    w = self.cnf.variable()
                    self.cnf.clause(-w, r)
                    self.cnf.clause(-w, c)
                    self.witness_vars.append((w, t, i, j))
                    hits.append(w)
            self.cnf.clause(*hits)
        return self.cnf.clauses[start:]

    def require_box(self, box):
        """At least one slot is exactly the supplied maximal rectangle."""
        choices = []
        for axes in self.slots:
            required = [lit if bits >> j & 1 else _negative(lit)
                        for literals, bits in zip(axes, box) for j, lit in enumerate(literals)]
            if any(lit is False for lit in required):
                continue
            selector = self.cnf.variable()
            choices.append(selector)
            for lit in required:
                self.cnf.clause(-selector, lit)
        self.cnf.clause(*choices)

    def require_multiplicity(self, i, j, limit):
        """Require a specified zero cell in at least limit distinct slots."""
        from pysat.card import CardEnc, EncType

        hits = []
        for rows, cols in self.slots:
            x, y = rows[i], cols[j]
            if x is False or y is False:
                continue
            if x is True and y is True:
                limit -= 1
                continue
            selector = self.cnf.variable()
            self.cnf.clause(-selector, x)
            self.cnf.clause(-selector, y)
            hits.append(selector)
        if limit > len(hits):
            self.cnf.clause()
        elif limit > 0:
            formula = CardEnc.atleast(lits=hits, bound=limit, top_id=self.cnf.size,
                                      encoding=EncType.seqcounter)
            self.cnf.clauses.extend(formula.clauses)
            self.cnf.size = formula.nv

    def _close(self, row_mask):
        columns = self.all_cols
        for i, forbidden in enumerate(self.rows):
            if row_mask >> i & 1:
                columns &= ~forbidden
        rows = sum(1 << i for i, forbidden in enumerate(self.rows)
                   if (columns & forbidden) == 0)
        return rows, columns

    def hints_for(self, seed):
        """Project a valid old cover onto the slot variables as phase preferences."""
        pool = list(dict.fromkeys(self._close(left) for left, right in seed if left and right))
        chosen = []
        covered = [0] * len(self.rows)

        def keep(box):
            left, right = box
            chosen.append(box)
            for i in range(len(self.rows)):
                if left >> i & 1:
                    covered[i] |= right

        for i, j in self.anchors:
            match = next((box for box in pool if box[0] >> i & 1 and box[1] >> j & 1), None)
            if match is None:
                return []
            keep(match)
            pool.remove(match)

        tail = len(chosen)
        while pool and len(chosen) < len(self.slots):
            def gain(box):
                left, right = box
                return sum(bin(right & ~hit).count('1') for i, hit in enumerate(covered) if left >> i & 1)
            match = max(pool, key=gain)
            keep(match)
            pool.remove(match)
        chosen[tail:] = sorted(chosen[tail:], reverse=True)

        phase = []
        for (row_lits, col_lits), (left, right) in zip(self.slots, chosen):
            for literals, bits in ((row_lits, left), (col_lits, right)):
                phase.extend(v if bits >> i & 1 else -v for i, v in enumerate(literals)
                             if not isinstance(v, bool))
        return phase

    def model_for(self, rectangles):
        """Extend an independently valid positive witness to every CNF variable."""
        rectangles = list(rectangles)
        self._validate(rectangles)
        if not self.slots:
            return []
        pending = [self._close(r) for r, c in rectangles if r and c]
        slots = []
        for i, j in self.anchors:
            owner = next(k for k, (r, c) in enumerate(pending)
                         if (r >> i & 1) and (c >> j & 1))
            slots.append(pending.pop(owner))
        pending.extend([self._close(0)] * (len(self.slots) - len(slots) - len(pending)))
        slots.extend(sorted(pending, reverse=True))

        vals = [False] * (self.cnf.size + 1)
        for (row_lits, col_lits), (rows, cols) in zip(self.slots, slots):
            for lits, mask in ((row_lits, rows), (col_lits, cols)):
                for i, lit in enumerate(lits):
                    bit = bool(mask >> i & 1)
                    if isinstance(lit, bool):
                        if bit != lit:
                            raise ValueError("cover does not satisfy a fixed membership")
                    else:
                        vals[lit] = bit
        for var, t, i, j in self.witness_vars:
            r, c = slots[t]
            vals[var] = bool((r >> i & 1) and (c >> j & 1))
        for var, t, i in self.prefix_vars:
            vals[var] = (slots[t][0] >> i) == (slots[t + 1][0] >> i)
        return [v if vals[v] else -v for v in range(1, len(vals))]


def encode(rows, cols, limit, *, initial_cells=None):
    """Return (clauses, decode). An empty clause is an explicit contradiction."""
    if not isinstance(cols, int) or not isinstance(limit, int) or min(cols, limit) < 0:
        raise ValueError("cols and limit must be nonnegative integers")
    rows = tuple(_mask(row, cols) for row in rows)
    decoder = _Decoder(rows, cols, limit)
    cnf = decoder.cnf
    cells = [(i, j) for i, row in enumerate(rows) for j in range(cols) if not (row >> j & 1)]
    if not cells:
        return cnf.clauses, decoder
    anchors = _anchors(rows, cols, cells, limit)
    if len(anchors) > limit:
        cnf.clause()
        return cnf.clauses, decoder
    decoder.anchors = anchors
    for t in range(limit):
        a, b = anchors[t] if t < len(anchors) else (None, None)
        row_lits = []
        for i, row in enumerate(rows):
            if i == a or row == 0:
                row_lits.append(True)
            elif b is not None and (row >> b & 1):
                row_lits.append(False)
            else:
                row_lits.append(cnf.variable())
        col_lits = []
        for j in range(cols):
            if j == b or all(not (row >> j & 1) for row in rows):
                col_lits.append(True)
            elif a is not None and (rows[a] >> j & 1):
                col_lits.append(False)
            else:
                col_lits.append(cnf.variable())
        decoder.slots.append((row_lits, col_lits))

        for i, row in enumerate(rows):
            blocked = [j for j in range(cols) if row >> j & 1]
            for j in blocked:
                cnf.clause(_negative(row_lits[i]), _negative(col_lits[j]))
            cnf.clause(row_lits[i], *(col_lits[j] for j in blocked))
        for j, col in enumerate(col_lits):
            cnf.clause(col, *(row_lits[i] for i, row in enumerate(rows) if row >> j & 1))

    # Descending row-mask order of unanchored slots. Closed columns are unique
    # given their rows. prefix is forced while all higher bits agree.
    for t in range(len(anchors), limit - 1):
        left = decoder.slots[t][0]
        right = decoder.slots[t + 1][0]
        prefix = True
        for i in reversed(range(len(rows))):
            cnf.clause(_negative(prefix), left[i], _negative(right[i]))
            if i:
                following = cnf.variable()
                cnf.clause(_negative(prefix), left[i], following)
                cnf.clause(_negative(prefix), _negative(right[i]), following)
                decoder.prefix_vars.append((following, t, i))
                prefix = following
    decoder.add_cells(cells if initial_cells is None else initial_cells)
    return cnf.clauses, decoder
