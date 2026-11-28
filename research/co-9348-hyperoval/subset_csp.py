"""Exact hitting-set search with per-vertex counts and allowed local choices."""

from time import monotonic


_count = getattr(int, 'bit_count', lambda n: bin(n).count('1'))


class IndexedPatterns:
    """Index which domain values contain each allowed rectangle."""

    def __init__(self, patterns, eligible):
        self.options = tuple(patterns)
        self.membership = frozenset(self.options)
        self.full = (1 << len(self.options)) - 1
        size = (len(self.options)+7)//8
        support = {}
        bits = eligible
        while bits:
            bit = bits & -bits
            bits ^= bit
            support[bit] = bytearray(size)
        for i,pattern in enumerate(self.options):
            bits = pattern
            while bits:
                bit = bits & -bits
                bits ^= bit
                support[bit][i//8] |= 1 << (i%8)
        self.support = tuple((bit,int.from_bytes(values,'little')) for bit,values in support.items())

    def __contains__(self, pattern):
        return pattern in self.membership

    def __len__(self):
        return len(self.options)

    def restrict(self, present, off):
        surviving = self.full
        for bit,domain in self.support:
            if bit & present:
                surviving &= domain
            elif bit & off:
                surviving &= ~domain
        common = union = 0
        if surviving:
            for bit,domain in self.support:
                if surviving & domain:
                    union |= bit
                    if not surviving & ~domain:
                        common |= bit
        return surviving,common,union

    def selected(self, surviving):
        while surviving:
            bit = surviving & -surviving
            surviving ^= bit
            yield self.options[bit.bit_length()-1]


def search(cells, degrees, pool, limit, seconds):
    """Find a subset of a bitmask pool, returning None on timeout or impossibility."""
    deadline = monotonic() + seconds
    nodes = 0

    def recurse(on, off):
        nonlocal nodes
        nodes += 1
        if monotonic() >= deadline:
            raise TimeoutError
        while True:
            before = on, off
            have = _count(on)
            if have > limit or _count(pool & ~off) < limit or on & off:
                return None
            if have == limit:
                off |= pool & ~on
            local_branch = None
            for eligible, target, patterns in degrees:
                present = eligible & on
                available = eligible & ~off
                used = _count(present)
                remaining = _count(available)
                if used > target or remaining < target or present & off:
                    return None
                if used == target:
                    if patterns is not None and present not in patterns:
                        return None
                    off |= eligible & ~present
                    continue
                if remaining == target:
                    if patterns is not None and available not in patterns:
                        return None
                    on |= available
                    continue
                if patterns is None:
                    continue
                if isinstance(patterns, IndexedPatterns):
                    surviving, common, union = patterns.restrict(present, off)
                    size = _count(surviving)
                    if not size:
                        return None
                    on |= common
                    off |= eligible & ~union
                    if local_branch is None or size < len(local_branch[1]):
                        local_branch = eligible, list(patterns.selected(surviving))
                    continue
                allowed = []
                common = available
                union = 0
                for pattern in patterns:
                    if not (pattern & off or present & ~pattern):
                        allowed.append(pattern)
                        common &= pattern
                        union |= pattern
                if not allowed:
                    return None
                on |= common
                off |= eligible & ~union
                if local_branch is None or len(allowed) < len(local_branch[1]):
                    local_branch = eligible, allowed
            if on & off:
                return None
            cell_branch = 0
            cell_size = limit + 1
            for candidates in cells:
                if candidates & on:
                    continue
                options = candidates & ~off
                if not options:
                    return None
                size = _count(options)
                if size == 1:
                    on |= options
                if size < cell_size:
                    cell_branch = options
                    cell_size = size
            if (on, off) == before:
                break
        if _count(on) == limit:
            return on
        if local_branch and len(local_branch[1]) <= cell_size:
            eligible, allowed = local_branch
            for pattern in allowed:
                result = recurse(on | pattern, off | (eligible & ~pattern))
                if result is not None:
                    return result
            return None
        if cell_branch:
            while cell_branch:
                candidate = cell_branch & -cell_branch
                cell_branch ^= candidate
                result = recurse(on | candidate, off)
                if result is not None:
                    return result
                off |= candidate
            return None
        candidate = pool & ~(on | off)
        candidate &= -candidate
        result = recurse(on | candidate, off)
        return result if result is not None else recurse(on, off | candidate)

    try:
        result = recurse(0, 0)
        return ('EXACT_SUBSET_UNSAT' if result is None else 'SAT_MODEL', result, nodes)
    except TimeoutError:
        return 'TIMEOUT', None, nodes
