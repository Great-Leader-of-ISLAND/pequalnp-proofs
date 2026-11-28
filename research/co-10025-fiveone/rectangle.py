"""Zero-rectangle instances, independent witness verification, and Lean rendering."""

from dataclasses import dataclass
import re


@dataclass(frozen=True)
class Problem:
    rows: tuple
    cols: int
    limit: int
    statement: str


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def mask_of(items):
    mask = 0
    for item in items:
        mask |= 1 << item
    return mask


_header = re.compile(
    r'∃\s+L\s*:\s*List\s*\(Finset\s*\(Fin\s+(\d+)\)\s*×\s*'
    r'Finset\s*\(Fin\s+(\d+)\)\),\s*L\.length\s*≤\s*(\d+)\s*∧'
)
_rows = re.compile(r'\(\s*\[([0-9,\s]+)\]\s*:\s*List\s+ℕ\s*\)')


def parse_statement(statement):
    """Accept the published positive form. Preserve the full supplied proposition."""
    match = _header.match(statement)
    if not match:
        raise ValueError('unsupported rectangle statement header')
    height, width, limit = map(int, match.groups())
    arrays = [tuple(int(value) for value in row.split(',')) for row in _rows.findall(statement)]
    if len(arrays) != 2 or arrays[0] != arrays[1]:
        raise ValueError('expected the same explicit matrix twice')
    compact = re.sub(r'\s+', '', _rows.sub('M', statement[match.end():]))
    cell = '(M.getDi.val0).testBitj.val'
    tail = (f'(∀r∈L,∀i∈r.1,∀j∈r.2,{cell}=false)'
            f'∧∀(i:Fin{height})(j:Fin{width}),{cell}=false→∃r∈L,i∈r.1∧j∈r.2')
    if compact != tail:
        raise ValueError('unsupported rectangle statement body')
    rows = arrays[0]
    if not height or not width or len(rows) != height or max(rows) >= 1 << width:
        raise ValueError('matrix dimensions do not match the row masks')
    return Problem(rows, width, limit, statement)


def parse_reference(source, number):
    """Read the two public witness formats used for calibration."""
    theorem = re.search(rf'^theorem PEqualNP\.Outside\.L_meta_{number} : (.*?) := by',
                        source, re.MULTILINE | re.DOTALL)
    if not theorem:
        raise ValueError('exact theorem not found')
    section = source[:theorem.start()]
    sets = re.search(r'def cover [^\n]+ := \[(.*?)\]\s*\n', section, re.DOTALL)
    if sets:
        pairs = re.findall(r'\(\{([0-9, ]+)\},\s*\{([0-9, ]+)\}\)', sets[1])
        boxes = [(mask_of(map(int, left.split(','))), mask_of(map(int, right.split(','))))
                 for left, right in pairs]
    else:
        masks = re.search(r'def (?:boxes|masks) [^\n]+ :=\s*\[(.*?)\]', section, re.DOTALL)
        if not masks:
            raise ValueError('explicit witness not found')
        boxes = [(int(left), int(right)) for left, right in re.findall(r'\((\d+),\s*(\d+)\)', masks[1])]
    if not boxes:
        raise ValueError('no rectangles extracted')
    return theorem[1], boxes


def cover_failure(problem, boxes):
    """Return the first failing mathematical check, or None for a complete witness."""
    if len(boxes) > problem.limit:
        return f'{len(boxes)} rectangles exceed the limit {problem.limit}'
    covered = [0] * len(problem.rows)
    for index, (left, right) in enumerate(boxes):
        if not 0 < left < 1 << len(problem.rows) or not 0 < right < 1 << problem.cols:
            return f'rectangle {index} is empty or out of range'
        for i in members(left):
            forbidden = problem.rows[i] & right
            if forbidden:
                return f'rectangle {index} contains forbidden cell ({i}, {next(members(forbidden))})'
            covered[i] |= right
    full = (1 << problem.cols) - 1
    for i, (forbidden, hit) in enumerate(zip(problem.rows, covered)):
        missing = full & ~(forbidden | hit)
        if missing:
            return f'uncovered zero ({i}, {next(members(missing))})'
    return None


def maximal_rectangles(rows, cols, *, max_concepts=50000):
    """Enumerate intersections of row zero sets, then close each on the rows."""
    full = (1 << cols) - 1
    allowed = tuple(full ^ mask for mask in rows)
    intersections = {full}
    for row in allowed:
        # Intersections from earlier prefixes remain attainable in the full matrix.
        for narrower in {wide & row for wide in intersections}:
            if narrower:
                intersections.add(narrower)
                if len(intersections) > max_concepts:
                    raise OverflowError(f'intersection budget of {max_concepts} exhausted')
    result = []
    for right in sorted(intersections):
        left = mask_of(i for i, available in enumerate(allowed) if right & available == right)
        if left:
            result.append((left, right))
    return result


def emit_lean(problem, number, boxes):
    """Construct a one-file candidate. Call the official checker independently."""
    if not re.fullmatch(r'[1-9][0-9]*', number) or parse_statement(problem.statement) != problem:
        raise ValueError('mismatched official metadata')
    failure = cover_failure(problem, boxes)
    if failure:
        raise ValueError(failure)

    def finset(mask):
        return '{' + ', '.join(map(str, members(mask))) + '}'

    literal = ',\n  '.join(f'({finset(left)}, {finset(right)})' for left, right in boxes)
    matrix = ', '.join(map(str, problem.rows))
    height, width = len(problem.rows), problem.cols
    namespace = f'PEqualNP.Outside.L_meta_{number}'
    return f'''import PEqualNP.Defs

-- Finite witness verification follows L_meta_10027 and DPS0340's L_meta_9351.
namespace {namespace}

def cover : List (Finset (Fin {height}) × Finset (Fin {width})) := [
  {literal}]

end {namespace}

set_option maxHeartbeats 8000000 in
theorem {namespace} : {problem.statement} := by
  let L := {namespace}.cover
  let M : List ℕ := [{matrix}]
  have sound : ∀ k : Fin L.length, ∀ (i : Fin {height}) (j : Fin {width}),
      i ∈ (L.get k).1 → j ∈ (L.get k).2 →
      (M.getD i.val 0).testBit j.val = false := by decide +kernel
  have hits : ∀ (i : Fin {height}) (j : Fin {width}),
      (M.getD i.val 0).testBit j.val = false →
      ∃ k : Fin L.length, i ∈ (L.get k).1 ∧ j ∈ (L.get k).2 := by decide +kernel
  refine ⟨L, by decide, ?_, ?_⟩
  · intro r hr i hi j hj
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hr
    exact sound k i j hi hj
  · intro i j h
    obtain ⟨k, hi, hj⟩ := hits i j h
    exact ⟨L.get k, List.get_mem L k, hi, hj⟩
'''
