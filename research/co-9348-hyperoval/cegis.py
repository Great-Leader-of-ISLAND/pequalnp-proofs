"""Incrementally require uncovered cells in the direct rectangle encoding."""

from threading import Timer
from time import monotonic

from pysat.solvers import Glucose4

import direct
from rectangle import cover_failure, members


def solve(problem, seconds, *, batch=24, seed=()):
    started = monotonic()
    if seconds <= 0 or batch <= 0:
        raise ValueError('seconds and batch must be positive')
    full = (1 << problem.cols) - 1
    targets = [(i, j) for i, row in enumerate(problem.rows) for j in members(full ^ row)]
    clauses, decoder = direct.encode(problem.rows, problem.cols, problem.limit, initial_cells=[])
    start_clauses = len(clauses)
    count = len(targets)
    best_missing = count
    iterations = 0

    def finish(status, boxes=None):
        return dict(method='direct_cegis', status=status, iterations=iterations, required_cells=len(decoder.active_cells),
                    goal_cells=count, best_missing=best_missing, starting_clauses=start_clauses,
                    clauses=len(clauses), variables=decoder.cnf.size, elapsed_seconds=round(monotonic()-started, 5),
                    lean_verified=False, rectangles=boxes)

    with Glucose4(bootstrap_with=clauses) as solver:
        if seed:
            solver.set_phases(decoder.hints_for(seed))
        timer = Timer(seconds, solver.interrupt)
        timer.start()
        try:
            while monotonic() - started < seconds:
                status = solver.solve_limited(expect_interrupt=True)
                if status is None:
                    return finish('TIMEOUT')
                if not status:
                    return finish('CNF_UNSAT')
                iterations += 1
                boxes = decoder.partial(solver.get_model())
                covered = [0] * len(problem.rows)
                for left, right in boxes:
                    for i in members(left):
                        if right & problem.rows[i]:
                            raise AssertionError('partial model touches a forbidden cell')
                        covered[i] |= right
                missing = [(i, j) for i, row in enumerate(problem.rows) for j in members(full & ~(row | covered[i]))]
                best_missing = min(best_missing, len(missing))
                if not missing:
                    error = cover_failure(problem, boxes)
                    if error:
                        raise AssertionError(error)
                    return finish('SAT_MODEL_CHECKED', boxes)
                # Sample throughout the case rather than completing the first row alone.
                step = max(1, len(missing) // batch)
                new_cells = missing[::step][:batch]
                if any(pair in decoder.active_cells for pair in new_cells):
                    raise AssertionError('SAT model violates a previously asserted cell')
                for clause in decoder.add_cells(new_cells):
                    solver.add_clause(clause)
        finally:
            timer.cancel()
            timer.join()
    return finish('TIMEOUT')
