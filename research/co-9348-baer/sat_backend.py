"""Small bounded PySAT interface shared by the project experiments."""

from threading import Timer

from pysat.solvers import Glucose4


def solve(clauses, seconds, assumptions=(), *, phases=(), solver_type=Glucose4):
    with solver_type(bootstrap_with=clauses) as solver:
        if phases:
            solver.set_phases(list(phases))
        return limited(solver, seconds, assumptions)


def limited(solver, seconds, assumptions=()):
    solver.clear_interrupt()
    timeout = Timer(seconds, solver.interrupt)
    timeout.start()
    try:
        status = solver.solve_limited(assumptions=list(assumptions), expect_interrupt=True)
        return status, solver.get_model() if status else None
    finally:
        timeout.cancel()
        timeout.join()


def audit_clauses(clauses, model):
    signed = set(model)
    if any(-value in signed for value in signed):
        raise ValueError('contradictory SAT model')
    if any(not any(lit in signed for lit in clause) for clause in clauses):
        raise ValueError('assigned literals do not satisfy the encoder')
