"""Run one finite set of 26-gate two-clause searches."""

from factor_or import search


CASES = (
    ('a', 5, 7, 8),
    ('b', 5, 7, 8),
    ('first', 6, 7, 8),
    ('a', 6, 7, 8),
    ('b', 6, 7, 8),
    ('raw', 4, 7, 10),
    ('raw', 5, 7, 20),
    ('raw', 6, 7, 20),
    ('raw', 7, 7, 15),
)


if __name__ == '__main__':
    for basis, terms, max_size, seconds in CASES:
        budget = (27 if basis == 'raw' else 21) - 2 * terms
        if search(budget, False, seconds, terms, basis, max_size):
            break
