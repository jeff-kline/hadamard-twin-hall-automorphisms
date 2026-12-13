"""Uniqueness of the small inputs in Section 2.4 of the paper.

Run with Python 3.9+ and pynauty 2.8.8.1:

    python3 code/verify-small-inputs.py

For m = 5, 9, 13 it enumerates the symmetric matrices, and for m = 7, 11 the
skew-symmetric matrices, with zero diagonal, entries +-1 off the diagonal, zero
row sums and M M^T = mI - J. These are the conference graphs and the doubly
regular tournaments of order m. Row 0 is fixed by relabelling. The search
fills one row at a time, imposing the row sum and the inner product -1 with
every earlier row, and reports the number of isomorphism classes, found with
nauty canonical forms. In every case there is exactly one class, the Paley
graph or tournament.
"""
from itertools import combinations

import pynauty as pn


def canonical(M, symmetric):
    m = len(M)
    adj = {i: [j for j in range(m) if M[i][j] == 1] for i in range(m)}
    return pn.certificate(pn.Graph(m, directed=not symmetric, adjacency_dict=adj))


def enumerate_factors(m, symmetric):
    sgn = 1 if symmetric else -1
    M = [[0] * m for _ in range(m)]
    half = (m - 1) // 2
    for j in range(1, m):
        M[0][j] = 1 if j <= half else -1
        M[j][0] = sgn * M[0][j]
    found = {}
    count = 0

    def fill(i):
        nonlocal count
        if i == m:
            count += 1
            found.setdefault(canonical(M, symmetric), [row[:] for row in M])
            return
        fixed = sum(M[i][j] for j in range(i))
        free = list(range(i + 1, m))
        plus = (len(free) - fixed) // 2 if (len(free) - fixed) % 2 == 0 else -1
        if plus < 0 or plus > len(free):
            return
        for pos in combinations(free, plus):
            chosen = set(pos)
            for j in free:
                M[i][j] = 1 if j in chosen else -1
            if all(sum(a * b for a, b in zip(M[i], M[k])) == -1 for k in range(i)):
                for j in free:
                    M[j][i] = sgn * M[i][j]
                fill(i + 1)
        for j in free:
            M[i][j] = 0
            M[j][i] = 0

    fill(1)
    return count, found


def paley(m):
    squares = {x * x % m for x in range(1, m)}
    return [[0 if i == j else (1 if (i - j) % m in squares else -1) for j in range(m)]
            for i in range(m)]


def main():
    for m, symmetric in ((5, True), (7, False), (9, True), (11, False), (13, True)):
        count, found = enumerate_factors(m, symmetric)
        kind = "conference graphs" if symmetric else "doubly regular tournaments"
        line = f"m={m} {kind}: {count} matrices with row 0 fixed, {len(found)} class"
        if m != 9:
            assert canonical(paley(m), symmetric) in found
            line += " (Paley)"
        assert len(found) == 1
        print(line)


if __name__ == "__main__":
    main()
