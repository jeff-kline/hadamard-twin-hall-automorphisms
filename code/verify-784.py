"""Count of twin Hadamard matrices of order 784 (Section 2.5 of the paper).

Run with Python 3.9+ and pynauty 2.8.8.1:

    python3 code/verify-784.py SR291467.g6 DRTOURN27.txt

The two inputs are Brendan McKay's catalogues of the strongly regular graphs
with parameters (29,14,6,7) and of the doubly regular tournaments on 27
vertices, downloaded from https://users.cecs.anu.edu.au/~bdm/data/ (files
sr291467.g6 and drtourn27.txt). They are not redistributed here; the script
checks their SHA-256 values. It verifies every input, finds the classes
closed under complementation or reversal, and evaluates the count of
Theorem 1, (41*722 + f)/2, where f counts pairs fixed by the involution.
"""
import hashlib
import sys
from itertools import combinations

import pynauty as pn

SHA = {
    "graphs": "ea303aa60f98f01e6cc619884cd7d5716bfc00c38b7feaee080c7ff312781625",
    "tournaments": "765f6b199ddeca4dc4d26d0169940cda02f23520b5c9b250ca0b40baa434c8de",
}


def require(ok, msg="failed check"):
    if not ok:
        raise ArithmeticError(msg)


def check_factor(M, symmetric):
    """Zero diagonal, signs off it, zero row sums, M M^T = mI - J."""
    m = len(M)
    for i in range(m):
        require(M[i][i] == 0 and sum(M[i]) == 0)
        for j in range(i):
            require(abs(M[i][j]) == 1)
            require(M[i][j] == (M[j][i] if symmetric else -M[j][i]))
            require(sum(a * b for a, b in zip(M[i], M[j])) == -1)


def graph6(line):
    data = [c - 63 for c in line.strip()]
    n = data[0]
    require(n == 29)
    bits = []
    for d in data[1:]:
        bits.extend((d >> k) & 1 for k in range(5, -1, -1))
    M = [[0] * n for _ in range(n)]
    pos = 0
    for j in range(1, n):
        for i in range(j):
            M[i][j] = M[j][i] = 1 if bits[pos] else -1
            pos += 1
    return M


def tournament(line):
    require(len(line) == 351 and set(line) <= {48, 49})
    M = [[0] * 27 for _ in range(27)]
    for (i, j), c in zip(combinations(range(27), 2), line):
        M[i][j] = 1 if c == 49 else -1
        M[j][i] = -M[i][j]
    return M


def certificate(M, sign, directed):
    n = len(M)
    adj = {i: [j for j in range(n) if M[i][j] == sign] for i in range(n)}
    return pn.certificate(pn.Graph(n, directed=directed, adjacency_dict=adj))


def classes(mats, directed):
    """Map each canonical form to the canonical form of its negation."""
    out = {}
    for M in mats:
        a, b = certificate(M, 1, directed), certificate(M, -1, directed)
        require(a not in out, "repeated isomorphism class")
        out[a] = b
    require(all(out.get(b) == a for a, b in out.items()), "not closed")
    return len(out), sum(a == b for a, b in out.items())


def main(gpath, tpath):
    gdata, tdata = open(gpath, "rb").read(), open(tpath, "rb").read()
    require(hashlib.sha256(gdata).hexdigest() == SHA["graphs"], "graph file")
    require(hashlib.sha256(tdata).hexdigest() == SHA["tournaments"], "tournament file")
    graphs = [graph6(l) for l in gdata.splitlines() if l.strip()]
    tours = [tournament(l) for l in tdata.splitlines() if l.strip()]
    for M in graphs:
        check_factor(M, True)
    for M in tours:
        check_factor(M, False)
    ng, fg = classes(graphs, False)
    nt, ft = classes(tours, True)
    print("conference graphs on 29 vertices:", ng, "self-complementary:", fg)
    print("doubly regular tournaments on 27 vertices:", nt, "self-converse:", ft)
    total = ng * nt + fg * ft
    require(total % 2 == 0)
    print("twin Hadamard matrices of order 784 up to signed equivalence:", total // 2)


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
