"""R-01 numerical mirror of the Lean definitions (twin factor, twinH, rowProdSum).
Run: nice -n 19 ~/.venvs/claude/bin/python -I rounds/mirror.py   (single thread, < 1 CPU-minute)."""
import os, random, itertools
for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[v] = "1"
import numpy as np


def paley_prime(p):
    sq = {(x * x) % p for x in range(1, p)}
    M = np.zeros((p, p), int)
    for i in range(p):
        for j in range(p):
            if i != j:
                M[i, j] = 1 if (j - i) % p in sq else -1
    return M


def paley9():
    p = 3
    sq0 = {(x * x) % p for x in range(1, p)}
    c = next(x for x in range(1, p) if x not in sq0)  # nonsquare mod 3
    els = [(u, v) for u in range(p) for v in range(p)]
    mul = lambda a, b: ((a[0] * b[0] + c * a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)
    squares = {mul(e, e) for e in els if e != (0, 0)}
    M = np.zeros((9, 9), int)
    for i, a in enumerate(els):
        for j, b in enumerate(els):
            if i != j:
                M[i, j] = 1 if ((b[0] - a[0]) % p, (b[1] - a[1]) % p) in squares else -1
    return M


def drt15():
    S7 = paley_prime(7)
    H8 = np.zeros((8, 8), int)
    H8[0, :] = 1
    H8[1:, 0] = -1
    H8[1:, 1:] = np.eye(7, dtype=int) + S7
    K = np.block([[H8, H8], [-H8.T, H8.T]])
    d = K[0, :].copy()
    K2 = (d[:, None] * K) * d[None, :]
    return K2[1:, 1:] - np.eye(15, dtype=int)


def factor(m):
    if m == 9:
        return paley9()
    if m == 15:
        return drt15()
    return paley_prime(m)


def is_twin_factor(M):
    m = M.shape[0]
    if m % 2 == 0:
        return False
    if any(M[i, i] != 0 for i in range(m)):
        return False
    if any(M[i, j] not in (1, -1) for i in range(m) for j in range(m) if i != j):
        return False
    if (M.sum(1) != 0).any():
        return False
    G = M @ M.T
    if any(G[i, j] != -1 for i in range(m) for j in range(m) if i != j):
        return False
    if m % 4 == 1 and not (M == M.T).all():
        return False
    if m % 4 == 3 and not (M == -M.T).all():
        return False
    return (G == m * np.eye(m, dtype=int) - np.ones((m, m), int)).all()  # mul_transpose


def core(A, C, p, q):
    (i, x), (j, y) = p, q
    if x == y:
        return 1
    if i == j:
        return -1
    return A[i, j] * C[x, y]


def twinH(A, C):
    q, r = A.shape[0], C.shape[0]
    n = q * r + 1
    H = np.ones((n, n), int)
    for i in range(q):
        for x in range(r):
            for j in range(q):
                for y in range(r):
                    H[1 + i * r + x, 1 + j * r + y] = core(A, C, (i, x), (j, y))
    return H


def idx(i, x, r):
    return 1 + i * r + x


def S(H, rows):
    return int(np.prod(H[list(rows), :], axis=0).sum())


random.seed(1)
for s in (6, 8, 10, 12, 14):
    q, r = s - 1, s + 1
    A, C = factor(q), factor(r)
    assert is_twin_factor(A) and is_twin_factor(C), s
    H = twinH(A, C)
    n = H.shape[0]
    had = (H @ H.T == s * s * np.eye(n, dtype=int)).all()
    nn = (twinH(-A, -C) == H).all()
    tr = (H.T == twinH(-A, C)).all() and (H.T == twinH(A, -C)).all()
    skewside = "A skew" if q % 4 == 3 else "C skew"
    # rect_value, all rectangles for small s, sample for larger
    bad = 0
    cnt = 0
    for i, j in itertools.combinations(range(q), 2):
        for x, y in itertools.combinations(range(r), 2):
            rows = [idx(i, x, r), idx(i, y, r), idx(j, x, r), idx(j, y, r)]
            cnt += 1
            if S(H, rows) != s * s - 4 * s:
                bad += 1
    print(f"s={s} ({skewside}): twin factors ok, Hadamard={had}, H(-A,-C)=H={nn}, H^T=H(-A,C)=H(A,-C)={tr}, "
          f"rect_value: {cnt - bad}/{cnt} rectangles have S=s^2-4s={s*s-4*s}")
    # non-rectangle quadruples
    thr = s * s - 4 * s
    mx = {}
    def rec(name, rows):
        v = abs(S(H, rows))
        mx[name] = max(mx.get(name, 0), v)
    for _ in range(3000):
        i, j, k, l = random.sample(range(q), 4)
        x, y, z, w = random.sample(range(r), 4)
        rec("4dist/4dist", [idx(i, x, r), idx(j, y, r), idx(k, z, r), idx(l, w, r)])
        rec("2+2/4dist(paired I)", [idx(i, x, r), idx(i, y, r), idx(j, z, r), idx(j, w, r)])
        rec("4dist/2+2(paired X)", [idx(i, x, r), idx(j, x, r), idx(k, y, r), idx(l, y, r)])
        rec("3+1/any", [idx(i, x, r), idx(i, y, r), idx(i, z, r), idx(j, w, r)])
        rec("2+1+1/any", [idx(i, x, r), idx(i, y, r), idx(j, z, r), idx(k, w, r)])
        rec("line {i}xX", [idx(i, x, r), idx(i, y, r), idx(i, z, r), idx(i, w, r)])
        rec("line Ix{x}", [idx(i, x, r), idx(j, x, r), idx(k, x, r), idx(l, x, r)])
        rec("border+3 dist/dist", [0, idx(i, x, r), idx(j, y, r), idx(k, z, r)])
        rec("border+2+1", [0, idx(i, x, r), idx(i, y, r), idx(j, z, r)])
        rec("border+3 line", [0, idx(i, x, r), idx(i, y, r), idx(i, z, r)])
    print(f"   non-rectangle max |S| over samples (threshold {thr}): " +
          ", ".join(f"{k}={v}" for k, v in mx.items()))
    if s < 14:
        print("   (s < 14: marked non-rectangles may occur; exclusion is only claimed for s >= 14)")
    if s >= 14:
        assert all(v < thr for k, v in mx.items() if not k.startswith("line") and k != "border+3 line"), mx
        print("   s=14: every sampled non-line, non-rectangle quadruple has |S| < 140; lines may be marked (allowed by finite_marked)")
print("mirror OK")
