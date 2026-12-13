"""Small checks for the twin and Hall group formulas and regular actions.

python3 verify-regular-groups.py             # regular actions, standard library
python3 verify-regular-groups.py --graphs    # also count graph automorphisms
Use Python 3.9+ with assertions enabled. The additional graph checks need
pynauty 2.8.8.1. The twin signed group orders at (5,7), (7,9), (9,11) and
(11,13) from --graphs enter the proof of Theorem 1 for s <= 12; no other
computation here is used as a proof in the paper.
"""
import argparse
from itertools import product
from math import gcd

if not __debug__:
    raise RuntimeError("Run Python without -O so all checks are performed.")


class Field:
    """Small polynomial basis fields, coefficients encoded low to high."""
    def __init__(self, n):
        # Relations i^2=-1, t^2=2 and w^3=w+1 respectively.
        p, rel = {9:(3,[-1,0]), 25:(5,[2,0]), 27:(3,[1,1,0])}.get(n,(n,[0]))
        self.n, self.p, self.f = n, p, len(rel)
        self.values = range(n)
        digits = [[(x//(p**i))%p for i in range(self.f)] for x in self.values]
        def pack(a):
            return sum((c%p)*p**i for i,c in enumerate(a))
        def mul(a,b):
            v = [0]*(2*self.f-1)
            for i,u in enumerate(a):
                for j,w in enumerate(b):
                    v[i+j] += u*w
            for k in range(len(v)-1,self.f-1,-1):
                for i,c in enumerate(rel):
                    v[k-self.f+i] += v[k]*c
            return pack(v[:self.f])
        self.add = [[pack([a+b for a,b in zip(x,y)]) for y in digits] for x in digits]
        self.mul = [[mul(x,y) for y in digits] for x in digits]
        assert all(set(row)==set(self.values) for row in self.mul[1:])
        squares = {self.mul[x][x] for x in self.values}
        self.chi = [0 if x==0 else (1 if x in squares else -1) for x in self.values]
        self.frob = [self.power(x,p) for x in self.values]
        self.trace = [self.absolute_trace(x) for x in self.values]
        assert set(self.trace)==set(range(p))

    def power(self,x,n):
        v = 1
        for _ in range(n):
            v = self.mul[v][x]
        return v

    def absolute_trace(self,x):
        v = 0
        for _ in range(self.f):
            v = self.add[v][x]
            x = self.frob[x]
        return v


def action(q,kind):
    """Build all permutations, then compare the entire sets of labelled blocks."""
    r = q+2
    A,B = Field(q),Field(r)
    pts = list(product(range(q),range(r)))
    encode = {x:i for i,x in enumerate(pts)}
    n = len(pts)
    D = {i for i,(x,y) in enumerate(pts) if y==0 or A.chi[x]*B.chi[y]==1}
    assert len(D)==(n-1)//2
    def add(t,i):
        x,y = t
        u,v = pts[i]
        return encode[A.add[x][u],B.add[y][v]]

    # These four instances use an automorphism of order 3, either a
    # Frobenius on F_27 or multiplication by a cube root of unity.
    if kind=="nilpotent":
        assert q==27 or r==27
        def S(x,y):
            return (A.frob[x],y) if q==27 else (x,B.frob[y])
        levels = [A.trace[x] if q==27 else B.trace[y] for x,y in pts]
    else:
        assert kind=="nonnilpotent" and r in (9,27)
        omega = next(z for z in range(2,q) if A.power(z,3)==1)
        if q==7:
            assert omega==2
        def S(x,y):
            return A.mul[omega][x],y
        levels = [B.trace[y] for x,y in pts]

    identity = list(range(n))
    s = [encode[S(*t)] for t in pts]
    powers = [identity,s,[s[i] for i in s]]
    assert s!=identity and [s[i] for i in powers[2]]==identity
    rows = [[add(t,i) for i in powers[levels[k]]] for k,t in enumerate(pts)]
    assert rows[0]==identity and [row[0] for row in rows]==identity
    for k,(t,row) in enumerate(zip(pts,rows)):
        assert len(set(row))==n
        # Every product has the right translation and linear part.
        # Thus the left translations close as permutations, in O(n^2).
        assert all(levels[row[j]]==(levels[k]+levels[j])%3 for j in identity)
        moved = {row[j] for j in D}
        assert moved=={add(t,j) for j in D}
        if k:
            assert len(D & moved)==(n-3)//4

    # Check the two axis subgroups directly from the multiplication table.
    # They have coprime orders q and r and together generate the whole group.
    X,Y = [encode[i,0] for i in range(q)], [encode[0,j] for j in range(r)]
    for part in (X,Y):
        assert {rows[i][j] for i in part for j in part}==set(part)
    commute = lambda I,J: all(rows[i][j]==rows[j][i] for i in I for j in J)
    assert not commute(identity,identity)
    assert commute(X,Y)==(kind=="nilpotent")
    print(f"({q},{r}) {kind}: {n} distinct permutations, all {n} blocks identical")


def prime_powers(limit):
    """Map each prime power n <= limit to (p, e) with n = p^e."""
    sieve = bytearray([1]) * (limit + 1)
    sieve[0] = sieve[1] = 0
    out = {}
    for p in range(2, limit + 1):
        if sieve[p]:
            sieve[p * p::p] = bytearray(len(sieve[p * p::p]))
            n, e = p, 1
            while n <= limit:
                out[n] = (p, e)
                n *= p
                e += 1
    return out


def check_twin_pairs(limit=10**6):
    """Theorem 11: the simplified tests agree with the gcd form, and list the
    twin prime power pairs below the limit with a nonabelian regular group."""
    pp = prime_powers(limit + 2)
    hits, total = [], 0
    for q in range(5, limit, 2):
        a, b = pp.get(q), pp.get(q + 2)
        if not a or not b:
            continue
        total += 1
        (p, ea), (l, eb), r = a, b, q + 2
        gcd_form = gcd(q * r, ea * eb * (q - 1) * (r - 1)) > 1
        simple = (ea * eb) % p == 0 or (ea * eb) % l == 0 or l == 3
        assert gcd_form == simple, (q, r)
        nonnil = eb % p == 0 or (r - 1) % p == 0 or ea % l == 0 or (q - 1) % l == 0
        assert nonnil == (eb % p == 0 or ea % l == 0 or l == 3), (q, r)
        if simple:
            hits.append((q, r))
    assert total == 8244, total
    assert hits == [(7, 9), (25, 27), (27, 29), (79, 81), (241, 243), (727, 729),
                    (19681, 19683), (823541, 823543)], hits
    print(f"Twin prime power pairs with 3 < q < {limit}: {total}; "
          f"nonabelian regular groups at {len(hits)}: " + ", ".join(map(str, hits)))


def check_developments():
    for q,expected in [(5,1),(7,3),(9,1),(11,1),(25,9),(27,3),(81,1)]:
        r = q+2
        a = {9:2,25:2,27:3,81:4}.get(q,1)
        b = {9:2,27:3}.get(r,1)
        g = gcd(q*r,a*b*(q-1)*(r-1))
        assert g==expected, (q,g,expected)
    print("GCD checks passed for q = 5, 7, 9, 11, 25, 27, 81.")
    check_twin_pairs()
    for q in (7,25):
        action(q,"nonnilpotent")
    for q in (25,27):
        action(q,"nilpotent")
    assert 81*83==6723 and 727*729==529983
    assert all(n%3==0 and n%9!=0 for n in (726,6*728))
    print("Comparison arithmetic passed for (81,83) and (727,729).")


def check_graphs():
    """Count both full groups independently of the regular-action tests."""
    import pynauty
    def field(m):
        # Prime fields and F_3[i], i^2=-1, encoded by a+3*b.
        if m == 9:
            def sub(x,y):
                return (x%3-y%3)%3 + 3*((x//3-y//3)%3)
            sq = {(a*a-b*b)%3 + 3*((2*a*b)%3) for a,b in product(range(3),repeat=2)}
        else:
            sub = lambda x,y: (x-y)%m
            sq = {a*a%m for a in range(m)}
        return sub, lambda x: 0 if x==0 else (1 if x in sq else -1)

    def twin(q):
        r = q+2
        subq, chi = field(q)
        subr, psi = field(r)
        labels = list(product(range(q),range(r)))
        D = {(x,y) for x,y in labels if y==0 or chi(x)*psi(y)==1}
        return [[int((subq(x,u),subr(y,v)) in D) for u,v in labels] for x,y in labels]

    def hall(p):
        U = {pow(i,6,p) for i in range(1,p)}
        for z in range(2,p):
            if len({pow(z,k,p) for k in range(p-1)})!=p-1:
                continue
            D = {(a*pow(z,k,p))%p for a in U for k in (0,1,3)}
            if all(len(D & {(a+b)%p for a in D})==(p-3)//4 for b in range(1,p)):
                return z, [[int((x-u)%p in D) for u in range(p)] for x in range(p)]
        raise ValueError(p)

    def graph_order(n,edges):
        g = pynauty.Graph(2*n,vertex_coloring=[set(range(n)),set(range(n,2*n))])
        for i,adj in enumerate(edges):
            g.connect_vertex(i,[n+j for j in adj])
        generators,mantissa,exponent,orbits,_ = pynauty.autgrp(g)
        order = round(mantissa * 10**exponent)
        if order >= 2**53:
            raise ValueError("Check rounding of nauty order")
        return order,len(set(orbits[:n]))

    def check(name,N,expected_design,expected_signed,exception=False):
        v = len(N)
        n = v+1
        k = (v-1)//2
        assert all(sum(row)==k for row in N)
        rows = [sum(x<<j for j,x in enumerate(row)) for row in N]
        assert all(bin(x&y).count("1")==(v-3)//4 for i,x in enumerate(rows) for y in rows[:i])
        d,do = graph_order(v,([j for j,x in enumerate(row) if x] for row in N))
        H = [[1]*n] + [[1]+[2*x-1 for x in row] for row in N]
        s,so = graph_order(2*n,([2*j+int(h!=sign) for j,h in enumerate(row)]
                                  for row in H for sign in (1,-1)))
        print(name,n,d,s,so,flush=True)
        assert (d,s,do,so)==(expected_design,expected_signed,1,1 if exception else 2)

    print("family parameter [generator] order design_group signed_group signed_row_orbits")
    for q,d,s in [(3,20160,10321920),(5,420,840),(7,3024,6048),
                  (9,7920,15840),(11,8580,17160)]:
        check("twin "+str(q),twin(q),d,s,q==3)
    for p,d,s in [(31,9999360,20478689280),(43,301,602),(127,2667,5334),
                  (223,8251,16502)]:
        z,N=hall(p)
        check("Hall %s %s"%(p,z),N,d,s,p==31)

if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--graphs",action="store_true")
    args = parser.parse_args()
    check_developments()
    if args.graphs:
        check_graphs()
