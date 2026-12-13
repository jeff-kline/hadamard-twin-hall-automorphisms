"""Checks for Sections 1, 7.2 and 8.3 of the paper. Run with Python 3.9+ and assertions enabled.
python3 verify-127.py            # standard library only
python3 verify-127.py --graphs   # also needs pynauty 2.8.8.1

No list of difference set representatives is supplied to the search. For
completeness of the search space use the Second Multiplier Theorem (2 is
a multiplier since n1 = 32 = 2^5 > 31 and gcd(32,127) = 1), or compare with the known six classes.
No generators of automorphism groups are given to nauty.
"""
import argparse
from collections import Counter
from itertools import combinations, permutations
from math import gcd, isqrt, prod

if not __debug__:
    raise RuntimeError("Do not disable assertions.")

p = 127
P = range(p)
J = range(18)
cosets = [{pow(3,i,p)*pow(2,j,p)%p for j in range(7)} for i in J]
assert len({pow(3,i,p) for i in range(126)}) == 126
assert len(set.union(*cosets)) == 126 and pow(2,7,p)==1
all_bits = (1<<p)-1
gl = prod(128 - 2**j for j in range(7))


def basic():
    B = {frozenset((x+i)%7 for x in (0,1,3)) for i in range(7)}
    aut = [f for f in permutations(range(7))
           if {frozenset(f[x] for x in b) for b in B} == B]
    cycles = 0
    for f in aut:
        y, seen = 0, set()
        while y not in seen:
            seen.add(y)
            y = f[y]
        cycles += len(seen)==7
    assert len(aut)==168 and cycles==8*6
    print("Fano plane: 168 automorphisms, 8 subgroups of order 7")
    for t,other,size in [(2,83,6723),(3,727,529983),(4,6563,43059843)]:
        v = 3**(2*t)
        assert all(other%a for a in range(2,isqrt(other)+1))
        assert abs(v-other)==2 and v*other==size
        assert gcd(v*other,2*t*(v-1)*(other-1))==(9 if t==3 else 1)
        z, bound = 2*t, 3
        while z%3==0:
            z //= 3
            bound *= 3
        assert bound < 3**t
        print("Twin sizes",v,other,"points",size,"3-part exponent bound",bound)


def canonical(I):
    return min(tuple(sorted((i+k)%18 for i in I)) for k in J)


def normalize(D):
    c = (sum(D)*pow(len(D),-1,p))%p
    return {(x-c)%p for x in D}


def identify(D):
    D = normalize(D)
    I = [i for i in J if cosets[i] <= D]
    assert len(I)==9 and len(D)==63
    return canonical(I)


def singer():
    # Multiply by X modulo X^7 + X + 1. All nonzero vectors lie on
    # a single orbit. The vanishing top coordinate selects a hyperplane.
    x, seen, S = 1, set(), set()
    for i in P:
        assert 0<x<128 and x not in seen
        seen.add(x)
        if x<64:
            S.add(i)
        x = (x<<1) ^ (131 if x>=64 else 0)
    assert x==1
    return S


def mask(D):
    return sum(1<<x for x in D)


def shift(m,i):
    return ((m<<i)|(m>>(p-i))) & all_bits


def search():
    # The zero-sum translate is unique and fixed by multiplication by
    # two. It omits zero since 63 = 9*7. Scaling rotates the orbit indices.
    count = 0
    for I in combinations(J,9):
        D = set.union(*(cosets[i] for i in I))
        m = mask(D)
        if not all(bin(m & shift(m,i)).count("1")==31 for i in range(1,p)):
            continue
        count += 1
        if I==canonical(I):
            assert normalize(D)==D
            assert Counter((a-b)%p for a in D for b in D if a!=b)==Counter(
                {j:31 for j in range(1,p)})
            yield I,D
    assert count==18*4+6+2
    print("All 48620 unions checked,",count,"normalized sets.")


def group_order(n, adjacency):
    # The wrapper gives a floating-point group order. Instead use orbit-
    # stabilizer with repeated individualization, multiplying integers only.
    import pynauty
    colors = [set(range(n)),set(range(n,2*n))]
    adj = {i:[n+j for j in row] for i,row in enumerate(adjacency)}
    assert len(adj)==n
    order = 1
    orbit_count = None
    while True:
        g = pynauty.Graph(2*n,adjacency_dict=adj,vertex_coloring=colors)
        _,_,_,orbit,_ = pynauty.autgrp(g)
        if orbit_count is None:
            orbit_count = len(set(orbit[:n]))
        sizes = Counter(orbit)
        x = max(range(2*n),key=lambda i:sizes[orbit[i]])
        size = sizes[orbit[x]]
        if size==1:
            return order,orbit_count
        order *= size
        C = next(c for c in colors if x in c)
        C.remove(x)
        colors.append({x})


def graphs(D):
    # Points and blocks have different colors. Both graphs are unmarked.
    B = [[(x-u)%p in D for u in P] for x in P]
    d,od = group_order(p,([i for i,b in enumerate(row) if b] for row in B))
    H = [[1]*128]+[[1]+[1 if b else -1 for b in row] for row in B]
    s,os = group_order(256,([2*j+int(h!=sign) for j,h in enumerate(row)]
                           for row in H for sign in (1,-1)))
    assert od==1
    return d,s,os


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--graphs",action="store_true")
    args = parser.parse_args()
    basic()
    names = {identify(singer()):"Singer",
             identify({i*i%p for i in range(1,p)}):"Paley",
             identify(set.union(*(cosets[i] for i in J if i%6 in (0,1,3)))):"Hall"}
    assert len(names)==3
    expected = {"Singer":(7,gl,2**15*gl,1),"Paley":(63,8001,2048256,1),
                "Hall":(21,2667,5334,2),"Other":(7,889,1778,2)}
    classes = Counter()
    for I,D in search():
        name = names.get(I,"Other")
        classes[name] += 1
        mult = sum({a*x%p for x in D}==D for a in range(1,p))
        assert mult==expected[name][0]
        print(name,I,"multipliers",mult,flush=True)
        if args.graphs:
            result = graphs(D)
            print("  design, signed, row orbits:",result,flush=True)
            assert result==expected[name][1:]
    assert classes==Counter({"Singer":1,"Paley":1,"Hall":1,"Other":3})
    print("Six classes verified.")


if __name__=="__main__":
    main()
