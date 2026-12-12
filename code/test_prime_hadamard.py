"""Independent checks for prime_hadamard.py. Pass --graphs for pynauty checks."""
import argparse
from itertools import combinations
import runpy
from pathlib import Path
from prime_hadamard import analyze, compare, validate


def graph_orders(p, D, group_order):
    # Construct the two graphs directly, with no privileged borders or generators.
    B = [[(x - u) % p in D for u in range(p)] for x in range(p)]
    incidence = [[u for u, present in enumerate(row) if present] for row in B]
    H = [[1] * (p + 1)] + [[1] + [1 if b else -1 for b in row] for row in B]
    signed = [[2*j + (sign != h) for j, h in enumerate(row)]
              for row in H for sign in (1, -1)]
    return group_order(p, incidence)[0], group_order(2*(p+1), signed)[0]


def test(graphs):
    previous = runpy.run_path(str(Path(__file__).with_name("verify-127.py")))
    samples = []
    for p, n in [(3,3), (7,14), (11,22), (19,38)]:
        valid = []
        for D in combinations(range(p), (p-1)//2):
            # Independent ordered-difference check.
            counts = [0]*p
            for x in D:
                for y in D:
                    counts[(x-y) % p] += 1
            ok = all(c == (p-3)//4 for c in counts[1:])
            try:
                validate(p, D)
                assert ok
            except ValueError:
                assert not ok
            if ok:
                valid.append(D)
        assert len(valid) == n
        keys = {tuple(analyze(p, x)['canonical']) for x in valid}
        assert len(keys) == 1
        samples.append((p, set(valid[0])))
        print(p, len(valid), "valid sets, one class")
    for p in (23,31,43,127):
        samples.append((p, {i*i%p for i in range(1,p)}))
    samples.append((31, {pow(3, i, 31) for i in range(30) if i%6 in (0,1,3)}))
    samples.append((43, {pow(3, i, 43) for i in range(42) if i%6 in (0,1,3)}))
    classes = [D for _, D in previous['search']()]
    assert len(classes) == 6
    directory = Path(__file__).with_name("examples")
    for letter, entry in zip("ABC", (16, 17, 20)):
        X = set(map(int, (directory / (letter + ".txt")).read_text().split()))
        assert X in classes
        report = analyze(127, X)
        assert report["canonical"][13] == entry
        assert (report["design_order"], report["signed_order"]) == (889, 1778)
        print("Example", letter, "entry 14 =", entry)
    for D in classes:
        for E in classes:
            result = compare(127, D, E)
            assert result['signed_equivalent'] == (D == E)
    print("All 36 ordered comparisons at 127 agreed with the independent orbit search.")
    samples.extend((127, D) for D in classes)
    for p, D in samples:
        A = analyze(p, D)
        basic = (A["design_order"], A["signed_order"])
        if graphs:
            independent = graph_orders(p, D, previous['group_order'])
            assert independent == basic, (p, independent, basic)
        c = A['to_canonical']
        assert sorted((c['a']*x+c['b']) % p for x in D) == A['canonical']
        # Brute-force translations for each scale, without centering.
        translations = {frozenset((x+b)%p for x in D) for b in range(p)}
        assert A['multipliers'] == [a for a in range(1,p)
                                    if frozenset(a*x%p for x in D) in translations]
        for a,b in [(1,1), (2,0), (p-1, p+3)]:
            E = {(a*x+b) % p for x in D}
            r = compare(p,D,E)
            w = r['left_to_right']
            assert {(w['a']*x+w['b']) % p for x in D} == E
            assert r['right']['canonical'] == A['canonical']
            assert r['right']['signed_order'] == basic[1]
        print(p, A["order_rule"], *basic, "OK")
    for p, values in [(7,[0,1,2]), (7,[0,1,8]), (7,[1,2]), (7,[1,2,3.5]),
                      (15,list(range(7))), (5,[1,2]), (0,[])]:
        try:
            analyze(p, values)
        except ValueError:
            continue
        raise AssertionError("invalid input accepted")
    print("All checks passed.", "Independent graphs checked." if graphs else "Graphs skipped.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Do not disable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--graphs', action='store_true')
    test(parser.parse_args().graphs)
