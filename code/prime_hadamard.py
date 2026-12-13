"""Compare prime-order Hadamard difference sets. Python 3.9+, standard library.
Usage: python3 prime_hadamard.py 7 0,1,3 2,4,1
A set may instead be @path/to/residues.txt (commas or whitespace).
The input is a difference set, not an arbitrary matrix. See Theorem 10 of the paper.
"""
import argparse
import json
from math import isqrt, prod
from pathlib import Path


def validate(p, values):
    """Return distinct standard residues, checking every nonzero difference."""
    if type(p) is not int or p < 3 or p % 4 != 3:
        raise ValueError("p must be a prime congruent to 3 modulo 4")
    values = list(values)
    if len(values) != (p - 1) // 2 or any(type(v) is not int for v in values):
        raise ValueError("expected (p-1)/2 integers")
    if any(p % d == 0 for d in range(3, isqrt(p) + 1, 2)):
        raise ValueError("p must be prime")
    D = {v % p for v in values}
    if len(D) != len(values):
        raise ValueError("duplicate residue modulo p")
    mask = sum(1 << x for x in D)
    for shift in range(1, p):
        rotated = (mask << shift) | (mask >> (p - shift))
        if bin(rotated & mask).count('1') != (p - 3) // 4:
            raise ValueError(f"incorrect difference multiplicity at {shift}")
    return D


def center(p, D):
    c = sum(D) * pow(len(D), -1, p) % p
    return c, {(x - c) % p for x in D}


def scaled(p, D, a):
    return {a * x % p for x in D}


def orbit(p, D):
    """Canonical sorted tuple, one realizing scale, and all stabilizing scales."""
    best = tuple(sorted(D))
    scale = 1
    stabilizer = []
    for a in range(1, p):
        E = scaled(p, D, a)
        if E == D:
            stabilizer.append(a)
        candidate = tuple(sorted(E))
        if candidate < best:
            best, scale = candidate, a
    return best, scale, stabilizer


def binary_singer(p):
    """For p=2^e-1 prime, label nonzero binary vectors by a Singer cycle.
    Try multiplication by X modulo monic binary polynomials of degree e.
    An orbit of length p certifies the full cycle. A hyperplane is one block.
    """
    n = p + 1
    if n & (n - 1):
        return None
    for poly in range(n + 1, 2 * n, 2):
        x, seen, block = 1, set(), set()
        while x and x not in seen:
            if x < n // 2:
                block.add(len(seen))
            seen.add(x)
            x <<= 1
            if x >= n:
                x ^= poly
        if x == 1 and len(seen) == p:
            return block
    raise ArithmeticError("no Singer cycle found")


def matches(p, D0, reference):
    if reference is None:
        return False
    _, R = center(p, reference)
    return any(scaled(p, R, a) == D0 for a in range(1, p))


def orders(p, D0, m):
    """Handle exceptional families before using the multiplier formula."""
    if matches(p, D0, binary_singer(p)):
        e = p.bit_length()
        gl = prod((1 << e) - (1 << j) for j in range(e))
        return ("binary Singer and Paley" if p in (3, 7) else "binary Singer",
                gl, gl * 2 ** (2 * e + 1))
    if matches(p, D0, {x * x % p for x in range(1, p)}):
        if p == 11:
            return "Paley on 11 points", 660, 190080
        if p > 11:
            return "Paley", p * (p - 1) // 2, p * (p * p - 1)
    if p <= 11:
        raise ArithmeticError("unexpected small class")
    return "multiplier formula", p * m, 2 * p * m


def analyze(p, values):
    D = validate(p, values)
    c, D0 = center(p, D)
    key, scale, multipliers = orbit(p, D0)
    case, design, signed = orders(p, D0, len(multipliers))
    return dict(p=p, canonical=list(key), to_canonical=dict(a=scale, b=-scale*c % p),
                multipliers=multipliers, multiplier_count=len(multipliers),
                order_rule=case, design_order=design, signed_order=signed)


def compare(p, left, right):
    """Give an explicit affine witness, or two different canonical forms."""
    D, E = list(left), list(right)
    L, R = analyze(p, D), analyze(p, E)
    equivalent = L["canonical"] == R["canonical"]
    result = dict(left=L, right=R, signed_equivalent=equivalent)
    if equivalent:
        f, g = L["to_canonical"], R["to_canonical"]
        inv = pow(g["a"], -1, p)
        a, b = f["a"] * inv % p, (f["b"] - g["b"]) * inv % p
        if {(a*x + b) % p for x in D} != {y % p for y in E}:
            raise ArithmeticError("affine witness verification failed")
        result["left_to_right"] = dict(a=a, b=b)
    return result


def parse_set(arg):
    if arg.startswith("@"):
        arg = Path(arg[1:]).read_text(encoding="utf-8")
    return [int(x) for x in arg.replace(",", " ").split()]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p", type=int)
    parser.add_argument("left", help="comma-separated integers or @file")
    parser.add_argument("right", nargs="?", help="optional second set")
    args = parser.parse_args()
    try:
        D = parse_set(args.left)
        output = (analyze(args.p, D) if args.right is None
                  else compare(args.p, D, parse_set(args.right)))
    except (ValueError, OSError) as error:
        parser.error(str(error))
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
