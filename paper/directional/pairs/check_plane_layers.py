"""Finite checks of fixed-planes.md, Sections 1 and 2. Python 3.10+.

Run with no arguments for the sample, or --case 15 101 --rows for all
proper reduced forms and the completion labels up to simultaneous sign.
This counts labels, not isometry types or actual pairs of Gross lattices.
"""

import argparse
from collections import Counter
from functools import cache
from itertools import product
from math import gcd, isqrt


def check(ok, *where):
    if not ok:
        raise ArithmeticError(where)


@cache
def factors(n):
    return tuple(p for p in range(2, n+1)
                 if n % p == 0 and all(p % d for d in range(2, isqrt(p)+1)))


def class_number(discriminant):
    """Primitive [a,b,c], enumerated by |b| and the divisor a of ac."""
    count = 0
    for b in range(isqrt(-discriminant // 3) + 1):
        ac, rem = divmod(b*b - discriminant, 4)
        if rem:
            continue
        for a in range(max(1, b), isqrt(ac)+1):
            c, rem = divmod(ac, a)
            if not rem and gcd(a, b, c) == 1:
                # Both signs of nonzero b except on the reduction boundary.
                count += 1 + int(0 < b < a < c)
    return count


def grams(k, p):
    """All contents, ordered by d, then -d < 2u <= d <= e."""
    for d in range(1, isqrt(16*k*p // 3)+1):
        for u in range(-((d-1)//2), d//2+1):
            e, rem = divmod(4*k*p + u*u, d)
            if not rem and (d < e or (d == e and u >= 0)):
                yield d, u, e


@cache
def roots(k):
    """All residues modulo 2k, indexed by minus their square modulo 4k."""
    result = [[] for _ in range(4*k)]
    for x in range(2*k):
        result[-x*x % (4*k)].append(x)
    return result


def labels(k, p, d, u, e):
    length = 2*k
    pairs = set()
    for x, y in product(roots(k)[e % (4*k)], roots(k)[d % (4*k)]):
        if (x*y-u) % length:
            continue
        a, b, c = (e+x*x)//length, (x*y-u)//length, (d+y*y)//length
        det = length*(a*c-b*b) - a*y*y + 2*b*x*y - c*x*x
        check(det == 2*p and a % 2 == c % 2 == 0 and gcd(k, x, y) == 1,
              "completion", k, p, d, u, e, x, y)
        pairs.add((x, y))
    reps = []
    for x, y in sorted(pairs):
        neg = -x % length, -y % length
        check(neg in pairs and neg != (x, y), "sign orbit", k, p, x, y)
        if (x, y) < neg:
            reps.append((x, y))
    check(2*len(reps) == len(pairs), "orbit count")
    return reps


@cache
def square_classes(n):
    """Map each unit to the least residue in its coset of unit squares."""
    units = [x for x in range(1, n) if gcd(n, x) == 1]
    squares = {x*x % n for x in units}
    return {x: min(x*s % n for s in squares) for x in units}


def unit_value(a, b, c, n):
    """CRT on the radical of n gives a vector of unit norm."""
    x = y = 0
    modulus = 1
    for ell in factors(n):
        for i, j in ((1, 0), (0, 1), (1, 1)):
            if (a*i*i + b*i*j + c*j*j) % ell:
                break
        else:
            raise ArithmeticError("imprimitive form", a, b, c, ell)
        inv = pow(modulus, -1, ell)
        x += ((i-x)*inv % ell)*modulus
        y += ((j-y)*inv % ell)*modulus
        modulus *= ell
    return (a*x*x + b*x*y + c*y*y) % n


def verify(k, p, rows=False):
    check(k >= 2 and p >= 3 and factors(p) == (p,) and k % p, "parameters", k, p)
    t = 2**len(factors(k))
    # For each admissible content: modulus, expected index, class number.
    data = {1: (4*k, 2*t, class_number(-16*k*p))}
    if k*p % 4 == 3:
        data[4] = (k, t, class_number(-k*p))
    counts = {g: Counter() for g in data}
    hits = Counter()
    total = 0
    if rows:
        print("d u e content unit_residue labels_mod_sign")
    for d, u, e in grams(k, p):
        total += 1
        g = gcd(d, 2*u, e)
        reps = labels(k, p, d, u, e)
        allowed, value = False, None
        if g in data:
            n, index, h = data[g]
            value = unit_value(d//g, 2*u//g, e//g, n)
            cls = square_classes(n)
            counts[g][cls[value]] += 1
            allowed = cls[value] == cls[n-1]
        check(len(reps) == (t//2 if allowed else 0),
              "label test", k, p, d, u, e, g, value, reps)
        if reps:
            hits[g] += 1
        if rows:
            print(d, u, e, g, value, reps)
    for g, (n, index, h) in data.items():
        keys = set(square_classes(n).values())
        check(len(keys) == index and counts[g].keys() == keys,
              "square classes", k, p, g)
        check(all(index*x == h for x in counts[g].values()) and index*hits[g] == h,
              "fiber sizes", k, p, g, h, counts[g])
    return total, hits[1], hits[4], t//2, data[1][2], data.get(4, (0, 0, 0))[2]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", type=int, nargs=2, metavar=("K", "P"))
    parser.add_argument("--rows", action="store_true")
    args = parser.parse_args()
    if args.case:
        result = verify(*args.case, rows=args.rows)
        print("k p classes content1_hits content4_hits labels_per_hit h1 h4_if_used")
        print(*args.case, *result)
    else:
        if args.rows:
            parser.error("--rows requires --case K P")
        ks = (*range(2, 41), 45, 60, 84, 90, 105, 210)
        ps = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 73, 97, 101, 1009)
        results = [verify(k, p) for k, p in product(ks, ps) if k % p]
        print("cases classes content1_hits content4_hits labels_mod_sign")
        print(len(results), *(sum(row[j] for row in results) for j in range(3)),
              sum((a+b)*m for total, a, b, m, h1, h4 in results))
