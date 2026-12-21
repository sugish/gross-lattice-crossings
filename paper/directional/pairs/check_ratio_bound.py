"""Finite ratio certificate for every pair on a fixed short axis.

Run python -B -O paper/directional/pairs/check_ratio_bound.py.
Add --short to stop at d=299 instead of d=1000. Python 3.10+ and the
standard library suffice. No saved tables, other modules or prime samples.

The input is the fixed-axis theorem in ../spectrum/proof.md, Section 1.
For p >= P(d) = max(4096,d**3) and a unit class r, it identifies types
with distinct primitive profiles. If the first directed difference is
(m,T), its first excess h satisfies

    d*(6*h-p) = (24*m-d)*p + 6*T**2,      0 < 32*T**2 < d**3.

Thus a direction is above p/6 iff 24*m >= d. On pairs above in BOTH
directions we certify R <= 25, except for the single unordered pair at
d=96 in each class p=41,89 mod 96, with R=49 exactly. Both the slope
and the value at P(d) are checked; the result holds on the whole ray.
The counts are over (d, unit class, unordered pair), not at one prime.
"""
import argparse
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd, isqrt


def require(ok, *context):
    if not ok:
        raise ArithmeticError(context)


def labels(d, k, w, b):
    """Solve A*(s,t)=0 mod d directly, A=[[2k,w],[w,2b]].

    For each t solve the first congruence by cancelling gcd(2k,d),
    then impose the second. Since det A=d, the kernel is the image
    of -adj(A), of size d. The integral lift -(A/d)*(s,t) gives (v,u)
    and determines the admissible prime class modulo d.
    """
    g = gcd(2*k, d)
    period = d//g
    inv = pow(2*k//g, -1, period)
    count = 0
    for t in range(0, d, g//gcd(g, w)):
        start = ((-w*t//g)*inv) % period
        for s in range(start, d, period):
            u, rem = divmod(-w*s-2*b*t, d)
            if rem:
                continue
            v, rem = divmod(-2*k*s-w*t, d)
            require(not rem, "first congruence", d, k, w, b, s, t)
            count += 1
            r = (-k*u*u+w*u*v-b*v*v) % d
            if gcd(r, d) == 1:
                yield r, s, t
    require(count == d, "kernel size", d, k, w, b, count)


def lifts(d, k, w, b):
    """One sign per projection. Keep nonprimitive projections as well.

    The bounds follow by completing each square in m=bx^2-wxy+ky^2.
    At fixed m the gcd of any projection divides j, the largest integer
    whose square divides m. Primitive lifts therefore repeat modulo d*j.
    """
    cap = (d-1)//8
    xmax, ymax = isqrt(4*k*cap//d), isqrt(4*b*cap//d)
    for x in range(xmax+1):
        for y in range(-ymax, ymax+1):
            if x == 0 and y <= 0:
                continue
            m = b*x*x-w*x*y+k*y*y
            if m > cap:
                continue
            j = next(a for a in range(isqrt(m), 0, -1) if m % (a*a) == 0)
            g = gcd(x, y)
            require(j % g == 0, "content", d, m, x, y)
            for z in range(j):
                if gcd(z, g) == 1:
                    yield m, x, y, d*z, d*j


def profiles(d):
    rows = defaultdict(set)
    for k in range(1, isqrt(d//3)+1):
        for w in range(k+1):
            b, rem = divmod(d+w*w, 4*k)
            if rem or b < k or gcd(k, w, b) != 1:
                continue
            moves = tuple(lifts(d, k, w, b))
            for r, s, t in labels(d, k, w, b):
                points = set()
                for m, x, y, shift, modulus in moves:
                    a = (s*x+t*y+shift) % modulus
                    points.add((m, min(a, modulus-a)))
                rows[r].add(frozenset(points))
    return rows


def line(d, r, delta):
    """Coefficients of d*(6*h-p), certified for all p >= P(d)."""
    require(delta, "missing reverse difference", d, r)
    m, t = min(delta)
    require(0 < 32*t*t < d**3 and (4*r*m+t*t) % d == 0,
            "first witness", d, r, m, t)
    return 24*m-d, 6*t*t


def classify(d, r, left, right, special):
    (a, b), (c, e) = sorted((line(d, r, left-right), line(d, r, right-left)))
    p0 = max(4096, d**3)
    lo, hi = a*p0+b, c*p0+e
    require(lo < hi and (lo > 0) == (a >= 0) and (hi > 0) == (c >= 0),
            "ordering", d, r, a, b, c, e)
    if a < 0:
        return "both below" if c < 0 else "one below"
    if a == 0:
        require(c == 0, "unbounded ratio", d, r, a, b, c, e)
        if d == 96:
            require(b % d == e % d == 0, "nonintegral constants", d, r, b, e)
            special[r, b//d, e//d] += 1
            if e == 49*b:
                return "exact 49"
            require(25*e == 121*b, "other constant", d, r, b, e)
            return "exact 121/25"
    require(c <= 25*a and hi <= 25*lo, "ratio above 25", d, r, a, b, c, e)
    if a == c and a > 0:
        require(e > b, "equal layers", d, r, b, e)
        return "decreases to 1"
    require(c == 25*a and e <= 25*b, "other limit", d, r, a, b, c, e)
    return "exact 25" if e == 25*b else "increases to 25"


FIELDS = ("units", "types", "pairs", "both below", "one below", "decreases to 1",
          "exact 121/25", "increases to 25", "exact 25", "exact 49")
EXPECTED = {
    299: (27316, 24141, 41763, 39364, 1042, 486, 2, 677, 190, 2),
    1000: (304190, 469056, 1709016, 1693478, 1042, 4814, 2, 7530, 2148, 2),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--short", action="store_true", help="stop at d=299")
    stop = 299 if parser.parse_args().short else 1000
    counts, special = Counter(), Counter()
    for d in range(3, stop+1):
        rows = profiles(d)
        for r in range(1, d):
            if gcd(r, d) != 1:
                continue
            entries = rows.get(r, ())
            counts["units"] += 1
            counts["types"] += len(entries)
            counts["pairs"] += len(entries)*(len(entries)-1)//2
            for left, right in combinations(entries, 2):
                counts[classify(d, r, left, right, special)] += 1
        if d in EXPECTED:
            require(special == {(41, 1, 49): 1, (89, 1, 49): 1,
                                (17, 25, 121): 1, (65, 25, 121): 1},
                    "d=96 classes and constants", special)
            require(counts == dict(zip(FIELDS, EXPECTED[d])), "census", d, counts)
            print(f"3 <= d <= {d}, simultaneous p >= {d**3}")
            print(", ".join(f"{name}={counts[name]}" for name in FIELDS))
    print("d=96: (r, smaller 6h-p, larger 6h-p) =", sorted(special))


if __name__ == "__main__":
    main()
