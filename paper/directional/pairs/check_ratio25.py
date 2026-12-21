"""Check the ratio 25 for all common planes at level six in a finite sample.

Run python -B -O check_ratio25.py with Python 3.10+ and the two sibling
checkers. R is the larger of 144*h_j - 24*p, j=1,5, divided by the smaller.
The sample is the first ten primes above 10^7. At 65537 also compare
the plane list and both first excesses with direct enumerations.
"""

from functools import cache
from itertools import count, islice, product
from math import gcd, isqrt

from check_completed_pairs import completion, good_planes, prime, signed_shells
from check_plane_layers import check, labels, unit_value


def planes(p):
    """Unoriented strict planes of ../spectrum/correction.md, Section 2."""
    D = 24*p

    @cache
    def roots(d):
        # For d = f*m, lift every root modulo m through all f choices.
        f = next((a for a in range(2, isqrt(d)+1) if d % a == 0), d)
        m = d//f
        return [r for b in (roots(m) if m > 1 else (0,))
                for r in range(b, d, m) if (r*r + D) % d == 0]

    # Strict reduction gives 3*d^2 < 4*D. The completion identity
    # forces d to be a negative square modulo 24.
    allowed = {-a*a % 24 for a in range(12)}
    for d in range(145, isqrt(32*p)+1):
        if d % 24 not in allowed:
            continue
        for r in roots(d):
            if not 0 < 2*r < d:
                continue
            e = (D+r*r)//d
            if (d < e and 6*e < p and gcd(d, 2*r, e) == 1
                    and unit_value(d, 2*r, e, 24) == 23):
                yield d, r, e


def generators(p, H):
    """Return q and 5q after checking the kernel and both completion labels."""
    d, r, e = H
    reps = labels(6, p, *H)
    check(len(reps) == 2, "labels", p, H, reps)
    a, b = reps[0]
    orbit = [(j*a % 12, j*b % 12) for j in range(12)]
    kernel = {(x, y) for x, y in product(range(12), repeat=2)
              if (d*x+r*y) % 12 == (r*x+e*y) % 12 == 0}
    check(len(kernel) == 12 and set(orbit) == kernel and reps[1] in (orbit[5], orbit[7]),
          "kernel", p, H, reps)
    return orbit[1], orbit[5]


def minimum(H, q):
    """Exactly minimize H on q + 12 Z^2 by inverse Gram bounds."""
    d, r, e = H

    def norm(x, y):
        return d*x*x + 2*r*x*y + e*y*y

    def coords(a, radius):
        return range((a+radius) % 12 - radius, radius+1, 12)

    cap = norm(*((a+6) % 12 - 6 for a in q))
    D = d*e-r*r
    xs = coords(q[0], isqrt(e*cap // D))
    ys = coords(q[1], isqrt(d*cap // D))
    return min((norm(x, y), (x, y)) for x, y in product(xs, ys))


def criterion(H, S, u):
    """Test equality using only the shorter generator and a determinant-one basis."""
    d, r, e = H
    a, b = u
    check(gcd(a, b) == 1, "primitive", H, u)
    # Choose v=(x,y) with det(u,v)=1. Replacing v by v+n*u
    # changes the pairing by n*S.
    y = pow(a, -1, abs(b)) if b else a
    x = (a*y-1)//b if b else 0
    check(a*y-b*x == 1, "basis", H, u, x, y)
    t = ((d*a+r*b)*x + (r*a+e*b)*y) % S
    T = min(t, S-t)
    return 6*(d*e-r*r) >= T*(5*S-6*T)


def check_shells(p, H, qs, norms):
    """Count both signs in the completed ternary lattices up to a common cap."""
    d, _, e = H
    cap = (4*p + 6*(d+e))//24
    X, Y = [signed_shells(6, p, H, *completion(6, p, H, q), cap)[0] for q in qs]
    firsts = min(X-Y), min(Y-X)
    check([144*h-24*p for h in firsts] == norms, "first excesses", p, H, firsts, norms)


def verify(p, direct=False):
    forms = list(planes(p))
    if direct:
        check(sorted(forms) == [H for H, _ in good_planes(6, p)], "plane list", p)
    hits = 0
    for H in forms:
        d, r, e = H
        check(d*e-r*r == 24*p, "determinant", p, H)
        qs = generators(p, H)
        results = [minimum(H, q) for q in qs]
        norms = [m for m, _ in results]
        (S, u), (L, _) = sorted(results)
        check(all((m+24*p) % 144 == 0 for m in norms), "integrality", p, H, norms)
        check(0 < S < L <= 25*S, "ratio bound", p, H, norms)
        check((L == 25*S) == criterion(H, S, u), "criterion", p, H, results)
        hits += L == 25*S
        if direct:
            check_shells(p, H, qs, norms)
    return hits, len(forms)


def main():
    small = 65537
    check(prime(small), "small prime")
    direct = verify(small, direct=True)
    check(direct == (4, 25), "direct counts", small, direct)
    print("direct shells: p hits pairs")
    print(small, *direct)
    print("p hits pairs")
    primes = (p for p in count(10**7+1, 2) if prime(p))
    rows = [(p, *verify(p)) for p in islice(primes, 10)]
    for row in rows:
        print(*row)
    totals = sum(row[1] for row in rows), sum(row[2] for row in rows)
    check(rows[0] == (10000019, 118, 890) and totals == (1038, 7448),
          "sample counts", rows[0], totals)
    print("total", *totals)


if __name__ == "__main__":
    main()
