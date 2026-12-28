"""Exact finite tests for the inverse numerator and the complete linear sums.

Run with python -I -B paper/gross-minima/check_gap_v21.py.
Only the first test restricts the variables to units. The second tests
all residues, including empty fibres. No floating-point arithmetic.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from math import gcd


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


@lru_cache(None)
def units(d):
    return tuple(j for j in range(d) if gcd(j, d) == 1)


def inverse_gap(limit):
    """Two complete lists of the unit pairs at each signed gap."""
    counts = Counter()
    for d in range(1, limit + 1, 2):
        for e in range(1, limit + 1, 2):
            direct = defaultdict(set)
            for j in units(d):
                for jp in units(e):
                    direct[(e*j - d*jp) % (d*e)].add((j, jp))

            # Both signs of every residue, including nonzero lifts of zero.
            for g in range(-d*e, d*e + 1):
                if g == 0:
                    continue
                via_inverse = set()
                for u in units(d):
                    if (g*u - e) % d:
                        continue
                    j = pow(u, -1, d)
                    jp, rem = divmod(e*j - g, d)
                    check(rem == 0, "division", d, e, g, u)
                    if gcd(jp, e) == 1:
                        via_inverse.add((j, jp % e))
                    else:
                        counts["nonunit_rejected"] += 1
                expected = direct[g % (d*e)]
                check(expected == via_inverse, "gap", d, e, g, expected, via_inverse)
                counts["gaps"] += 1
                counts["pairs"] += len(expected)
                if gcd(d, e) > 1:
                    counts["shared_pairs"] += len(expected)

    # For d=e=g=3 and j=1, gu=e (mod d) but the quotient is zero.
    check(counts["nonunit_rejected"] > 0 and counts["shared_pairs"] > 0)
    return counts


@lru_cache(None)
def divisors(d):
    return tuple(r for r in range(1, d + 1) if d % r == 0)


@lru_cache(None)
def mobius(d):
    if d == 1:
        return 1
    return -sum(mobius(r) for r in divisors(d) if r < d)


def trace_square(d, coeff):
    """Sum |P(exp(2 pi i a/d))|^2 over units a, with P given by coeff.

    Insert sum_{s | gcd(a,d)} mu(s) for the unit condition. All a
    divisible by s give a full set of roots of order dividing r=d/s.
    Orthogonality gives r times the sum of the squared coefficient
    totals modulo r. Vanishing implies equality at every primitive root.
    """
    result = 0
    for r in divisors(d):
        weight = r * mobius(d // r)
        if weight:
            bins = [0] * r
            for exponent, multiplicity in coeff.items():
                bins[exponent % r] += multiplicity
            result += weight * sum(x*x for x in bins)
    return result


def linear_sums(limit):
    """Check sum_{gu=e} e_d(Au) = sum_{gt=A} e_d(te), in both signs."""
    counts = Counter()
    for d in range(1, limit + 1, 2):
        # Sanity checks for the exact trace, including d=1.
        check(trace_square(d, {0: 1}) == len(units(d)), "constant", d)
        if d > 1:
            check(trace_square(d, {x: 1 for x in range(d)}) == 0, "roots", d)
        residues = range(-(d // 2), d // 2 + 1)
        for g in range(-d, d + 1):
            if g == 0:
                continue
            h = gcd(g, d)
            for e in residues:
                left = [u for u in range(d) if (g*u - e) % d == 0]
                for a in residues:
                    right = [t for t in residues if (g*t - a) % d == 0]
                    delta = Counter((a*u) % d for u in left)
                    delta.subtract((e*t) % d for t in right)
                    check(trace_square(d, delta) == 0, "phase", d, g, e, a, delta)
                    counts["identities"] += 1
                    if h > 1:
                        counts["nonunit_g"] += 1
                    if bool(left) != bool(right):
                        counts["one_empty"] += 1

    # Restricting u and t to units would already fail at d=3, g=e=1, A=0.
    left = [u for u in units(3) if u % 3 == 1]
    right = [t for t in units(3) if t % 3 == 0]
    check(left == [1] and not right and trace_square(3, {0: 1}) > 0)
    check(counts["one_empty"] > 0)
    return counts


def lifted_sums(limit):
    """Check the lift and transposition used for (C8) in complete-sums-v21.md.

    Let d=a*d0. The left sum uses all u mod d with g0*u=e0 mod d0.
    Its character is e_d(-c*u). If a divides c, compare with a times
    the transposed sum at modulus d0. Otherwise compare with zero.
    """
    counts = Counter()
    for d in range(1, limit + 1, 2):
        for a in divisors(d):
            d0 = d // a
            for e0 in range(d0):
                for g0 in range(-d0, d0 + 1):
                    if not g0:
                        continue
                    fibre = [u for u in range(d) if (g0*u - e0) % d0 == 0]
                    for c in range(d):
                        delta = Counter((-c*u) % d for u in fibre)
                        if c % a == 0:
                            for t in range(d0):
                                if (g0*t - c//a) % d0 == 0:
                                    # Convert e_{d0}(-t*e0) to an exponent mod d.
                                    delta[(-a*t*e0) % d] -= a
                        elif fibre:
                            counts["forced_zero"] += 1
                        check(trace_square(d, delta) == 0, "lift", d, a, g0, e0, c)
                        counts["identities"] += 1
                        if a > 1:
                            counts["proper_lifts"] += 1
    check(counts["forced_zero"] > 0)
    return counts


def product_windows():
    """Compare the two counts for 0 < |ell*e0 - n| <= r/2 in (C8).

    Here n=D/a is an integer. Removing the centre leaves at most
    2*floor(r/2) products, even when individual ell intervals are tiny.
    """
    counts = Counter()
    for n in range(1, 82, 2):
        for lower in (1, 2, 4, 8, 16):
            shell = range(lower, 2*lower)
            for r in (1, 2, 3, 4, 5, 8, 17, 32, 75):
                top = n + r//2
                by_ell = Counter(
                    ell*e0 for ell in shell for e0 in range(1, top//ell + 1)
                    if 0 < 2*abs(ell*e0 - n) <= r
                )
                by_product = {}
                for p in range(max(1, n - r//2), top + 1):
                    if p == n:
                        continue
                    ways = sum(ell in shell for ell in divisors(p))
                    if ways:
                        by_product[p] = ways
                check(dict(by_ell) == by_product, "regroup", n, lower, r)
                max_tau = max(len(divisors(p)) for p in range(1, top + 1))
                check(sum(by_ell.values()) <= 2*(r//2)*max_tau, "bound", n, lower, r)
                counts["windows"] += 1
                if r < 2*lower:
                    counts["short"] += 1
    return counts


if __name__ == "__main__":
    print("Unit gaps, odd d,e <= 31", dict(inverse_gap(31)))
    print("Complete sums, odd d <= 31", dict(linear_sums(31)))
    print("Lifted sums, odd d <= 29", dict(lifted_sums(29)))
    print("Product windows, odd n <= 81", dict(product_windows()))
