"""Finite checks for common-fold-v21.md, using only the standard library.

Run from the repository root with
    python -I -B paper/gross-minima/check_common_v21.py

The first check enumerates complete residue grids. The second samples
algebraic inputs for (G3) and its extension under Moebius inversion.
These tests do not check the asymptotic estimates or require the sampled
phase parameters to arise from particular lattice vectors.
"""

from collections import Counter
from fractions import Fraction
from math import gcd
from random import Random


def jacobi(a, n):
    """Jacobi symbol for odd positive n, including n = 1."""
    sign = 1
    a %= n
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                sign = -sign
        if a % 4 == n % 4 == 3:
            sign = -sign
        a, n = n % a, a
    return sign if n == 1 else 0


def check_gap():
    """Compare (G1) with direct enumeration and check the sign in (G2)."""
    counts = Counter()
    for d in range(3, 40, 2):
        for e in range(3, 40, 2):
            for g in range(-30, 31):
                if g == 0:
                    continue
                expected = {
                    (j, jp)
                    for j in range(d)
                    for jp in range(e)
                    if gcd(j, d) == gcd(jp, e) == 1
                    and (j * e - jp * d - g) % (d * e) == 0
                }
                q = 4 * abs(g)
                odd = abs(g)
                v = 0
                while odd % 2 == 0:
                    odd //= 2
                    v += 1
                actual = set()
                for z in range(1, q):
                    if gcd(z, q) > 1 or (e - d * z) % q:
                        continue
                    zp = pow(z, -1, q)
                    b = (e - d * z) // (4 * g)
                    assert (e * zp - d) % q == 0
                    c = (e * zp - d) // (4 * g)
                    if gcd(b, d) > 1:
                        continue
                    assert gcd(c, e) == 1
                    j, jp = pow(4 * b, -1, d), pow(4 * c, -1, e)
                    assert (j, jp) not in actual
                    actual.add((j, jp))
                    # Check the forward map using standard inverse residues.
                    assert ((e - 4 * g * pow(4 * j, -1, d)) // d) % q == z
                    assert ((d + 4 * g * pow(4 * jp, -1, e)) // e) % q == zp
                    chi8 = -1 if z % 8 in (3, 5) else 1
                    exponent = ((z - 1) // 2) * (
                        (e - 1) // 2 + (odd - 1) // 2 + (g < 0)
                    )
                    predicted = chi8**v * jacobi(z, odd) * (-1)**exponent
                    assert jacobi(j, d) * jacobi(jp, e) == predicted, (d, e, g, z)
                    counts["positive" if g > 0 else "negative"] += 1
                    counts["even"] += int(g % 2 == 0)
                    counts["shared"] += int(gcd(d, e) > 1)
                assert expected == actual, (d, e, g, expected ^ actual)
    total = counts["positive"] + counts["negative"]
    assert total == 13502
    print(f"G1-G2: {total} pairs, {counts['positive']} positive gaps, "
          f"{counts['negative']} negative, {counts['even']} even, "
          f"{counts['shared']} with gcd(d,e)>1")


def check_phase():
    """Check (G3) and the rectangular Fourier reduction with exact fractions."""
    rng = Random(102836)
    counts = Counter()
    for _ in range(30000):
        d = rng.randrange(3, 80, 2)
        k, ell = rng.randrange(1, 24, 2), rng.randrange(1, 24, 2)
        r = rng.choice([a for a in range(1, d + 1) if d % a == 0])
        g = rng.choice([a for a in range(-19, 20) if a])
        q = 4 * abs(g)
        z = rng.choice([a for a in range(1, q) if gcd(a, q) == 1])
        e = r * ((d // r * z) % q + q * rng.randrange(1, 10))
        zp = pow(z, -1, q)
        assert (e - d * z) % (r * q) == (d - e * zp) % (r * q) == 0
        b = (e - d * z) // (4 * g)
        c = (e * zp - d) // (4 * g)
        # Extended kernel: b and c need not be units after Moebius inversion.
        M, Mp = rng.randrange(10000), rng.randrange(10000)
        t, tp = rng.randrange(-100, 20), rng.randrange(-100, 20)
        m = k * (2 * k * M - t * d)
        mp = ell * (2 * ell * Mp - tp * e)
        D, E = k * d, ell * e
        original = Fraction(-2 * M * b, d) + Fraction(2 * Mp * c, e)
        continuous = (
            Fraction(-m * E, 4 * k * ell * g * D)
            + Fraction(-mp * D, 4 * k * ell * g * E)
        )
        finite = (
            Fraction(2 * M * z + 2 * Mp * zp, 4 * g)
            + Fraction(-t * e, 4 * k * g)
            + Fraction(-tp * d, 4 * ell * g)
        )
        assert original == continuous + finite
        k0, ell0 = k // gcd(k, r), ell // gcd(ell, r)
        T, Tp = t % k0, tp % ell0
        W = Fraction(m // k + T * d, k)
        Wp = Fraction(mp // ell + Tp * e, ell)
        assert W.denominator == Wp.denominator == 1
        alpha, alphap = (d // r) % q, (e // r) % q
        i, j = (d // r // q) % ell0, (e // r // q) % k0
        assert (alphap - alpha * z) % q == 0
        reduced = (
            Fraction(W * z + Wp * zp, 4 * g)
            + Fraction(-T * alphap * r, 4 * k * g)
            + Fraction(-Tp * alpha * r, 4 * ell * g)
            - (1 if g > 0 else -1)
            * (Fraction(r * T * j, k) + Fraction(r * Tp * i, ell))
        )
        assert (reduced - finite).denominator == 1
        assert (r * q * ell0) % ell == (r * q * k0) % k == 0
        assert gcd(r // gcd(r, k), k0) == gcd(r // gcd(r, ell), ell0) == 1
        counts["trials"] += 1
        counts["shared_quotient"] += int(k != k0 or ell != ell0)
        counts["shared"] += int(gcd(d, e) > 1)
        counts["negative"] += int(g < 0)
    print(f"G3 and Fourier reduction: {counts['trials']} trials, "
          f"{counts['shared']} with gcd(d,e)>1, "
          f"{counts['shared_quotient']} with gcd(r,k*ell)>1, "
          f"{counts['negative']} negative gaps")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions remain enabled.")
    check_gap()
    check_phase()
