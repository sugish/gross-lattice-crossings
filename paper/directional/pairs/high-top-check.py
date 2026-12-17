"""Finite algebra checks for high-top-major.md, using only Python integers.

The cutoffs below give small test instances. They do not test a limiting
power saving or the size of an unspecified asymptotic constant.
"""

from collections import Counter
from functools import lru_cache
from math import gcd


def quotient_remainder(f, g):
    """Integer long division, ascending coefficients, monic divisor."""
    assert g[-1] == 1
    f = list(f)
    out = [0] * max(0, len(f) - len(g) + 1)
    for i in reversed(range(len(out))):
        out[i] = t = f[i + len(g) - 1]
        for j, c in enumerate(g):
            f[i + j] -= t * c
    return out, f[: len(g) - 1]


@lru_cache(maxsize=None)
def cyclotomic(k):
    f = [-1] + [0] * (k - 1) + [1]
    for d in range(1, k):
        if k % d == 0:
            f, rem = quotient_remainder(f, cyclotomic(d))
            assert not any(rem)
    return tuple(f)


def check_gauss(limit):
    counts = Counter()
    for k in range(1, limit + 1):
        for a in range(k):
            if gcd(a, k) != 1:
                continue
            squares = []
            for ell in range(k):
                phases = [(4 * a * x * x - ell * x) % k for x in range(k)]
                f = [0] * k
                for x in phases:
                    for y in phases:
                        f[(x - y) % k] += 1
                # The polynomial f at a primitive k-th root equals |G|^2.
                _, rem = quotient_remainder(f, cyclotomic(k))
                assert not any(rem[1:])
                value = rem[0]
                assert value in (0, k * gcd(8 * a, k))
                assert 0 <= value <= 8 * k
                squares.append(value)
                counts["zero" if not value else "positive"] += 1
                if value == 8 * k:
                    counts["sharp"] += 1
            assert sum(squares) == k * k
    assert all(counts[t] for t in ("zero", "positive", "sharp"))
    return counts


def check_modes(limit, width):
    counts = Counter()
    for r in (5, 7, 11, 13, 17, 19):
        q, rem = divmod(13 * r**4 + 2 * r**2 - 3, 12)
        assert not rem and q % 2 and q > 2 * width
        for k in range(1, limit + 1):
            d = gcd(k, q)
            # Enumerate frequencies first. The nearest multiple is unique.
            direct = set()
            for b in range(-(q // 2), q // 2 + 1):
                a = (k * b + q // 2) // q
                m = k * b - a * q
                if 0 < abs(m) <= width and gcd(a, k) == 1:
                    direct.add((m, b, a % k))
            # Enumerate rational centres first, allowing all lifts of b.
            reverse = set()
            for a in range(k):
                if gcd(a, k) != 1:
                    continue
                for m in range(-width, width + 1):
                    b, rem = divmod(a * q + m, k)
                    if rem or not m:
                        continue
                    b = (b + q // 2) % q - q // 2
                    reverse.add((m, b, a))
            assert reverse == direct
            by_m = Counter(m for m, _, _ in direct)
            for m, n in by_m.items():
                assert m % d == 0 and n <= d <= gcd(k, m)
                counts["multiple lifts"] += n > 1
            for m, b, a in direct:
                counts["modes"] += 1
                counts["nonunit"] += gcd(b, q) != 1
                counts["shared factor"] += d > 1
                # Verify the residual phase for the chosen lift of a.
                for j in (1, 4 * r**2 + 1, 5 * r**2 - 1):
                    assert (4 * (k * b - a * q - m) * j**2) % (k * q) == 0
    assert all(counts[t] for t in ("multiple lifts", "nonunit", "shared factor"))
    return counts


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to keep assertions enabled.")
    print("Gauss", dict(check_gauss(32)))
    print("Modes", dict(check_modes(32, 63)))
