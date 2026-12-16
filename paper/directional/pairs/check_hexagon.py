"""Check the component and marking in hexagon.md at all odd primes below 4096.

Run with python -B -O check_hexagon.py. This finite check covers the entire
packet, including reduction boundaries. It does not test equidistribution.
"""

from math import gcd, isqrt


def reduced_forms(p):
    """One [a,2b,c] per proper class, using 2|b| <= a <= c."""
    # 4p = ac - b^2 >= 3a^2/4. On either boundary choose b >= 0.
    for a in range(1, isqrt(16 * p // 3) + 1):
        for b in range(-(a // 2), a // 2 + 1):
            c, rem = divmod(4 * p + b * b, a)
            if rem or c < a or gcd(a, 2 * b, c) != 1:
                continue
            if b < 0 and (c == a or 2 * abs(b) == a):
                continue
            yield a, b, c


def check_prime(p):
    classes = negative = 0
    for a, b, c in reduced_forms(p):
        classes += 1
        # Each value modulo four is determined by the two coordinate parities.
        odd = {v % 4 for v in (a, c, a + 2 * b + c) if v % 2}
        if len(odd) != 1:
            raise ValueError(("odd norm residues", p, a, b, c, odd))
        if odd != {3}:
            continue
        negative += 1
        b = abs(b)
        d, u, e = (c, b, a) if c % 2 else (a + c - 2 * b, a - b, a)
        # For the label q=(u,1) the product congruence holds identically.
        if d * e - u * u != 4 * p or d % 4 != 3 or (e + u * u) % 4:
            raise ValueError(("completion", p, d, u, e))
        if 0 < 2 * b < a < c and not (e < d and 0 < 2 * u < d):
            raise ValueError(("strict marking", p, d, u, e))
    if not classes or classes != 2 * negative:
        raise ValueError(("component size", p, classes, negative))
    return classes, negative


def main():
    primes = [p for p in range(3, 4096, 2)
              if all(p % t for t in range(3, isqrt(p) + 1, 2))]
    counts = [check_prime(p) for p in primes]
    totals = len(primes), sum(a for a, _ in counts), sum(b for _, b in counts)
    if totals != (563, 35802, 17901):
        raise ValueError(("unexpected totals", totals))
    print("odd primes=%d  proper classes=%d  negative classes=%d" % totals)


if __name__ == "__main__":
    main()
