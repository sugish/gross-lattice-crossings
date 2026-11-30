# /// script
# requires-python = ">=3.10"
# dependencies = ["python-flint==0.9.0"]
# ///
"""Independent finite check using ring class polynomials and Frobenius orbits.

Run with: uv run cm_crosscheck.py
Optionally compare the six integers in every row produced by verify.py:
    uv run cm_crosscheck.py --compare primes.csv
The main certificate uses only Python's standard library. This optional
program invokes python-flint for ring class polynomials and factorization.
"""
import argparse
import csv
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, gcd, isqrt
from pathlib import Path

from flint import __FLINT_VERSION__, __version__, fmpz_poly, nmod_poly


def require(condition, message):
    if not condition:
        raise ValueError(message)


def primes_through(limit):
    return [p for p in range(2, limit + 1)
            if all(p % q for q in range(2, isqrt(p) + 1))]


def class_number(discriminant):
    """Number of primitive positive proper binary classes."""
    total = 0
    for a in range(1, isqrt(-discriminant // 3) + 1):
        for b in range(-a, a + 1):
            c, remainder = divmod(b*b - discriminant, 4*a)
            if remainder or c < a or gcd(a, b, c) != 1:
                continue
            if b < 0 and (abs(b) == a or a == c):
                continue
            total += 1
    return total


@cache
def ring_class_polynomial(d):
    return fmpz_poly.hilbert_class_poly(-d)


def primitive_masks(p, cutoff):
    masks = {}
    for d in range(3, cutoff + 1):
        if d % 4 not in (0, 3) or pow(-d, (p-1)//2, p) != p-1:
            continue
        reduced = nmod_poly([int(c % p) for c in ring_class_polynomial(d).coeffs()], p)
        unit, factors = reduced.factor()
        require(int(unit) == 1, f"Nonmonic class polynomial at p={p}, d={d}")
        product = nmod_poly([1], p)
        for factor, multiplicity in factors:
            orbit = tuple(map(int, factor.coeffs()))  # increasing powers
            require(multiplicity == 1 and orbit[-1] == 1 and len(orbit) in (2, 3),
                    f"Unexpected factor at p={p}, d={d}")
            if len(orbit) == 3:
                constant, linear, _ = orbit
                det = linear*linear - 4*constant
                require(pow(det, (p-1)//2, p) == p-1, f"Reducible quadratic at p={p}")
            product *= factor
            masks[orbit] = masks.get(orbit, 0) | (1 << d)
        require(product == reduced, f"Factorization at p={p}, d={d}")
    # No ternary forms, quaternion order bases or evaluation tables are inputs.
    curves = p//12 + {1: 0, 5: 1, 7: 1, 11: 2}[p % 12]
    rational = (class_number(-4*p) + (class_number(-p) if p%4 == 3 else 0))//2
    counts = Counter(len(orbit)-1 for orbit in masks)
    require(counts[1] == rational and 2*counts[2] == curves-rational,
            f"Incomplete set of Frobenius orbits at p={p}")
    return masks


def verify_hasse(p, orbits):
    """Check the product of all orbit polynomials by the Hasse invariant."""
    x = nmod_poly([0, 1], p)
    m = (p-1)//2
    lo, hi = (m+1)//2, 2*m//3
    polynomial = nmod_poly([], p)
    # For j other than 0,1728 use y²=x³+3j/(1728-j)x+2j/(1728-j).
    # k counts cubic terms in the coefficient of x^(p-1). Clear the
    # common powers of j and its denominator in the resulting sum.
    for k in range(lo, hi+1):
        linear_count = 2*m-3*k
        constant_count = 2*k-m
        coeff = (comb(m, k)*comb(m-k, linear_count)
                 *pow(3, linear_count, p)*pow(2, constant_count, p)) % p
        polynomial += coeff * x**(hi-k) * (1728-x)**(k-lo)
    if p % 3 == 2:
        polynomial *= x
    if p % 4 == 3:
        polynomial *= x-1728
    polynomial *= pow(int(polynomial.leading_coefficient()), -1, p)
    product = nmod_poly([1], p)
    for orbit in orbits:
        product *= nmod_poly(list(orbit), p)
    require(product == polynomial, f"Hasse invariant and CM orbits disagree at p={p}")


def order_profile(mask, max_norm):
    """Degree counts by summing traces of all integral multiples of primitive lines."""
    counts = [0] * (max_norm//4 + 1)
    for scalar in range(1, isqrt(len(counts)-1) + 1):
        counts[scalar*scalar] += 2
    while mask:
        bit = mask & -mask
        d = bit.bit_length() - 1
        mask -= bit
        for content in range(1, isqrt(max_norm//d) + 1):
            gross_norm = content*content*d
            for trace in range(gross_norm % 2, isqrt(max_norm-gross_norm) + 1, 2):
                degree = (trace*trace + gross_norm) // 4
                counts[degree] += 2 if trace == 0 else 4
    # A square-root bound on each coefficient follows from r(d)<=2 for d<p.
    require(max(counts) < 256, "Increase the packing width for this range")
    return int.from_bytes(bytes(counts), "little")


def first_set_bit(x):
    require(x > 0, "Two complete profiles coincide throughout the test interval")
    return (x & -x).bit_length() - 1


def check_prime(p, show=False):
    if p < 5:
        return p, 1, 0, 0, 0, 0
    # Any missing type or coincident truncated profile is an explicit failure.
    cutoff = min(p-1, 4*((p+4)//15) + 20)
    masks = primitive_masks(p, cutoff)
    ordinary = {key: order_profile(mask, cutoff) for key, mask in masks.items()}
    gross_height = order_height = 0
    witnesses = []
    for left, right in combinations(masks, 2):
        h = first_set_bit(masks[left] ^ masks[right])
        degree = first_set_bit(ordinary[left] ^ ordinary[right]) // 8
        require(degree == (h+3)//4, f"First-difference identity at p={p}, h={h}")
        order_height = max(order_height, degree)
        if h > gross_height:
            gross_height = h
            witnesses = []
        if h == gross_height:
            witnesses.append((left, right))
    require(order_height <= (p+4)//15, f"Order cutoff failed at p={p}")
    if p%15 in (11, 14):
        expected = (4*p + {11: 1, 14: 4}[p%15])//15
        require(gross_height == expected and len(witnesses) == 1,
                f"Sharp progression at p={p}")
    elif len(masks) > 1:
        extras = {17, 19, 23, 31, 37, 43, 53, 67, 79, 127}
        require((order_height == (p+4)//15) == (p in extras),
                f"Rounded equality at p={p}")
    common_15 = sum(first_set_bit(masks[x]) == first_set_bit(masks[y]) == 15
                    for x, y in witnesses)
    if show:
        verify_hasse(p, masks)
        print(f"p={p}: types={len(masks)}, H_Gross={gross_height}, "
              f"H_order={order_height}, bound={(p+4)//15}, "
              f"Hasse polynomial agrees, example pair of orbit polynomials={witnesses[0]}")
    return p, len(masks), gross_height, order_height, len(witnesses), common_15


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare", type=Path, help="CSV generated by verify.py")
    args = parser.parse_args()
    rows = [check_prime(p) for p in primes_through(4095)]
    types = sum(row[1] for row in rows)
    pairs = sum(t*(t-1)//2 for _, t, *_ in rows)
    require((len(rows), types, pairs) == (564, 50682, 3114181), "Finite totals")
    print(f"python-flint {__version__}, FLINT {__FLINT_VERSION__}")
    print(f"Verified {len(rows)} primes, {types} types, {pairs} unordered pairs. "
          "The primes 2 and 3 each have one type.")
    if args.compare:
        with args.compare.open(encoding="ascii", newline="") as stream:
            reader = csv.reader(stream)
            next(reader)
            reference = [tuple(map(int, row)) for row in reader]
        require(rows == reference, "Finite table differs from the Clifford calculation")
        print("All six columns agree in every row of the supplied table.")
    for p in (59, 71, 4099, 4139, 4211):
        check_prime(p, show=True)


if __name__ == "__main__":
    main()
