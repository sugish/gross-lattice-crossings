"""Exact finite certificate for the sharp endomorphism-degree cutoff.

Run with Python 3.9+ using "python verify.py". No inputs or dependencies.
Use --csv FILE to save the per-prime results. Checks also run under python -O.
"""

import argparse
import csv
from collections import defaultdict
from itertools import combinations, product
from math import gcd, isqrt


P = 4096


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def class_number(discriminant):
    """Proper class number of a negative order discriminant by Gauss reduction."""
    count = 0
    for a in range(1, isqrt(-discriminant // 3) + 1):
        for middle in range(-a, a + 1):
            c, remainder = divmod(middle*middle - discriminant, 4*a)
            if remainder or c < a or gcd(a, middle, c) > 1:
                continue
            if middle < 0 and (a == -middle or a == c):
                continue
            count += 1
    return count


def type_number(p):
    if p in (2, 3):
        return 1
    ideal_classes = p//12 + {1: 0, 5: 1, 7: 1, 11: 2}[p % 12]
    numerator = 2*ideal_classes + class_number(-4*p)
    if p % 4 == 3:
        numerator += class_number(-p)
    require(numerator % 4 == 0, ("type number", p))
    return numerator // 4


def even_matrices(p):
    """Generate positive definite even matrices M of determinant 2p.

    Only actual witnesses are needed. Completeness is certified by type_number.
    """
    a = 1
    while 2*a**3 <= p:
        for b in range(a, isqrt(p // (2*a)) + 1):
            for w in range(a + 1):
                leading_minor = 4*a*b - w*w
                for v in range(a + 1):
                    for u in range(-b, b + 1):
                        c, remainder = divmod(p + a*u*u + b*v*v - u*v*w,
                                              leading_minor)
                        if remainder == 0 and c >= b:
                            yield a, b, c, u, v, w
        a += 1


def shell_bits(p, entries, bound):
    """Bit n is 1 when there is a primitive sign pair of norm n <= bound."""
    a, b, c, u, v, w = entries
    A, D, F = 4*b*c - u*u, 4*a*c - v*v, 4*a*b - w*w
    H, J, K = u*v - 2*c*w, u*w - 2*b*v, v*w - 2*a*u
    x_bound, y_bound, z_bound = (isqrt(bound*t // p) for t in (a, b, c))
    bits = 0
    for x in range(x_bound + 1):
        for y in range(-y_bound if x else 0, y_bound + 1):
            for z in range(-z_bound if x or y else 1, z_bound + 1):
                if gcd(x, y, z) != 1:
                    continue
                n = A*x*x + D*y*y + F*z*z + 2*(H*x*y + J*x*z + K*y*z)
                if n <= bound:
                    require(n > 0 and not (bits & (1 << n)),
                            ("positive norm and short-shell uniqueness", p, entries, n))
                    bits |= 1 << n
    return bits


def first_bit(bits):
    """Index of the least 1-bit in a nonzero nonnegative integer."""
    return (bits & -bits).bit_length() - 1


def finite_prime(p):
    total = type_number(p)
    if p in (2, 3):
        return (p, total, 0, 0, 0, 0)
    bound = (4*p + 4)//15
    spectra = {shell_bits(p, matrix, bound) for matrix in even_matrices(p)}
    require(len(spectra) == total, ("type-count mismatch", p, len(spectra), total))
    h = maximizing = marked15 = 0
    for left, right in combinations(spectra, 2):
        first = first_bit(left ^ right)
        if first >= h:
            if first > h:
                h, maximizing, marked15 = first, 0, 0
            maximizing += 1
            if left and right and first_bit(left) == 15 and first_bit(right) == 15:
                marked15 += 1
    return p, total, h, (h + 3)//4, maximizing, marked15


def binary_forms(d):
    """One reduced form per GL(2,Z)-class: (a,b,w) with 4ab-w^2=d."""
    for a in range(1, isqrt(d // 3) + 1):
        for w in range(a + 1):
            b, remainder = divmod(d + w*w, 4*a)
            if remainder == 0 and b >= a and gcd(a, b, w) == 1:
                yield a, b, w


def binary_vectors(d, a, b, w, norm):
    """All (x,y) with b*x^2 - w*x*y + a*y^2 = norm, by the inverse Gram."""
    xmax, ymax = isqrt(4*a*norm // d), isqrt(4*b*norm // d)
    return [(x, y) for x in range(-xmax, xmax+1) for y in range(-ymax, ymax+1)
            if b*x*x - w*x*y + a*y*y == norm]


def marked_orbits(d, a, b, w):
    """Yield (p mod d, least residual on the shortest binary layer) per orbit."""
    shortest = binary_vectors(d, a, b, w, a)
    automorphisms = []
    for (x, y), (z, t) in product(binary_vectors(d, a, b, w, b), shortest):
        if abs(x*t - y*z) == 1 and 2*b*x*z - w*(x*t + y*z) + 2*a*y*t == -w:
            automorphisms.append((x, y, z, t))
    chars = {}
    for u, v in product(range(d), repeat=2):
        residue = (w*u*v - a*u*u - b*v*v) % d
        if gcd(residue, d) == 1:
            key = (w*u - 2*b*v) % d, (w*v - 2*a*u) % d
            require(chars.setdefault(key, residue) == residue, ("offset", d, key))
    while chars:
        (j, k), residue = next(iter(chars.items()))
        orbit = {((x*j + y*k) % d, (z*j + t*k) % d) for x, y, z, t in automorphisms}
        require((j, k) in orbit, ("identity missing", d))
        for image in orbit:
            require(chars.pop(image) == residue, ("orbit", d, image))
        residual = min((sign*(j*x + k*y)) % d
                       for x, y in shortest for sign in (1, -1))
        yield residue, residual


def certified_small(a, t, d):
    # 15(4pa+t^2) <= d(4p-59) for every p >= P.
    return 15*a <= d and 15*(4*P*a + t*t) <= d*(4*P - 59)


def fixed_axes():
    groups = defaultdict(list)
    coarse_groups = defaultdict(list)
    coarse_forms = []
    for d in range(3, 96):
        for a, b, w in binary_forms(d):
            candidate = not certified_small(a, d//2, d)
            if candidate:
                coarse_forms.append((d, a, b, w))
            for residue, residual in marked_orbits(d, a, b, w):
                groups[d, residue].append((a, residual))
                if candidate:
                    coarse_groups[d, residue].append((a, residual))
    all_marks = sum(map(len, groups.values()))
    pairs = 0
    survivors = []
    for (d, residue), labels in groups.items():
        for pair in combinations(labels, 2):
            pairs += 1
            if not any(certified_small(a, t, d) for a, t in pair):
                survivors.append((d, residue, sorted(pair)))
    expected = [(15, 11, [(1, 1), (1, 4)]), (15, 14, [(1, 2), (1, 7)])]
    coarse_pairs = sorted((d, residue, sorted(pair))
                          for (d, residue), labels in coarse_groups.items()
                          for pair in combinations(labels, 2))
    require(sorted(survivors) == expected and coarse_pairs == expected, "axis exceptions")
    require((len(coarse_forms), all_marks, pairs) == (16, 1530, 1268), "axis totals")
    print("Axis certificate: %d coarse forms, %d marks, %d pairs; %d eliminated."
          % (len(coarse_forms), all_marks, pairs, pairs - len(survivors)))
    print("Surviving (d, p mod d, two (a,t) labels):", sorted(survivors))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", metavar="FILE", help="save the per-prime results")
    args = parser.parse_args()
    fixed_axes()
    primes = [p for p in range(2, P) if all(p % i for i in range(2, isqrt(p)+1))]
    rows = [finite_prime(p) for p in primes]
    ternary_extra, order_extra, small_exceptions = [], [], []
    for p, total, gross, order, maximizing, marked15 in rows:
        require(gross <= (4*p+4)//15 and order <= (p+4)//15, ("bounds", p))
        if total == 1:
            continue
        r = p % 15
        if r in (11, 14):
            require(15*gross == 4*p + (1 if r == 11 else 4), ("sharp class", p))
            require(maximizing == 1, ("Gross extremizer count", p))
            if marked15 == 0:
                small_exceptions.append(p)
        else:
            require(15*gross < 4*p, ("strict slope", p))
            if gross == (4*p+4)//15:
                ternary_extra.append(p)
            if order == (p+4)//15:
                order_extra.append(p)
    require(small_exceptions == [11, 29, 41], "exceptional shortest axes")
    require(ternary_extra == [43], "additional ternary equalities")
    require(order_extra == [17, 19, 23, 31, 37, 43, 53, 67, 79, 127],
            "additional order equalities")
    num_types = sum(row[1] for row in rows)
    num_pairs = sum(n*(n-1)//2 for _, n, *_ in rows)
    require((len(rows), num_types, num_pairs) == (564, 50682, 3114181), "census totals")
    print("Finite certificate: %d primes, %d types, %d unordered pairs."
          % (len(rows), num_types, num_pairs))
    print("Exceptional shortest axes in the two sharp classes:", small_exceptions)
    print("Other Gross equalities:", ternary_extra)
    print("Other order equalities:", order_extra)
    if args.csv:
        with open(args.csv, "w", encoding="ascii", newline="") as stream:
            writer = csv.writer(stream, lineterminator="\n")
            writer.writerow(("p", "types", "H_Gross", "H_order", "maximizing_Gross_pairs",
                             "maximizing_Gross_pairs_with_common_minimum_15"))
            writer.writerows(rows)


if __name__ == "__main__":
    main()
