"""Check 23 B(p) <= 8p + 121 and the finer cases mod 23 for p < 4096.

Run with Python 3.9+ (standard library only). Use --by-prime for a CSV on
stdout with one maximizing ordered pair, both first differences, the
Legendre symbol (p/23), and the correction t for inert primes p > 7.

The sole input is the certified list of representatives described in
../recognition/independent-audit/enumeration.md, section "Every pair in
characteristics below 4096". We use its type coverage, not its shell lists
or pair comparisons. Each M yields a Gross lattice with Gram matrix adj(M).
"""

import argparse
import csv
import gzip
import hashlib
import sys
from itertools import combinations, groupby, product
from math import gcd, isqrt
from pathlib import Path


INPUT = (Path(__file__).resolve().parents[1] / "recognition" / "independent-audit"
         / "results" / "type-signatures.csv.gz")
SHA256 = "845472a25ce6c1cb03d2184032188e650feb8e7dae55dbb82405388e27c55095"
FIELDS = ("m11", "m22", "m33", "m12", "m13", "m23")


def primitive_support(p, matrix, cap):
    """Return the bitset of primitive norms 1..cap, checking multiplicities."""
    a, b, c, d, e, f = matrix
    det = a*b*c + 2*d*e*f - a*f*f - b*e*e - c*d*d
    if (a | b | c) % 2 or a <= 0 or a*b <= d*d or det != 2*p:
        raise ValueError(f"p={p}: invalid even positive definite matrix {matrix}")
    # For G = adj(M), Cauchy-Schwarz gives v_i^2 <= G[v] (G^-1)_ii.
    # G^-1 = M/(2p), so this coordinate box includes the entire ellipsoid.
    radii = [isqrt(cap*m // det) for m in (a, b, c)]
    xx, yy, zz = b*c - f*f, a*c - e*e, a*b - d*d
    xy, xz, yz = 2*(e*f - c*d), 2*(d*f - b*e), 2*(d*e - a*f)
    bits = 0
    for x, y, z in product(*(range(-r, r+1) for r in radii)):
        if (x, y, z) <= (0, 0, 0) or gcd(x, y, z) != 1:
            continue
        n = x*(xx*x + xy*y + xz*z) + y*(yy*y + yz*z) + zz*z*z
        if n > cap:
            continue
        if n <= 0 or bits & (1 << n):
            raise ValueError(f"p={p}: unexpected primitive shell {n} for {matrix}")
        # Exactly one of v and -v was visited. Thus a set bit means two
        # signed primitive representations, and an unset bit means zero.
        bits |= 1 << n
    return bits


def check_prime(p, rows):
    # Above p a shell can contain several sign pairs. Truncating at p
    # changes the cutoff only at 2, 3, 5 and 7, all single-type primes.
    cap = min(p, (8*p + 121) // 23)
    profiles = []
    for expected, row in enumerate(rows, 1):
        if int(row["type_id"]) != expected:
            raise ValueError(f"p={p}: missing or repeated type ID {expected}")
        matrix = tuple(int(row[k]) for k in FIELDS)
        profiles.append(primitive_support(p, matrix, cap))
    maximum = ways = pairs = 0
    witness = ("", "", "", "")
    for (i, left), (j, right) in combinations(enumerate(profiles, 1), 2):
        pairs += 1
        for s, t, mask, reverse in ((i, j, left & ~right, right & ~left),
                                    (j, i, right & ~left, left & ~right)):
            if not mask:
                raise ValueError(f"p={p}: no positive difference for {s}>{t} by {cap}")
            first = (mask & -mask).bit_length() - 1
            if first > maximum:
                maximum = first
                ways = 0
                witness = (s, t, first, (reverse & -reverse).bit_length() - 1)
            if first == maximum:
                ways += 1
    if 2*pairs != len(profiles)*(len(profiles)-1) or 23*maximum > 8*p + 121:
        raise ValueError(f"p={p}: pair count or bound failed")
    # When there are two or more types, both directions were witnessed,
    # so every profile is nonempty and its lowest bit is the true minimum.
    axis = [i for i, bits in enumerate(profiles, 1) if bits & -bits == 1 << 23]
    if len(axis) == 2 and sorted(witness[:2]) != axis:
        raise ValueError(f"p={p}: unexpected maximizing pair for the two minima 23")
    return len(profiles), 2*pairs, maximum, ways, witness, len(axis)


def check_case(p, bound):
    symbol = {0: 0, 1: 1, 22: -1}[pow(p, 11, 23)]
    t = ""
    if p <= 7 or p in (23, 29):
        expected = {23: 8, 29: 11}.get(p, 0)
        if bound != expected:
            raise ValueError(f"p={p}: expected B={expected}, got {bound}")
    elif symbol == -1:
        roots = [u for u in range(1, 12) if (8*p + u*u) % 23 == 0]
        if len(roots) != 1 or 23*bound != 8*p + roots[0]**2:
            raise ValueError(f"p={p}: B={bound} fails the inert formula")
        t = roots[0]
    elif symbol != 1 or 23*bound >= 8*p:
        raise ValueError(f"p={p}: B={bound} fails the strict split bound")
    return symbol, t


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--by-prime", action="store_true", help="write CSV to stdout")
    args = parser.parse_args()
    if hashlib.sha256(INPUT.read_bytes()).hexdigest() != SHA256:
        raise ValueError("Unexpected type certificate. Check the recognition audit input.")
    primes = [p for p in range(2, 4096) if all(p % d for d in range(2, isqrt(p)+1))]
    types = ordered = 0
    seen, single, tight, equality = [], [], [], []
    inert = split = two_axes = 0
    ties = {}
    if args.by_prime:
        writer = csv.writer(sys.stdout, lineterminator="\n")
        writer.writerow(("p", "types", "ordered_pairs", "B", "maximizers",
                         "left_id", "right_id", "first_positive", "first_negative",
                         "legendre_p_23", "t", "types_with_minimum_23"))
    with gzip.open(INPUT, "rt", encoding="ascii", newline="") as stream:
        for p, rows in groupby(csv.DictReader(stream), key=lambda r: int(r["p"])):
            count, pairs, bound, ways, witness, axes = check_prime(p, rows)
            symbol, t = check_case(p, bound)
            if p > 7 and symbol == -1:
                inert += 1
                two_axes += axes == 2
                if ways != 1:
                    ties[p] = ways
            if p > 7 and symbol == 1:
                split += 1
            seen.append(p)
            types += count
            ordered += pairs
            if count == 1:
                single.append(p)
            if bound == (8*p + 121) // 23:
                tight.append(p)
                if ways != 1:
                    raise ValueError(f"p={p}: {ways} maximizers at the rounded bound")
                correction = 49 if p % 23 == 5 else 4
                if 23*witness[3] != 4*p + correction:
                    raise ValueError(f"p={p}: unexpected reverse difference {witness[3]}")
            if 23*bound == 8*p + 121:
                equality.append(p)
            if args.by_prime:
                writer.writerow((p, count, pairs, bound, ways, *witness, symbol, t, axes))
    if seen != primes or (len(seen), types, ordered) != (564, 50682, 6228362):
        raise ValueError(f"Incomplete coverage: {len(seen)} primes, {types} types, {ordered} directions")
    if tight != [p for p in primes if p > 5 and p % 23 in (5, 22)]:
        raise ValueError(f"Unexpected primes attaining the rounded bound: {tight}")
    if equality != [p for p in primes if p > 5 and p % 23 == 5]:
        raise ValueError(f"Unexpected primes attaining exact equality: {equality}")
    out = sys.stderr if args.by_prime else sys.stdout
    print(f"PASS: {len(seen)} primes, {types} types, {ordered} ordered pairs", file=out)
    print(f"Single-type primes (B=0): {single}", file=out)
    print(f"p > 7, (p/23) = -1: {inert} primes, 23 B = 8p + t^2 with 1 <= t <= 11",
          file=out)
    print(f"  Both maximizing types have minimum 23 at {two_axes} primes. "
          f"Nonunique inert maximizers (p: count): {ties}", file=out)
    print(f"p > 7, (p/23) = +1: {split} primes, {split-1} with 23 B < 8p, "
          "one exception B(29) = 11", file=out)
    print("B(23) = 8", file=out)
    print(f"B = floor((8p+121)/23): {len(tight)} primes, exactly p > 5 with "
          "p = 5 or 22 mod 23, each with one maximizing direction", file=out)
    print(f"23 B = 8p+121: {len(equality)} primes, exactly p > 5 with p = 5 mod 23",
          file=out)


if __name__ == "__main__":
    main()
