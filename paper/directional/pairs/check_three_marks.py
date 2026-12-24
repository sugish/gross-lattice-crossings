"""Finite comparisons of two mark rules on the Gross lattices at p = 59.

Run: python -B -O paper/directional/pairs/check_three_marks.py
Uses Python 3.9+ and integer or rational arithmetic throughout.

The forms in examples/orders.json, rows 5 and 6 at 59, are the two
Clifford orders of paper/family.tex. Work in the supplied Gross basis.
A squared radius R2 here means R2 / 118^(2/3) after volume normalization.
This is an exact check at fixed radii and fixed shapes. It does not show
that one fixed index per shape reproduces any asymptotic law.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from json import loads
from math import isqrt, prod
from pathlib import Path


def check(actual, expected):
    if actual != expected:
        raise ArithmeticError(f"expected {expected}, got {actual}")


def lattice(row):
    source = Path(__file__).resolve().parents[3] / "examples" / "orders.json"
    form = loads(source.read_text(encoding="utf-8"))["59"][row - 1]
    check(form, {5: [1, 4, 4, 1, 0, 1], 6: [1, 4, 5, 4, 0, 1]}[row])
    _, _, k, a, _, _ = form
    # Positive leading minors 2, 15, 118. G = adj(M).
    mat = ((2, 1, 0), (1, 8, a), (0, a, 2*k))
    gram = ((16*k-a*a, -2*k, a), (-2*k, 4*k, -2*a), (a, -2*a, 15))
    for i, j in product(range(3), repeat=2):
        check(sum(mat[i][v]*gram[v][j] for v in range(3)), 118 * (i == j))
    return mat, gram


def residues(row, den, radius2):
    """Enumerate every integral lift in the closed ellipsoid, then deduplicate."""
    mat, g = lattice(row)
    scale = radius2 * den**2
    # If w^T G w <= scale, then w_i^2 <= scale (G^-1)_ii.
    widths = [isqrt(scale * mat[i][i] // 118) for i in range(3)]
    bound = int(scale)
    hit = set()
    lifts = border = 0
    for x, y, z in product(*(range(-b, b+1) for b in widths)):
        norm = (g[0][0]*x*x + g[1][1]*y*y + g[2][2]*z*z
                + 2*(g[0][1]*x*y + g[0][2]*x*z + g[1][2]*y*z))
        if norm <= bound:
            lifts += 1
            border += norm == scale
            hit.add((x % den, y % den, z % den))
    return hit, border, lifts - len(hit)


def completed_square(row, den, radius2):
    """Independent sphere enumeration using t = 2y-x and the form identity
    15 Q = 885 x^2 + 59 t^2 + (15z-a t)^2. Equality is allowed.
    """
    a = {5: 1, 6: 4}[row]
    limit = int(15 * den**2 * radius2)
    xmax = isqrt(limit // 885)
    hit = set()
    for x in range(-xmax, xmax+1):
        remaining = limit - 885*x*x
        tmax = isqrt(remaining // 59)
        for t in range(-tmax, tmax+1):
            if (t+x) % 2:
                continue
            d = isqrt(remaining - 59*t*t)
            for z in range(-((d-a*t)//15), (a*t+d)//15+1):
                hit.add((x % den, ((t+x)//2) % den, z % den))
    return hit


def point(q, digit):
    """The little-endian base-q digits of digit+1 omit just the zero point."""
    upper, x = divmod(digit+1, q)
    z, y = divmod(upper, q)
    return x, y, z


def mixed(index, primes):
    """First prime varies fastest. The index is periodic modulo prod(q^3-1)."""
    marks = []
    for q in primes:
        index, digit = divmod(index, q**3-1)
        marks.append(point(q, digit))
    return marks


def signed(rows, primes, den):
    for signs in product((1, -1), repeat=len(rows)):
        coeff = [s * (den//q) for s, q in zip(signs, primes)]
        yield tuple(sum(a*b for a, b in zip(coeff, coord)) for coord in zip(*rows))


def axial(primes, den, hit):
    # 15 Q >= 885 x^2 + 59 (2y-x)^2. For Q <= 15 this forces
    # x = y = 0, and the two shortest vectors are +/- (0,0,1).
    rows = [(0, 0, 1)] * len(primes)
    accepted = []
    for v in signed(rows, primes, den):
        residue = tuple(x % den for x in v)
        membership = residue in hit
        check(membership, tuple(-x % den for x in v) in hit)
        accepted.append(membership)
    check(sum(accepted) % 2, 0)
    return sum(accepted) // 2


def cycle(primes, den, hit):
    """Explicitly count all 2^m signs at every mixed-radix index.

    Cache the lower digits' signed sums. The outer and inner loops correspond
    to index = last_digit * block + lower_index. A sign vector and its
    negative represent one label, so divide the number of hits by two.
    """
    block = prod(q**3-1 for q in primes[:-1])
    prefix = [list(signed(mixed(i, primes[:-1]), primes[:-1], den))
              for i in range(block)]
    q = primes[-1]
    hist = Counter()
    for last_digit in range(q**3-1):
        x, y, z = (v * (den//q) for v in point(q, last_digit))
        for choices in prefix:
            count = 0
            for a, b, c in choices:
                count += ((a+x) % den, (b+y) % den, (c+z) % den) in hit
                count += ((a-x) % den, (b-y) % den, (c-z) % den) in hit
            check(count % 2, 0)
            hist[count//2] += 1
    return hist


def independent(primes, den, hit):
    """Uniform product of *all* nonzero vectors, including opposite points.

    For the all-plus residue w, each other sign sum is b*w mod den,
    where b mod q equals that sign. Requiring b = 1 at the first prime
    chooses one representative per reversal pair. Each b is its own inverse.
    Accumulate hits backwards, then visit the entire ordered product without
    identifying marks by automorphisms or collapsing repeated scores.
    """
    signs = [b for b in range(den) if b % primes[0] == 1
             and all(b % q in (1, q-1) for q in primes)]
    check(len(signs), 2**(len(primes)-1))
    scores = Counter()
    for x, y, z in hit:
        for b in signs:
            scores[b*x % den, b*y % den, b*z % den] += 1

    def grid(q):
        vectors = set(product(range(q), repeat=3)) - {(0, 0, 0)}
        check({point(q, i) for i in range(q**3-1)}, vectors)
        return [(x * (den//q), y * (den//q), z * (den//q)) for x, y, z in vectors]

    hist = Counter()
    for marks in product(*(grid(q) for q in primes)):
        residue = tuple(sum(col) % den for col in zip(*marks))
        hist[scores[residue]] += 1
    return hist


def factorial_means(hist, labels):
    total = sum(hist.values())
    ans = []
    for r in range(1, labels+1):
        moment = sum(freq * prod(y-i for i in range(r)) for y, freq in hist.items())
        ans.append(Fraction(moment, total))
    return tuple(ans)


def run(row, primes, radius2, expected_axis, expected_counts):
    den = prod(primes)
    labels = 2**(len(primes)-1)
    period = prod(q**3-1 for q in primes)
    check(mixed(period, primes), mixed(0, primes))
    hit, boundary, duplicate = residues(row, den, radius2)
    other = completed_square(row, den, radius2)
    check(len(hit ^ other), 0)
    short = axial(primes, den, hit)
    check(short, expected_axis)
    law = cycle(primes, den, hit)
    reference = independent(primes, den, other)
    check(sum(law.values()), period)
    check(sum(reference.values()), period)
    check(law, reference)
    means = factorial_means(law, labels)
    check(means, factorial_means(reference, labels))
    axis_means = factorial_means({short: 1}, labels)
    if means == axis_means:
        raise ArithmeticError("expected the axial rule to differ in this example")
    counts = tuple(law[y] for y in range(labels+1))
    check(counts, expected_counts)
    print(f"p=59 type={row} q={primes} R2={radius2} N={period} boundary={boundary} "
          f"extra_lifts={duplicate} hits_hist={counts}")
    print("  axis Y={} factorials={}   cycle=independent factorials={}".format(
        short, ",".join(map(str, axis_means)), ",".join(map(str, means))))
    return boundary, duplicate


def main():
    # Each pair of histograms lists the expected counts at Y = 0,...,M
    # for types 5 and 6, respectively. At 64/15 both 7/15 and -8/15
    # on the shortest axis are lifts of the same point inside the ball.
    cases = (
        ((3, 5), Fraction(4, 15), 1, (3204, 20, 0), (3200, 24, 0)),
        ((3, 5), Fraction(49, 15), 2, (1952, 1188, 84), (1948, 1196, 80)),
        ((3, 5), Fraction(64, 15), 2, (1424, 1612, 188), (1424, 1616, 184)),
        ((3, 5, 7), Fraction(1681, 735), 4,
         (648368, 370672, 79360, 3984, 224), (648464, 370648, 79192, 4024, 280)),
    )
    for primes, radius2, axis, left, right in cases:
        for row, expected in ((5, left), (6, right)):
            border, duplicates = run(row, primes, radius2, axis, expected)
            check(border > 0, True)
            check(duplicates, 8 if radius2 == Fraction(64, 15) else 0)
    print("OK: exact finite checks only.")


if __name__ == "__main__":
    main()
