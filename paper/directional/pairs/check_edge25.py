"""Check the finite steps of the edge below the atom at 25.

Run python -B -O paper/directional/pairs/check_edge25.py with Python 3.10+.
No generated parameter file is needed. The small-prime census reuses the
type certificate and the lead reconstruction from check_ratio_small.py.

For p >= 4096 the starting point is the single-axis classification of
../spectrum/correction.md, Section 3, in particular its exclusion of
extra blocks from pairs. We enumerate all ordinary blocks directly.
The reduced projection has Gram polynomial F(i,j) = b*i^2-w*i*j+a*j^2.
The lifted norm is (4*p*F(i,j) + (L(i,j)+d*z)^2)/d with d=4*a*b-w*w.
See ratio-auxiliary.md and ratio-exception.md for the notation.

At a fixed layer m record the unsigned residues of L(i,j)+d*z
that have primitive lifts. The modulus is d for m != 4 and 2*d
for m = 4, so nonprimitive projections are included. The first
lexicographic difference (m,t) gives the first excess. Indeed we
check t^2 < 4*p, making higher layers more expensive. Below p, two
absolute labels < p giving the same norm agree by the half-factors
argument. Thus a norm at the chosen residue cannot occur in the
other profile, and all earlier primitive shells match. The checker
verifies seven layers suffice in each direction.

The proof for common planes at large primes is separate. The last test
here computes actual primitive shells on both sides of the equality
family using adjugate matrices and inverse-Gram coordinate bounds.
"""

import csv
import gzip
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, groupby, product
from math import gcd, isqrt

from check_ratio_small import leads, load_checker


def require(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def prime(p):
    return p >= 2 and all(p % j for j in range(2, isqrt(p)+1))


def small_primes():
    checker = load_checker()
    primes, winners = [], []
    pairs = below = types = 0
    with gzip.open(checker.INPUT, "rt", encoding="ascii", newline="") as source:
        for p, data in groupby(csv.DictReader(source), key=lambda row: int(row["p"])):
            primes.append(p)
            rows = list(data)
            types += len(rows)
            for prefix, i, j, h, k, ratio in leads(checker, p, rows):
                pairs += 1
                if ratio < 25:
                    below += 1
                    value = (p+864)*(25-ratio)
                    require(value >= 714, "small-prime gap", p, i, j, ratio)
                    if value == 714:
                        require(prefix == (() if p == 683 else (119,)), p, prefix)
                        require(sorted((119*h, 119*k)) == [20*p+144, 24*p+59**2], p, h, k)
                        winners.append((p, i, j))
    require(primes == [p for p in range(2, 4096) if prime(p)], "primes")
    require((types, pairs, below) == (50682, 5544, 4751), types, pairs, below)
    require(winners == [(683, 32, 34), (1873, 46, 47), (2111, 77, 78),
                        (3301, 52, 53), (3539, 70, 71)], winners)
    require([p for p, _, _ in winners] == [p for p in primes if p % 119 == 88],
            "progression")
    print("p < 4096: primes types pairs below")
    print(len(primes), types, pairs, below)
    print("equality (p, type, type):", winners)


def models(a, b, w, d):
    """Full isometry orbits on labels, one representative per orbit."""
    def F(i, j):
        return b*i*i - w*i*j + a*j*j

    # Completing squares gives d*i^2 <= 4*a*F, d*j^2 <= 4*b*F.
    xmax, ymax = isqrt(28*a//d), isqrt(28*b//d)
    vectors = defaultdict(list)
    for i, j in product(range(-xmax, xmax+1), range(-ymax, ymax+1)):
        m = F(i, j)
        if 1 <= m <= 7:
            vectors[m].append((i, j))
    group = [(i, j, k, l) for (i, j), (k, l) in product(vectors[b], vectors[a])
             if abs(i*l-j*k) == 1 and F(i+k, j+l) == a+b-w]
    require((1, 0, 0, 1) in group, "identity", a, b, w)

    # Enumerate both original residues, with no kernel parametrization.
    labels = set()
    for v, u in product(range(d), repeat=2):
        r = -F(v, u) % d
        if gcd(r, d) == 1:
            labels.add((r, (w*u-2*b*v) % d, (w*v-2*a*u) % d))

    for r, x, y in labels:
        orbit = {(r, (i*x+j*y) % d, (k*x+l*y) % d) for i, j, k, l in group}
        require(orbit <= labels, "orbit", d, r, x, y)
        if (r, x, y) != min(orbit):
            continue
        moves = set()
        for m, vecs in vectors.items():
            # For m <= 7 the only possible nontrivial content is 2 at m=4.
            period = 2 if m == 4 else 1
            for i, j in vecs:
                require(period % gcd(i, j) == 0, "period", m, i, j)
                for z in range(period):
                    if gcd(i, j, z) == 1:
                        t = (x*i+y*j+d*z) % (d*period)
                        moves.add((m, min(t, d*period-t)))
        yield r, (a, b, w, x, y), frozenset(moves)


def axis_rows():
    rows = defaultdict(list)
    blocks = 0
    for a in range(1, 8):
        for b in range(a, 8):
            for w in range(a+1):
                d = 4*a*b-w*w
                if d <= 24*a and gcd(a, b, w) == 1:
                    blocks += 1
                    for r, label, moves in models(a, b, w, d):
                        rows[d, r].append((label, moves))
    require(blocks == 59 and sum(map(len, rows.values())) == 851, "models")
    return rows


def single_axis():
    counts = Counter()
    approaching = defaultdict(list)
    exact = []
    P = 4096
    for (d, r), entries in axis_rows().items():
        for (A, X), (B, Y) in combinations(sorted(entries), 2):
            require(X-Y and Y-X, "seven layers", d, r, A, B)
            (m, t), (n, s) = sorted((min(X-Y), min(Y-X)))
            for j, u in ((m, t), (n, s)):
                require(u*u < 4*P and 4*P*j+u*u < P*d and (4*r*j+u*u) % d == 0,
                        "first lead", d, r, j, u)
            # The two delays multiplied by d are g*p+b and h*p+c.
            g, b = 24*m-d, 6*t*t
            h, c = 24*n-d, 6*s*s
            require(0 <= g <= h and 0 < g*P+b < h*P+c, "ordering", d, r)
            slope, term = 25*g-h, 25*b-c
            diff = slope*P+term
            require(slope >= 0 and (slope == 0 or diff > 0), "gap", d, r)
            if diff <= 0:
                counts["above" if diff < 0 else "equal"] += 1
                continue

            # Exact expansion of (p+864)*(25*(g*p+b)-(h*p+c))-714*(g*p+b)
            # in p-P. A nonzero constant coefficient gives strict inequality.
            coefficients = (slope, (P+864)*slope+diff-714*g,
                            (P+864)*diff-714*(g*P+b))
            require(min(coefficients) >= 0, "edge bound", d, r, coefficients)
            if coefficients[-1] == 0:
                require(coefficients == (0, 0, 0), "isolated equality")
                exact.append((d, r, m, t, n, s))
            if slope == 0 and g > 0:
                require(g == 1, "slope one", d, r)
                approaching[d].append(term)
                counts["approach"] += 1
            else:
                counts["other"] += 1

    require(counts == {"above": 2, "equal": 49, "approach": 170, "other": 176},
            "paired models", counts)
    require(exact == [(119, 88, 5, 12, 6, 59)], "equality", exact)
    minima = {d: min(values) for d, values in sorted(approaching.items())}
    require(minima == {23: 966, 47: 846, 71: 3834, 95: 8550, 119: 714, 143: 6006},
            "limiting gaps", minima)
    print("p >= 4096: 59 blocks, 851 model classes, 397 pairs across residues")
    print("single-axis gaps approaching 25: 170 pairs, minima by d", minima)
    print("equality (d, p mod d, m, t, n, s):", exact)


def shells(p, a, w, cap):
    """M has rows (2a,w,12), (w,12,0), (12,0,2c). Use G = adj(M)."""
    c, rem = divmod(p+864, 119)
    require(not rem and 24*a-w*w == 119 and 119*c-864 == p, "matrix", p, a, w)

    def span(h):
        # G^{-1}=M/(2p) has diagonal entries a/p, 6/p, c/p.
        hi = isqrt(h*cap//p)
        return range(-hi, hi+1)

    counts = Counter()
    for x, y, z in product(span(a), span(6), span(c)):
        if gcd(x, y, z) != 1:
            continue
        n = (24*c*x*x + (4*a*c-144)*y*y + 119*z*z
             - 4*w*c*x*y - 288*x*z + 24*w*y*z)
        if n <= cap:
            require(n > 0, "positivity", p, n)
            counts[n] += 1
    require(counts and set(counts.values()) == {2}, "signed shells", p, counts)
    return counts


def family():
    print("p h_X h_Y common non-axis shell")
    for p in (683, 1873, 2111, 3301, 3539, 4253, 4729, 4967, 5443):
        require(prime(p) and p % 119 == 88, "sample prime", p)
        h, k, tie = (20*p+144)//119, (24*p+59**2)//119, (24*p+25**2)//119
        X, Y = shells(p, 5, 1, k), shells(p, 6, 5, k)
        require((min(X-Y), min(Y-X)) == (h, k) and 0 < 6*h-p < 6*k-p,
                "first leads", p, X, Y)
        require(set(X & Y) == {119, tie} and h < tie < k, "tie", p, X, Y)
        require((p+864)*(25-Fraction(6*k-p, 6*h-p)) == 714, "family gap", p)
        print(p, h, k, tie)


if __name__ == "__main__":
    small_primes()
    single_axis()
    family()
