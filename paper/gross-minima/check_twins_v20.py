"""Finite exact tests for complementary congruence lattices of a binary block.

Run from the repository root:
    python paper/gross-minima/check_twins_v20.py

For R=4,...,11 test every primitive C=[[a,u],[u,b]] with positive even
diagonal, signed odd u, max(a,b)+|u| <= 2R and 2D >= R^2, D=ab-u^2.
The boxes have U=1,...,6. Each (R,C) is a test, including repeated C
at different scales. All counts use ordered pairs and signed vectors.
Only integer arithmetic is used; these are finite regression checks.
"""

from collections import Counter, defaultdict
from itertools import product
from math import gcd, isqrt, lcm


def check(condition, *details):
    if not condition:
        raise ArithmeticError(details)


def blocks(R):
    for a, b in product(range(2, 2 * R, 2), repeat=2):
        for v in range(1, 2 * R - max(a, b) + 1, 2):
            if gcd(a, b, v) == 1 and 2 * (a * b - v * v) >= R * R:
                yield a, b, v
                yield a, b, -v


def box(U):
    return product(range(-U, U + 1), repeat=2)


def adj(C, z):
    a, b, u = C
    x, y = z
    return b * x - u * y, a * y - u * x


def member(C, t, z):
    x, y = adj(C, z)
    return x % t == y % t == 0


def twin(C, t, z):
    x, y = adj(C, z)
    check(x % t == y % t == 0, "nonintegral image", C, t, z)
    return -y // t, x // t


def norm(z):
    return max(abs(z[0]), abs(z[1]))


def check_map(R, C, D, t):
    """Check linear maps on full generating sets in both directions.

    Every vector in the lattice is a residue representative plus a
    combination of t*e_1 and t*e_2. Running over all t|D checks both
    inclusions. The composition is -I, so the inverse has a minus sign.
    """
    a, b, u = C
    reps = [(x, y) for x, y in product(range(t), repeat=2)
            if (b * x - u * y) % t == 0 and (a * y - u * x) % t == 0]
    check(len(reps) == t, "index", C, t, len(reps))
    s = D // t
    for z in reps + [(t, 0), (0, t)]:
        w = twin(C, t, z)
        check(t * norm(w) <= 2 * R * norm(z) and s * norm(z) <= 2 * R * norm(w),
              "two-sided lengths", R, C, t, z, w)
        check(member(C, s, w), "target lattice", C, t, z)
        check(twin(C, s, w) == (-z[0], -z[1]), "composition", C, t, z)


def stats(C, t, max_U):
    # We find an actual nonzero point of length <= floor(sqrt(t)).
    # After observing such a point the box contains every shorter one.
    bound = max(isqrt(t), 2 * max_U)
    lengths = Counter(norm(z) for z in box(bound)
                      if z != (0, 0) and member(C, t, z))
    check(lengths and min(lengths) <= isqrt(t), "minimum", C, t)
    lam = min(lengths)
    counts = {}
    for U in range(1, max_U + 1):
        count = sum(n for k, n in lengths.items() if k <= 2 * U)
        # Determinants against a shortest vector are multiples of t
        # of magnitude <= 4U*lam. The central line excludes zero.
        A, B = 4 * U // lam, 4 * U * lam // t
        check(count <= A + 2 * B * (1 + A), "line count", C, t, U)
        check(count * t * lam <= 4 * U * t + 48 * U**2 * lam, "point bound", C, t, U)
        counts[U] = count
    return lam, counts


def check_complements(R, C, D, data, max_U):
    for r, (lr, nr) in data.items():
        s = D // r
        if r > s:
            continue
        ls, ns = data[s]
        check(s * lr <= 2 * R * ls and r * ls <= 2 * R * lr,
              "two-sided minimum", R, C, r, s, lr, ls)
        check(R * lr <= 4 * r * ls, "scaled lower bound", R, C, r)
        for U in range(1, max_U + 1):
            check(ns[U] * R**2 * lr <= 16 * U * r * R + 96 * U**2 * r * lr,
                  "complement count", R, C, r, U)
            check(nr[U] * r * lr <= 4 * U * r + 48 * U**2 * lr,
                  "small-divisor count", R, C, r, U)


def collisions(C, D, data, U):
    """Count Q(v)=Q(w) mod D directly, before checking any divisor split."""
    a, b, u = C

    def q(z):
        x, y = z
        return b * x * x - 2 * u * x * y + a * y * y

    buckets = defaultdict(list)
    for z in box(U):
        buckets[q(z) % D].append(z)
    pairs = forced = 0
    witness = None
    for bucket in buckets.values():
        for v, w in product(bucket, repeat=2):
            if v == w or v == (-w[0], -w[1]):
                continue
            pairs += 1
            diff = v[0] - w[0], v[1] - w[1]
            plus = v[0] + w[0], v[1] + w[1]
            # The two vectors recover v,w uniquely. A prime power may
            # have to split between them, even when no coprime split works.
            r = gcd(D, *adj(C, diff))
            other = gcd(D, *adj(C, plus))
            check(other % (D // r) == 0, "no divisor split", C, D, U, v, w)
            if lcm(r, other) != D:
                forced += 1
                if witness is None and v != (0, 0) and w != (0, 0) and q(v) != q(w):
                    witness = C, D, U, v, w, q(v), q(w), r, D // r
    upper = sum(data[r][1][U] * data[D // r][1][U] for r in data)
    check(pairs <= upper, "collision count", C, D, U, pairs, upper)
    return pairs, forced, witness


def main():
    max_U = 6
    total = Counter()
    witness = None
    for R in range(4, 12):
        for C in blocks(R):
            a, b, u = C
            D = a * b - u * u
            data = {}
            for t in range(1, D + 1):
                if D % t == 0:
                    check_map(R, C, D, t)
                    data[t] = stats(C, t, max_U)
            check_complements(R, C, D, data, max_U)
            total["blocks"] += 1
            total["divisors"] += len(data)
            total["nonsquarefree"] += any(gcd(t, D // t) > 1 for t in data)
            for U in range(1, max_U + 1):
                count, forced, sample = collisions(C, D, data, U)
                total["boxes"] += 1
                total["pairs"] += count
                total["forced"] += forced
                if witness is None and sample:
                    witness = (R, *sample)
    check(witness is not None, "missing noncoprime split")
    print("R=4..11, U=1..6, all checks passed")
    print(" ".join(f"{key}={value}" for key, value in total.items()))
    print("forced split (R,C,D,U,v,w,Q(v),Q(w),r,s):", witness)


if __name__ == "__main__":
    main()
