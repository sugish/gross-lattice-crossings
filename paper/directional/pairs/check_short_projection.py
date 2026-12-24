"""Finite checks of the short-arc projection lemma in poisson-moving-threshold.md.

Run python -B -O paper/directional/pairs/check_short_projection.py
Only integer arithmetic and the standard library are used. The checks
concern finite sign sets and residues, not the asymptotic estimates.
"""

from collections import Counter
from itertools import combinations, product
from math import comb, gcd, prod

PRIMES = (3, 5, 7, 11)


def check(ok, *details):
    if not ok:
        raise ArithmeticError(*details)


def project(rows, n, gap):
    """Bit i is sign +1 if set, -1 otherwise. Retain one original lift."""
    remaining = (1 << n) - 1
    lifts = {row: row for row in rows}
    ball = sum(comb(n, j) for j in range(gap))
    fiber_product = 1
    steps = []
    while remaining:
        pairs = (((x ^ y).bit_count(), x, y) for x, y in combinations(lifts, 2)
                 if (x ^ y).bit_count() >= gap)
        pair = min(pairs, default=None)
        if pair is None:
            block = remaining
            left, right = next(iter(lifts.values())), None
        else:
            _, x, y = pair
            block = x ^ y
            left, right = lifts[x], lifts[y]
        future = remaining ^ block
        check(block != 0 and not (block & ~remaining), "partition", rows, gap)
        if right is not None:
            check(not ((left ^ right) & future), "future signs", rows, gap)
            check((left ^ right) & block == block, "fresh signs", rows, gap)
        else:
            check(not future, "terminal block", rows, gap)
        steps.append((block, left, right))

        # Fixing one bit within each fiber must leave diameter below gap.
        split = block & -block if pair is not None else 0
        for x, y in combinations(lifts, 2):
            diff = x ^ y
            if not (diff & (future | split)):
                check(diff.bit_count() < gap, "diameter", rows, gap, block)
        count = Counter(row & future for row in lifts)
        f = max(count.values())
        check(f <= min(1 << block.bit_count(), 2 * ball), "fiber", rows, gap)
        if pair is None:
            check(f <= ball, "terminal fiber", rows, gap)
        fiber_product *= f
        lifts = {key & future: row for key, row in lifts.items()}
        remaining = future

    check(len(rows) <= fiber_product, "fiber product", rows, gap)
    check(len(steps) <= n // gap + 1, "list length", rows, gap)
    # Smallest integer s for which |rows| >= 2^(n-s). Check every cutoff
    # in the finite inequality underlying the large-block estimate.
    s = n - (len(rows).bit_length() - 1)
    sizes = [b.bit_count() for b, _, _ in steps]
    for cutoff in range(1, n + 1):
        large = [size for size in sizes if size >= cutoff]
        check(1 << sum(large) <= (1 << s) * (2 * ball)**len(large),
              "large blocks", rows, gap, cutoff)
    return tuple(steps)


def signs():
    tests, lists = 0, set()
    for n in range(1, 5):
        for mask in range(1, 1 << (1 << n)):
            rows = tuple(i for i in range(1 << n) if (mask >> i) & 1)
            for gap in range(1, n + 1):
                steps = project(rows, n, gap)
                if n == 3:
                    lists.add(steps)
                tests += 1
    return tests, lists


def residues(ps):
    """Represent nonzero coordinates modulo one on one common grid."""
    P = prod(ps)
    return product(*(range(P // p, P, P // p) for p in ps))


def crt():
    tests = 0
    for r in range(1, len(PRIMES) + 1):
        for ps in combinations(PRIMES, r):
            P = prod(ps)
            units = {i for i in range(P) if gcd(i, P) == 1}
            for coeff in product((-2, -1, 1, 2), repeat=r):
                counts = Counter(sum(a*x for a, x in zip(coeff, point)) % P
                                 for point in residues(ps))
                check(counts.keys() == units and max(counts.values()) == 1,
                      "unit grid", ps, coeff)
                tests += 1
    return tests


def arc_products(lists):
    """Fix each observed list first, then count all residue assignments.

    On the P-grid, an original arc has endpoints start and start + width.
    A difference is in [-width,width]. Test the product bound after
    multiplying by P per step and cancelling the totient factors.
    """
    ps = PRIMES[:3]
    P = prod(ps)
    values = [tuple(sum(x if row >> i & 1 else -x for i, x in enumerate(z)) % P
                    for row in range(1 << len(ps))) for z in residues(ps)]
    tests = 0
    for steps in lists:
        for start, width in ((0, 0), (-3, 6), (12, 17), (89, 23), (51, 49)):
            def valid(v):
                for _, left, right in steps:
                    if right is None:
                        if (v[left] - start) % P > width:
                            return False
                    elif (v[left] - v[right] + width) % P > 2 * width:
                        return False
                return True

            num = sum(valid(v) for v in values)
            bound = 1
            for block, _, right in steps:
                mod = prod(p for i, p in enumerate(ps) if block >> i & 1)
                bound *= P + (1 if right is None else 2) * width * mod
            check(num * P**len(steps) <= bound, "arc product", steps, start, width)
            tests += 1
    return tests


if __name__ == "__main__":
    total, witnesses = signs()
    print("Sign sets and distance thresholds:", total)
    print("CRT blocks and coefficient patterns:", crt())
    print("Witness lists and arc tests:", arc_products(witnesses))
    print("All finite checks passed.")
