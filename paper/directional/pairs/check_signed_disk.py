"""Compare closed-disk hits with the single-fiber decomposition, using integers.

Run python3 -B -O paper/directional/pairs/check_signed_disk.py

For each primitive input tuple use all four two-torsion translations.
The direct experiment uses first-sign-positive labels and enumerates lattice
translates. The section experiment fixes the first external sign, ranges over
all internal signs, and uses the horizontal arc in poisson-fiber-law.md §4.
The all-free case has just one fiber and needs its own reversal convention.
This is a finite check of the counts before any Haar or asymptotic estimate.
"""

from collections import Counter
from itertools import permutations, product
from math import gcd, lcm, perm


ORDERS = ((3, 4, 5), (4, 3), (5, 6), (3, 5), (4,), (3,))
# (s^2, beta, u^2) = (A/B, e/f, C/E), with u*s <= 1/2.
SHAPES = (
    (1, 1, 0, 1, 1, 9),
    (1, 1, 1, 2, 1, 4),
    (1, 1, -1, 2, 1, 4),
    (1, 1, 1, 3, 4, 25),
    (1, 4, 1, 3, 1, 9),
    (1, 9, -2, 5, 4, 9),
    (1, 16, 0, 1, 1, 64),
    (8, 7, 1, 2, 1, 8),
)


def require(ok, *context):
    if not ok:
        raise ArithmeticError(*context)


def primitive(n, d):
    return [(a*(d//n), b*(d//n)) for a, b in product(range(n), repeat=2)
            if gcd(a, b, n) == 1]


def disk_table(d, shape):
    """Translate (x/d,y/d) by integers in both directions. Test squared length."""
    A, B, e, f, C, E = shape
    require(2*abs(e) <= f and e*e*A*A + B*B*f*f >= A*A*f*f, "domain", shape)
    require(0 < 4*A*C <= B*E, "vertical cutoff", shape)
    bound = A*B*C*f*f*d*d
    table = {}
    for x, y in product(range(d), repeat=2):
        # Since us <= 1/2 only j=0,1 can pass. For either j the unsheared
        # x plus the shear lies between -1/2 and 3/2 before subtracting i.
        length = min(E * (A*A*(f*(x-i*d)+e*(y-j*d))**2 + B*B*f*f*(y-j*d)**2)
                     for i in range(-1, 3) for j in range(2))
        table[x, y] = length <= bound
    return table


def direct_labels(points, shift, d):
    """Group the globally normalized labels by the vertical orbit {v,-v}."""
    fibers = {}
    for tail in product((1, -1), repeat=len(points)-1):
        row = (1,) + tail
        x, y = ((t + sum(sign*p[i] for sign, p in zip(row, points))) % d
                for i, t in enumerate(shift))
        key = min(y, (-y) % d)
        fibers.setdefault(key, {})[row] = (x, y)
    return fibers


def sections(points, shift, d, counts):
    """Construct the labels independently, including the all-free exception."""
    free = [i for i, (_, y) in enumerate(points) if 2*y % d == 0]
    outside = [i for i in range(len(points)) if i not in free]
    if not outside:
        counts["all-free"] += 1
    elif 0 in free:
        counts["first-free"] += 1
    else:
        counts["first-external"] += 1
    fixed = outside[:1] or free[:1]
    inside = free if outside else free[1:]
    for tail in product((1, -1), repeat=max(0, len(outside)-1)):
        signs = [1]*len(points)
        for i, sign in zip(outside[1:], tail):
            signs[i] = sign
        # Every free ordinate equals its negative modulo one.
        v = (shift[1] + sum(sign*b for sign, (_, b) in zip(signs, points))) % d
        v = v if 2*v <= d else v-d
        require(not outside or 2*v % d != 0, "external torsion", points, signs)
        base = shift[0] + sum(signs[i]*points[i][0] for i in outside)
        xs = {}
        for body in product((1, -1), repeat=len(inside)):
            for i, sign in zip(inside, body):
                signs[i] = sign
            require(signs[fixed[0]] == 1, "pivot", signs)
            x = base + sum(signs[i]*points[i][0] for i in free)
            # Map back to the global representative only for comparison.
            label = tuple(signs[0]*s for s in signs)
            require(label not in xs, "duplicate", label)
            xs[label] = x
        yield v, xs


def arc_hits(xs, v, d, shape, counts):
    """Use squared half-width u^2/s^2 - (v/d)^2/s^4 on the horizontal circle."""
    A, B, e, f, C, E = shape
    remain = C*A*d*d - E*B*v*v
    if remain < 0:
        return set()
    # At us=1/2 and a half-integral ordinate there are two possible lifts.
    # The disk predicate takes their union, counting a label at most once.
    lifts = (v, -v) if 2*abs(v) == d else (v,)
    radius = B*f*f*remain
    full = 4*radius >= E*A*A*(f*d)**2
    result = set()
    for row, x in xs.items():
        passed = []
        for y in lifts:
            offset = (f*x + e*y) % (f*d)
            dist = min(offset, f*d-offset)
            test = E*A*A*dist*dist
            passed.append(full or test <= radius)
            if test == radius:
                counts["circle-edge" if remain else "zero-width"] += 1
        if len(lifts) == 2 and passed[0] != passed[1]:
            counts["one-of-two-lifts"] += 1
        if any(passed):
            result.add(row)
    if full:
        counts["full"] += 1
    elif 0 < len(result) < len(xs) and remain > 0 and e != 0:
        counts["split-by-partial-arc"] += 1
    return result


def check(orders, counts):
    require(all(gcd(i, j) == 1 for i, j in permutations(orders, 2)), orders)
    d = lcm(2, *orders)
    m = 2**(len(orders)-1)
    tables = [(s, disk_table(d, s)) for s in SHAPES]
    for points in product(*(primitive(n, d) for n in orders)):
        for shift in product((0, d//2), repeat=2):
            rows = direct_labels(points, shift, d)
            blocks = list(sections(points, shift, d, counts))
            require(len(rows) == len(blocks) and sum(map(len, rows.values())) == m,
                    "fiber sizes", orders, points, shift)
            require({v: set(group) for v, group in rows.items()} ==
                    {abs(v): set(xs) for v, xs in blocks}, "all labels", points, shift)
            for shape, table in tables:
                direct = {v: {row for row, xy in group.items() if table[xy]}
                          for v, group in rows.items()}
                split = {abs(v): arc_hits(xs, v, d, shape, counts) for v, xs in blocks}
                require(direct == split, "disk", orders, points, shift, shape, direct, split)
                hits = [label for group in direct.values() for label in group]
                keys = {label: v for v, group in direct.items() for label in group}
                for r in range(1, m+2):
                    # Direct ordered distinct tuples, filtered AFTER checking the disk.
                    same = sum(len({keys[row] for row in tup}) == 1
                               for tup in permutations(hits, r))
                    via_sections = sum(perm(len(group), r) for group in split.values())
                    whole = perm(len(hits), r)
                    require(same == via_sections <= whole, "moment", orders, points, r)
                    if r == 2 and same < whole:
                        counts["two-fiber-pairs"] += 1
                    if r == 3 and same > 0:
                        counts["same-fiber-triples"] += 1
                    counts["moment-tests"] += 1
                counts["experiments"] += 1


if __name__ == "__main__":
    counts = Counter()
    for orders in ORDERS:
        check(orders, counts)
    for event in ("first-free", "first-external", "all-free", "circle-edge", "zero-width",
                  "one-of-two-lifts", "full", "split-by-partial-arc", "two-fiber-pairs",
                  "same-fiber-triples"):
        require(counts[event] > 0, "missing coverage", event)
    print(" ".join(f"{key}={value}" for key, value in sorted(counts.items())))
