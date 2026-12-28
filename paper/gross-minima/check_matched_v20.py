"""Exact regression checks for equal-minors-v20.md, Sections 1 and 3.

From the repository root run
    python -B -S paper/gross-minima/check_matched_v20.py

For each odd prime power d <= 149 and every unit c modulo d, compare
the subgroup cover of x^2 = c*y^2 with direct evaluation on all d^2
residue pairs. Count a point in the union only once, tracking overlaps
separately. Then check one exceptional four-coordinate collision.
The finite checks do not establish an asymptotic error estimate.
"""

from collections import Counter
from math import gcd, isqrt


def check(ok, *witness):
    if not ok:
        raise AssertionError(witness)


def subgroups(q, l, c):
    """Each triple gives the step in y, slope and modulus for x, then index."""
    t = q ** ((l + 1) // 2)
    yield (t, 0, t), t*t
    for k in range((l + 1) // 2):
        f = q ** (l - 2*k)
        roots = [r for r in range(f) if (r*r - c) % f == 0]
        check(len(roots) <= 2, q, l, k, c, roots)
        for r in roots:
            yield (q**k, r, q**(l-k)), q**l


def local_cover():
    moduli = units = groups = 0
    hits = Counter()
    for q in range(3, 150, 2):
        if any(q % n == 0 for n in range(2, isqrt(q) + 1)):
            continue
        d, l = q, 1
        while d <= 149:
            moduli += 1
            for c in range(1, d):
                if gcd(c, d) != 1:
                    continue
                units += 1
                cover = [0] * (d*d)
                for (step, r, f), index in subgroups(q, l, c):
                    groups += 1
                    points = {(x, y) for y in range(0, d, step)
                              for x in range(r*y % f, d, f)}
                    check(index >= d and index * len(points) == d*d,
                          "index", d, c, step, r, f, index, len(points))
                    for x, y in points:
                        cover[x*d + y] += 1
                for x in range(d):
                    for y in range(d):
                        if bool(cover[x*d + y]) != ((x*x - c*y*y) % d == 0):
                            raise AssertionError(("cover", d, c, x, y))
                hits.update(cover)
            d, l = q*d, l + 1
    total = sum(hits.values())
    solutions = total - hits[0]
    check((moduli, units, groups) == (41, 2590, 5352), moduli, units, groups)
    check((total, solutions) == (27081806, 277746), total, solutions)
    check(hits == {0: 26804060, 1: 269467, 2: 5172, 3: 2477, 4: 544, 5: 86}, hits)
    print(f"{moduli} moduli, {units} unit ratios, {groups} subgroups")
    print(f"{total} pairs, {solutions} solutions, multiplicities {dict(sorted(hits.items()))}")


def exceptional_pair():
    """The rational reflection with rows (4,3)/5, (3,-4)/5 fixes C."""
    a, b, u = 108, 100, 3
    d = a*b - u*u
    v, w = (10, 0), (8, 6)
    check(gcd(gcd(a, b), u) == 1 and d > 0 and d % 9 == 0, d)
    check(a % 2 == b % 2 == 0 and u % 2 == 1, a, b, u)
    check(all((x-y) % 2 == 0 for x, y in zip(v, w)), v, w)
    check(sorted(map(abs, v)) != sorted(map(abs, w)), "signed permutation", v, w)
    # The symmetric reflection commutes with C precisely when these entries agree.
    check(4*u + 3*b == 3*a - 4*u, "preservation", a, b, u)
    check((4*v[0]+3*v[1], 3*v[0]-4*v[1]) == (5*w[0], 5*w[1]), "reflection")

    def norm(x, y):
        return b*x*x - 2*u*x*y + a*y*y

    def linear(x, y):
        return b*x - u*y

    check(norm(*v) == norm(*w) == 10000, "norm", v, w)
    check(gcd(b, d) == 1 and (linear(*v)**2 - linear(*w)**2) % d == 0, "residue")
    print(f"exceptional pair {v}, {w}, D={d}, common norm={norm(*v)}")


if __name__ == "__main__":
    local_cover()
    exceptional_pair()
    print("OK")
