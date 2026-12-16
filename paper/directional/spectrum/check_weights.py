"""Exact masses for x = 1/(6s-1) <= 300 by exclusion of earlier events.

Run python -B -O check_weights.py --input spectrum.csv [--csv alt_atoms.csv].
This independently computes the competition between axes. It does not
assume any tail formula, first eight masses or previously computed atoms.

Inputs:
 * spectrum.csv for the local winning slopes through d = 299.
 * The geometric long-axis criterion: d = 24b-w^2 >= 300, 1 <= w <= 6,
   gcd(6,w,b) = 1, and p = -6u^2+wuv-bv^2 modulo d give x = d/w^2.
 * CRT and prime equidistribution in reduced residue classes, so p mod 24
   has eight equiprobable possibilities independent of the fair signs
   (-6p/q) at all the primes q > 3 in this finite test.

Every finite reduction to signs is checked, including the prime powers in
the long-axis congruences. All probabilities are exact rational numbers.
"""

import argparse
import csv
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt
from pathlib import Path


CUTOFF = 300
CLASSES = tuple(a for a in range(24) if gcd(a, 24) == 1)


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def powers(n):
    """Yield (prime, full prime power) in n."""
    for q in range(2, isqrt(n) + 1):
        if n % q == 0:
            m = 1
            while n % q == 0:
                n //= q
                m *= q
            yield q, m
    if n > 1:
        yield n, n


def literal(r, q):
    """For q > 3 use +q for (-6r/q) = 1, and -q for (-6r/q) = -1."""
    e = pow(-6*r, (q-1)//2, q)
    require(e in (1, q-1), ("nonunit", r, q))
    return q if e == 1 else -q


def add(events, x, d, r, signs):
    """The part at 2 and 3 is tested against p mod 24."""
    for alpha in CLASSES:
        if (alpha-r) % gcd(d, 24) == 0:
            events[x][alpha].add(frozenset(signs))


def short_events(events, path):
    """Check that the small table is constant on each reduced sign cell."""
    data = defaultdict(dict)
    with path.open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream):
            d, r, m = (int(row[k]) for k in ("d", "r", "m"))
            require(r not in data[d], ("duplicate", d, r))
            num, den = int(row["slope_num"]), int(row["slope_den"])
            require(den > 0 and num*d == 4*m*den, ("slope", d, r))
            data[d][r] = Fraction(d, 24*m-d) if d < 24*m else None
    require(set(data) == set(range(3, CUTOFF)), "small determinant range")
    for d, scores in data.items():
        require(set(scores) == {r for r in range(d) if gcd(r, d) == 1},
                ("residue coverage", d))
        primes = [q for q, _ in powers(d) if q > 3]
        collapsed = {}
        for r, x in scores.items():
            cell = (r % gcd(d, 24), tuple(literal(r, q) for q in primes))
            require(collapsed.setdefault(cell, x) == x, ("sign ambiguity", d, r))
        for (r, signs), x in collapsed.items():
            if x is not None and x <= CUTOFF:
                add(events, x, d, r, signs)


@lru_cache(None)
def square_orbit(q, m):
    """For q > 3, compute the whole orbit -6 times the unit squares mod m."""
    units = [x for x in range(m) if x % q]
    orbit = frozenset(-6*x*x % m for x in units)
    require(len(units) == 2*len(orbit), ("balance", q, m))
    require(all((x in orbit) == (literal(x, q) > 0) for x in units),
            ("sign lifting", q, m))
    return orbit


def long_events(events):
    """All primitive blocks with the required x, including the cutoff."""
    blocks = 0
    for w in range(1, 7):
        for b in range(6, ((CUTOFF+1)*w*w)//24 + 1):
            d = 24*b - w*w
            if d < CUTOFF or gcd(6, b, w) != 1:
                continue
            blocks += 1
            c = gcd(d, 24)
            require(gcd(d//c, 6) == 1, ("2,3 part", d))
            primes = []
            for q, m in powers(d//c):
                primes.append(q)
                orbit = square_orbit(q, m)
                # A unit value requires one coordinate to be a unit.
                # Normalize it to 1 and vary the other one. Rescaling a
                # pair multiplies the value by a unit square. Conversely
                # every value in the orbit occurs already with v = 0.
                for j in range(m):
                    for z in (-6+w*j-b*j*j, -6*j*j+w*j-b):
                        require(z % q == 0 or z % m in orbit,
                                ("prime power", d, q, m, j))
            small = {(-6*u*u + w*u*v - b*v*v) % c
                     for u in range(c) for v in range(c)}
            for r in small:
                if gcd(r, c) == 1:
                    add(events, Fraction(d, w*w), d, r, primes)
    return blocks


@lru_cache(None)
def avoid(forbidden):
    """Probability of avoiding all the specified partial assignments.

    A forbidden set of literals is hit when *all* of its signs hold.
    An empty forbidden assignment is unavoidable. Each singleton forces
    the opposite sign. Otherwise branch on a most frequent prime.
    """
    if not forbidden:
        return Fraction(1)
    if frozenset() in forbidden:
        return Fraction(0)

    def branch(yes):
        no = {-v for v in yes}
        if yes & no:
            return Fraction(0)
        remaining = frozenset(c-yes for c in forbidden if c.isdisjoint(no))
        return avoid(remaining) / (1 << len(yes))

    forced = {-next(iter(c)) for c in forbidden if len(c) == 1}
    if forced:
        return branch(forced)
    uses = Counter(abs(v) for c in forbidden for v in c)
    q = min(uses, key=lambda i: (-uses[i], i))
    return branch({q}) + branch({-q})


def distribution(events):
    """Sort by increasing x, so a tied group is added in one step."""
    mass = defaultdict(Fraction)
    residual = Fraction(0)
    order = sorted(events)
    for alpha in CLASSES:
        excluded = set()
        prev = Fraction(1)
        for x in order:
            new = events[x].get(alpha)
            if not new:
                continue
            excluded.update(new)
            post = avoid(frozenset(excluded))
            require(0 <= post <= prev, ("nonmonotone", alpha, x))
            if post < prev:
                mass[x] += (prev-post) / len(CLASSES)
            prev = post
            if not prev:
                break
        residual += prev / len(CLASSES)
    require(sum(mass.values()) + residual == 1, "normalization")
    return dict(sorted(mass.items())), residual


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", type=Path, help="write positive masses in increasing x")
    parser.add_argument("--input", type=Path, required=True)
    args = parser.parse_args()
    events = defaultdict(lambda: defaultdict(set))
    short_events(events, args.input)
    small = len(events)
    blocks = long_events(events)
    mass, residual = distribution(events)
    print(f"{small} short-axis scores, {blocks} long-axis blocks")
    print(f"{len(events)} distinct candidates, {len(mass)} positive masses")
    print(f"Residual mass at x > {CUTOFF}: {residual}")
    if args.csv:
        with args.csv.open("w", encoding="utf-8", newline="") as out:
            writer = csv.writer(out, lineterminator="\n")
            writer.writerow(("x", "slope", "mass"))
            for x, m in mass.items():
                writer.writerow((x, (1+1/x)/6, m))


if __name__ == "__main__":
    main()
