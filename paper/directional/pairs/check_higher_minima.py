"""Exact finite flag checks and the two three-dimensional frame integrals.

Run with python -B -O paper/directional/pairs/check_higher_minima.py.
These tests do not establish the Haar mean formula for primitive frames.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations


def check(actual, expected):
    if actual != expected:
        raise ArithmeticError(f"expected {expected}, got {actual}")


def rank(rows):
    """Rational elimination, including empty and dependent families."""
    basis = {}
    for row in rows:
        a = list(map(Q, row))
        for i in sorted(basis):
            if a[i]:
                a = [x - a[i]*b for x, b in zip(a, basis[i])]
        for i, c in enumerate(a):
            if c:
                basis[i] = [x/c for x in a]
                break
    return len(basis)


def subsets(items):
    for i in range(len(items)+1):
        yield from map(frozenset, combinations(items, i))


def configuration(vectors):
    """A flat is the set of input indices lying in a generated span."""
    indices = range(len(vectors))
    ranks = {s: rank([vectors[i] for i in s]) for s in subsets(indices)}
    closure = {s: frozenset(i for i in indices if ranks[s | {i}] == r)
               for s, r in ranks.items()}
    flats = sorted(set(closure.values()), key=len)
    top = flats[-1]

    def chains(u, w):
        # A chain is represented by the tuple of its dimensions.
        if u == w:
            yield (ranks[u],)
        else:
            for v in flats:
                if u <= v < w:
                    for chain in chains(u, v):
                        yield chain + (ranks[w],)

    mobius = {}
    exact = Counter()
    tails = Counter()
    nflags = 0
    for w in flats:
        for u in flats:
            if not u <= w:
                continue
            paths = list(chains(u, w))
            nflags += len(paths)
            signed = sum((-1)**(len(path)-1) for path in paths)
            # Each distinct closure of u plus one new vector is one
            # projected direction, even if several representatives occur.
            lines = {closure[u | {i}] for i in w-u}
            via_subsets = sum((-1)**len(s) for s in subsets(lines)
                              if closure[u.union(*s)] == w)
            via_inverse = int(u == w) - sum(mobius[u, v] for v in flats if u <= v < w)
            check(signed, via_subsets)
            check(signed, via_inverse)
            check((-1)**(ranks[w]-ranks[u])*signed > 0, True)
            mobius[u, w] = signed
            exact[ranks[u], w] += signed

        for j in range(ranks[w]+1):
            # Directly invert the cumulative event on the same flat poset.
            tails[j, w] = 1 - sum(tails[j, v] for v in flats if v < w)
            check(tails[j, w], sum(exact[i, w] for i in range(j, ranks[w]+1)))
            if j:
                check((-1)**(ranks[w]-j)*tails[j, w] > 0, True)

    for w in flats:
        for j in range(ranks[top]+2):
            check(sum(exact[j, v] for v in flats if v <= w), int(ranks[w] == j))
            check(sum(tails[j, v] for v in flats if v <= w), int(ranks[w] >= j))
    return ranks[top], len(flats), len(mobius), nflags


def configurations():
    # Include nonprimitive parallel copies, rational rescalings, dependencies
    # appearing only after projection, and a system of rank five.
    e = [tuple(int(i == j) for i in range(6)) for j in range(5)]
    differences = [tuple(a-b for a, b in zip(e[i], e[i+1])) for i in range(4)]
    extra = [(Q(-1,3), 0, 0, 0, 0, 0), (2, 2, 0, 0, 0, 0)]
    rows = [configuration([]), configuration(e[:1]+extra[:1]),
            configuration(e[:2]+differences[:1]+extra),
            configuration(e[:3]+differences[:2]+extra),
            configuration(e[:4]+differences[:3]+extra),
            configuration(e+differences)]
    check([r for r, _, _, _ in rows], list(range(6)))
    totals = [sum(row) for row in zip(*rows)]
    print(f"ranks 0..5: {totals[1]} flats, {totals[2]} intervals, {totals[3]} flags")


def quad(f, lo, hi):
    """Boole's rule with five nodes, exact through degree five."""
    weights = (7, 32, 12, 32, 7)
    return (hi-lo) * sum(w*f(lo + (hi-lo)*Q(i,4)) for i,w in enumerate(weights))/90


def integrals():
    for n in range(6):
        check(quad(lambda x: x**n, Q(0), Q(1)), Q(1,n+1))
    # Multiply by zeta(3). After division by 4 for the sign choices,
    # the remaining angular factor is pi^2/zeta(2) = 6.
    for t in (Q(1,9), Q(1,2), Q(2,3), Q(1)):
        flags = 6 * quad(lambda s: s**2 * quad(
            lambda u: t*t-u*u, -s/2, s/2), Q(0), t)
        planes = 6 * quad(lambda s: s**2 * quad(
            lambda u: (t*t-u*u)-(s*s-u*u), -s/2, s/2), Q(0), t)
        check(flags, Q(17,12)*t**6)
        check(planes, t**6/2)
        check(flags-planes, Q(11,12)*t**6)
        check(2 * quad(lambda s: s**2, Q(0), t), Q(2,3)*t**3)
    print("d=3, zeta(3) times the short-line event: 2*pi*t^3/3 - 11*t^6/12")


if __name__ == "__main__":
    configurations()
    integrals()
