"""Small integer replay for multiple-atoms.md. Python 3.10+, no packages.

    python -B -O paper/directional/pairs/check_multiple_atoms.py

The direct experiment minimizes in each residue and tests collinearity by
Gram products. The prediction counts coefficient labels against Voronoi
half-spaces independently. Both count parallel lifts for fixed forms.
Neither tests a Haar average, a null set or asymptotic equidistribution.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt


def check(condition, *data):
    if not condition:
        raise ArithmeticError(data)


def cube(d):
    return tuple(tuple(int(i == j) for i in range(d)) for j in range(d))


def bounds(G):
    """Diagonal dominance gives m |x|² <= G[x] <= B |x|²."""
    m = min(2*row[i]-sum(map(abs, row)) for i, row in enumerate(G))
    B = max(sum(map(abs, row)) for row in G)
    check(m > 0 and G == tuple(zip(*G)), G)
    return m, B


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def times(G, x):
    return tuple(dot(row, x) for row in G)


def box(radius, d):
    return product(range(-radius, radius+1), repeat=d)


def shortest(G, p):
    """A centered lift has squared length at most B d floor(p/2)².
    Keep ties visible, including any tie detected on the last shell.
    """
    d = len(G)
    m, B = bounds(G)
    out = {}
    for x in box(isqrt(B*d*(p//2)**2//m), d):
        q = tuple(i % p for i in x)
        n = dot(x, times(G, x))
        if q not in out or n < out[q][0]:
            out[q] = n, x
        elif n == out[q][0]:
            out[q] = n, None
    check(out.pop((0,)*d) == (0, (0,)*d) and len(out) == p**d-1)
    return out


def direct(G, p, r, lifts):
    """The sample key consists of a and all r-1 oriented squared ratios."""
    check(all(x is not None for _, x in lifts.values()), G, p, "shortest tie")
    hits = Counter()
    for q, (n, x) in lifts.items():
        dual = times(G, x)
        parallel = []
        for k in range(1, p):
            h, y = lifts[tuple(k*i % p for i in q)]
            if dot(dual, y)**2 == n*h:
                parallel.append((k, Fraction(h, n)))
        # a_1 = 1. Repeated and opposite multipliers remain in the sample.
        for parts in product(parallel, repeat=r-1):
            a, ratios = zip(*parts)
            hits[(1,)+a, ratios] += 1
    return hits


def voronoi(G, p):
    """Count all w != 0 with h w / p in the closed Voronoi cell.

    Rounding gives squared covering radius <= d B / 4. This bounds w
    and makes 2 h |<z,w>| <= p G[z] automatic for G[z] > d B by
    Cauchy-Schwarz. No primitivity condition belongs on w.
    """
    d = len(G)
    m, B = bounds(G)
    tests = []
    for z in box(isqrt(d*B//m), d):
        dual = times(G, z)
        n = dot(z, dual)
        if 0 < n <= d*B:
            tests.append((dual, p*n))
    maxima = Counter()
    for w in box(isqrt(d*B*p*p//(4*m)), d):
        if not any(w):
            continue
        n = dot(w, times(G, w))
        top = min(p//2, isqrt(d*B*p*p//(4*n)))
        for dual, cap in tests:
            if not top:
                break
            step = 2*abs(dot(dual, w))
            if step:
                top = min(top, cap//step)
        maxima[top] += 1
    counts = {h: sum(c for j, c in maxima.items() if j >= h)
              for h in range(1, p//2+1)}
    check(counts[1] == p**d-1 and min(counts.values()) > 0, G, p, counts)
    if G == cube(d):
        check(all(c == (2*(p//(2*h))+1)**d-1 for h, c in counts.items()))
    return counts


def row_orbit(p, r):
    """Section 7 before scaling. Right elementary shears act on the
    nonzero row of diag(1,p,...,p) modulo p. Normalize each line once.
    """
    seed = (1,)+(0,)*(r-1)
    lines, todo = {seed}, [seed]
    while todo:
        x = todo.pop()
        for i, j in product(range(r), repeat=2):
            if i == j:
                continue
            y = list(x)
            y[j] = (y[j]+x[i]) % p
            inv = pow(next(t for t in y if t), -1, p)
            z = tuple(inv*t % p for t in y)
            if z not in lines:
                lines.add(z)
                todo.append(z)
    check(len(lines) == (p**r-1)//(p-1))
    allowed = {a for a in lines if all(a)}
    check(len(allowed) == (p-1)**(r-1))
    return allowed


def labels(p, r):
    by_a = defaultdict(dict)
    for b in box(p//2, r):
        if b[0] <= 0 or not all(b) or gcd(*b) != 1:
            continue
        a = tuple(t*pow(b[0], -1, p) % p for t in b)
        ratios = tuple(Fraction(t*t, b[0]**2) for t in b[1:])
        check(ratios not in by_a[a], p, a, b, ratios)
        by_a[a][ratios] = max(map(abs, b)), b
    check(set(by_a) == row_orbit(p, r), p, r)
    for a, data in by_a.items():
        check(min(data.values())[0]**r <= p**(r-1), p, a)
        if all(t in (1, p-1) for t in a):
            check(len(data) == 1 and min(data.values())[0] == 1)
        for (h, b), (k, c) in combinations(data.values(), 2):
            minors = [b[0]*c[j]-b[j]*c[0] for j in range(1, r)]
            check(any(minors) and all(x % p == 0 for x in minors)
                  and 2*h*k >= p, p, a, b, c)
    if (p, r) == (5, 2):
        # Folding the ratios would merge these two shortest labels.
        check(by_a[1, 2] == {(Fraction(4),): (2, (1, 2)),
                            (Fraction(1, 4),): (2, (2, -1))})
    return by_a


def main():
    # Odd p does not give uniqueness for every shape.
    check(shortest(((2, 1), (1, 2)), 3)[1, 1][1] is None)
    cases = tuples = total = 0
    for p in (3, 5, 7, 11):
        indices = {r: labels(p, r) for r in (2, 3)}
        forms = [cube(1), cube(2), cube(3), ((11, 3), (3, 13)),
                 ((101, 30, 34), (30, 113, 19), (34, 19, 127))]
        if p <= 7:
            forms.append(cube(4))
        for G in forms:
            V = shortest(G, p)
            weights = voronoi(G, p)
            for r, index in indices.items():
                actual = direct(G, p, r, V)
                predicted = {(a, ratios): weights[h] for a, data in index.items()
                             for ratios, (h, _) in data.items()}
                check(dict(actual) == predicted, p, G, r)
                first = sum(actual[a, min(data, key=data.get)] for a, data in index.items())
                if (p, r, G) == (11, 3, cube(3)):
                    result = len(actual), actual.total(), first
                    check(result == (460, 19528, 10168), result)
                    print("P=11, cubic d=r=3, labels / hits / selected shortest", *result)
                cases += 1
                tuples += len(index)
                total += actual.total()
    check((cases, tuples, total) == (46, 958, 103764), cases, tuples, total)
    print("shape-prime-arity cases / multiplier tuples / parallel hits", cases, tuples, total)


if __name__ == "__main__":
    main()
