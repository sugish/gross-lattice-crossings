"""Exact finite checks of the translate argument in high-packets.md.

Groups are in additive notation. Test all normalized sets in several small
character groups. Check all target sizes in larger, noncyclic groups too.
No floating point, third-party libraries or Python assertions are needed.
"""
from collections import Counter
from itertools import product
from math import prod


def check(ok, data):
    if not ok:
        raise ArithmeticError(data)


def test_group(moduli, exhaustive):
    group = list(product(*(range(m) for m in moduli)))
    n = len(group)
    check(n == prod(moduli), moduli)
    add = {(x, y): tuple((u+v) % m for u, v, m in zip(x, y, moduli))
           for x in group for y in group}
    sub = {(x, y): tuple((u-v) % m for u, v, m in zip(x, y, moduli))
           for x in group for y in group}

    def combine(A, B, op=add):
        return {op[x, y] for x in A for y in B}

    def kernel(E):
        f = len(E)
        B = combine(combine(E, E), E, sub)
        D = combine(B, E)
        counts = Counter(sub[x, y] for x in D for y in D)
        R = set(counts)
        check(all(f <= counts[x] for x in B), E)
        check(all(v <= len(D) for v in counts.values()), E)
        check(sum(counts.values()) == len(D)**2, E)
        check(sum(v*v for v in counts.values()) <= len(D)**3, E)
        selected, covered = [], set()
        for x in group:
            translate = combine({x}, E)
            if not translate & covered:
                selected.append(x)
                covered.update(translate)
        check(combine(selected, B) == set(group), E)
        expanded = combine(R, E)
        for x in selected:
            neighbours = [y for y in selected if sub[x, y] in R]
            check(f*len(neighbours) <= len(expanded), E)
        return len(expanded)

    if exhaustive:
        for mask in range(1 << (n-1)):
            kernel({group[0]} | {x for i, x in enumerate(group[1:])
                                 if (mask >> i) & 1})

    for m in range(2, n+1):
        h = 1
        for i, modulus in enumerate(moduli):
            if h*modulus >= m:
                break
            h *= modulus
        length = (m+h-1)//h
        E = {x for x in group if x[i] < length and not any(x[i+1:])}
        f = len(E)
        check(m <= f == h*length < 2*m, (moduli, m))
        check(kernel(E) <= 9*f, (moduli, m))
        starts = {x for x in group if not any(x[:i]) and
                  x[i] % length == 0 and x[i]+length <= modulus}
        check(len(combine(starts, E)) == f*len(starts), (moduli, m))
        check(2*f*len(starts) >= n, (moduli, m))
    return (1 << (n-1) if exhaustive else 0), n-1


if __name__ == "__main__":
    groups = [(n,) for n in range(2, 12)] + [
        (2, 2), (2, 3), (2, 4), (2, 2, 2), (3, 3), (2, 2, 3),
        (3, 3, 3), (4, 8), (2, 3, 7), (5, 5, 2), (64,)]
    results = [test_group(moduli, prod(moduli) <= 12) for moduli in groups]
    normalized, sizes = map(sum, zip(*results))
    print(f"{len(groups)} groups, {normalized} normalized sets, {sizes} target sizes")
