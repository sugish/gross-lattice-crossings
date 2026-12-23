"""Exact finite sums for poisson-shared-prime.md. Standard library only.

Run python3 -B -O paper/directional/pairs/check_poisson_shared.py

All decisions use integers or fractions. Only the printed ratios are rounded.
This checks vertical equality, with no sampling or disk test.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, perm, prod


def check(ok, *context):
    if not ok:
        raise ArithmeticError(*context)


def layers(ell, h):
    """Histogram of sign counts indexed by the t nonzero vertical inputs."""
    states = Counter({(1,) + (0,)*(ell-1): 1})
    out = []
    for t in range(h+1):
        check(sum(states.values()) == (ell-1)**t, "layer mass", ell, t)
        check(all(sum(c) == 2**t for c in states), "sign mass", ell, t)
        out.append(states)
        if t < h:
            nxt = Counter()
            for c, weight in states.items():
                # b and -b induce the same update.
                for b in range(1, (ell+1)//2):
                    d = tuple(c[v-b] + c[(v+b) % ell] for v in range(ell))
                    nxt[d] += 2*weight
            states = nxt
    return out


def exact(ell, h, r, hist, extra=0):
    """Return C, D and the t=0 contribution to C. D=0 if N<r."""
    n = 2**(h+extra)
    mass = (ell**2-1)**h
    powers = distinct = zero = population = 0
    for t in range(h+1):
        weight = comb(h, t)*(ell-1)**(h-t)*ell**t
        copies = 2**(h-t+extra)
        for c, mult in hist[t].items():
            population += weight*mult
            part = weight*mult*sum((copies*x)**r for x in c)
            powers += part
            if t == 0:
                zero += part
            if n >= r:
                distinct += weight*mult*sum(perm(copies*x, r) for x in c)
    check(population == mass, "input mass", ell, h)
    C = Fraction(powers, mass*n**r)
    D = Fraction(distinct, mass*perm(n, r)) if n >= r else Fraction(0)
    A = Fraction(zero, mass*n**r)
    B = Fraction(1, ell**(r-1))
    check(A == Fraction(1, (ell+1)**h), "zero contribution")
    check(A + (1-A)*B <= C <= A + (1-A)*Fraction(2, 2**r), "bounds", ell, h, r)
    check((n-comb(r, 2)*ell)*C <= n*D <= n*C, "distinct", ell, h, r)
    return C, D, A


def direct_vectors():
    """Enumerate actual nonzero vectors. Compare two orders of fixing a pin."""
    cases = 0
    for ell in (3, 5):
        hist = layers(ell, 3)
        vectors = [(x, y) for x, y in product(range(ell), repeat=2) if x or y]
        for h in (1, 2, 3):
            # An outside pin leaves h variable shared signs. An inside pin
            # leaves h-1, plus an outside free sign with no shared component.
            signs = tuple(product((-1, 1), repeat=h))
            tests = Counter()
            for inputs in product(vectors, repeat=h):
                values = [sum(s*y for s, (_, y) in zip(row, inputs)) % ell for row in signs]
                for inside in (0, 1):
                    rows = values if not inside else values[len(values)//2:]*2
                    bins = Counter(rows)
                    for r in (2, 3):
                        tests[inside, r, 0] += sum(v**r for v in bins.values())
                        tests[inside, r, 1] += sum(perm(v, r) for v in bins.values())
                cases += 1
            for inside, r in product((0, 1), (2, 3)):
                C, D, _ = exact(ell, h-inside, r, hist, extra=inside)
                check(C*len(vectors)**h*2**(h*r) == tests[inside, r, 0], "power", ell, h)
                check(D*len(vectors)**h*perm(2**h, r) == tests[inside, r, 1], "falling")
    print(f"nonzero vector tuples={cases} both pin choices OK")


def direct_crt(ell, ps, shared):
    """Check the reduction on all vertical residues, with both row conventions."""
    m = len(ps)
    M = 2**(m-1)
    d = ell*prod(ps)
    moduli = ps + (ell,)*len(shared)
    rows = [(1,)+tail for tail in product((-1, 1), repeat=m-1)]
    observed = Counter()
    mass = prod(p*p-1 for p in moduli)
    total = 0
    for ys in product(*(range(p) for p in moduli)):
        # Horizontal multiplicity of each vertical residue.
        mult = prod(p if y else p-1 for p, y in zip(moduli, ys))
        total += mult
        coords = [y*(d//p) for y, p in zip(ys, ps)]
        for i, b in zip(shared, ys[m:]):
            coords[i] += b*(d//ell)
        vals = [sum(s*x for s, x in zip(row, coords)) % d for row in rows]
        bins = Counter(min(v, d-v) for v in vals)
        all_free = not any(ys[:m])
        for r in (2, 3):
            observed[r, all_free, 0] += mult*sum(c**r for c in bins.values())
            observed[r, all_free, 1] += mult*sum(perm(c, r) for c in bins.values())
    check(total == mass, "CRT population")
    hist = layers(ell, len(shared))
    for r in (2, 3):
        w = 2**(r-1)
        expected = [Fraction(0), Fraction(0)]
        mix = 0
        for flags in product((0, 1), repeat=m):
            j, h = sum(flags), sum(flags[i] for i in shared)
            prob = prod(Fraction(1 if free else p, p+1) for p, free in zip(ps, flags))
            mix += prob*w**j/Fraction((ell+1)**h)
            if j == m:
                continue  # no external sign available
            C, D, _ = exact(ell, h, r, hist, extra=j-h)
            expected[0] += prob*M*w**j*C
            expected[1] += prob*(M//2**j)*perm(2**j, r)*D
        for mode in (0, 1):
            check(expected[mode]*mass == observed[r, False, mode], "CRT reduction")
            check(observed[r, True, mode]*prod(p+1 for p in ps) <= mass*M**r, "all free")
        P = prod(Fraction(p+w, p+1) for p in ps)
        R = prod(1-Fraction(ell*w, (ell+1)*(ps[i]+w)) for i in shared)
        check(mix == P*R, "tilted product")
    print(f"CRT ell={ell} ps={ps} shared={shared} vertical tuples={d*ell**(len(shared)-1)} OK")


def table(ell):
    def crossing(r):
        h = 0
        while (ell+1)**h < ell**(r-1):
            h += 1
        return h

    orders = (8, 16, 32, 64) if ell < 7 else (8, 16, 32)
    hist = layers(ell, crossing(max(orders)))
    for r in orders:
        B = Fraction(1, ell**(r-1))
        for h in (crossing(r)-1, crossing(r)):
            C, D, A = exact(ell, h, r, hist)
            check((A > B) == (h < crossing(r)), "crossing")
            # The middle column removes the exact Jensen lower bound.
            remainder = (C-A-(1-A)*B)/(A+B)
            print(f"{ell:2} {r:2} {h:2} {float(A/B):10.6f} "
                  f"{float(remainder):12.5g} {float(1-D/C):12.5g}")


if __name__ == "__main__":
    direct_vectors()
    direct_crt(3, (5, 7, 11), (0, 1))
    direct_crt(5, (3, 7, 11), (1, 2))
    print("ell r  h        A/B    remainder        1-D/C")
    for prime in (3, 5, 7):
        table(prime)
