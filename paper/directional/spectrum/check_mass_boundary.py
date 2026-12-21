"""Finite exact checks for mass-boundary.md and tail-oscillation.md.

Run python -B -O check_mass_boundary.py. Standard library only.
All probabilities and inequalities here are exact. There is no zero input.
"""
from bisect import bisect_left, bisect_right
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import isqrt

LIMIT = 10_000


def require(ok, *info):
    if not ok:
        raise ArithmeticError(info)


def sieve(n):
    bits = bytearray(b'\x01') * (n + 1)
    bits[0:2] = b'\0\0'
    for p in range(2, isqrt(n) + 1):
        if bits[p]:
            bits[p*p::p] = bytes(1 + (n-p*p)//p)
    return [i for i in range(n+1) if bits[i]]


def characters():
    # Construct the characters using multiplication and compare with the
    # additive exponents of the polynomial in the real-axis argument.
    units = (1, 5, 7, 11, 13, 17, 19, 23)
    chars = []
    for x, y, z in product((1, -1), repeat=3):
        chi = {(5**a * 7**b * 13**c) % 24: x**a*y**b*z**c
               for a, b, c in product(range(2), repeat=3)}
        require(tuple(sorted(chi)) == units, chi)
        require(all(chi[a*b % 24] == chi[a]*chi[b]
                    for a in units for b in units), "multiplication")
        require(chi == {1+4*a+6*b+12*c: x**a*y**b*z**c
                        for a, b, c in product(range(2), repeat=3)}, "polynomial")
        chars.append(chi)
    # Kronecker (-24/n), evaluated directly at the prime factors of n.
    kappa = {1: 1}
    for a in units[1:]:
        kappa[a] = 1 if pow(-24, (a-1)//2, a) == 1 else -1
    selected = [a for a in units if kappa[a] == -1]
    require(selected == [13, 17, 19, 23], selected)
    pairs = set()
    for i, chi in enumerate(chars):
        j = chars.index({a: chi[a]*kappa[a] for a in units})
        require(i != j, i)
        pairs.add(tuple(sorted((i, j))))
    require(len(pairs) == 4, pairs)
    for i, j in pairs:
        for k, _ in pairs:
            require(sum(chars[i][a]*chars[k][a] for a in selected) == 4*(i == k),
                    "orthogonal columns", i, k)
        require(all(chars[i][a] == -chars[j][a] for a in selected), "pair")
    pp = {p**k for p in sieve(425) for k in range(1, 10) if p**k <= 425}
    require(pp & {51, 17, 85, 425} == {17}, "twist")
    require(sum(chi[17]**2 for chi in chars) == 8, "twist coefficient")
    print("8 characters, 4 pairs, twist coefficient 8")


def verify():
    characters()
    primes = sieve(25*LIMIT)
    classes = {a: [p for p in primes if p % 24 == a] for a in (13, 17, 19, 23)}

    def direct(x, right=False):
        count = bisect_right if right else bisect_left
        n = sum(count(classes[a], c*x) for a, c in ((13,3), (17,1), (19,5), (23,25)))
        m = count(classes[17], 25*x/7)-count(classes[17], x)
        return Q(2**m+1, 2**(9+n+m))

    # The nonintegral locations are scaled by 75. Generate both lists
    # independently, then sum geometrically decreasing masses at equal keys.
    common = {coeff*p for coeff, a in ((25,13), (15,19), (3,23))
              for p in classes[a]}
    lists = [sorted(v for v in common | {c*p for p in classes[17]}
                    if v <= 75*LIMIT) for c in (75, 21)]
    parts = [{v: Q(1, 2**(10+k)) for k, v in enumerate(seq) if v > 1500}
             for seq in lists]
    data, counts, labels = [], Counter(), []
    remainder = direct(Q(20), True)
    for key in sorted(parts[0].keys() | parts[1].keys()):
        t = Q(key, 75)
        mass = sum(d.get(key, 0) for d in parts)
        after = direct(t, True)
        require(remainder == direct(t) and mass == remainder-after, key)
        require(0 < mass <= remainder/2, "halving", key)
        a, b = (bisect_left(seq, key) for seq in lists)
        require(b >= a, "counter order", key)
        label = "both" if key in common else "first" if key in parts[0] else "second"
        counts[label] += 1
        labels.append(label)
        data.append((t, mass, remainder))
        remainder = after
    require(sum(t <= 300 for t, _, _ in data) == 182, "early jumps")
    require(direct(Q(300)) == Q(65537, 2**203), "tail at 300")
    require(remainder == direct(Q(LIMIT), True), "end")
    print(f"20 < x <= {LIMIT}: {len(data)} jumps, {dict(counts)}")
    for m in (1, 2, 3, 5, 8):
        ratios = [(data[i][2]-data[i+m][2])/data[i][2] for i in range(len(data)-m)]
        require(max(ratios) == 1-Q(1,2**m), "block maximum", m)
        for i in range(len(data)-m):
            if len(set(labels[i:i+m])) == 1:
                require(data[i][1] == 2**(m-1)*data[i+m-1][1], "ratio", i, m)
    # A prefix of the tail only. For cuts tested here the total beyond
    # LIMIT is smaller than epsilon/4, so no omitted atom can be mandatory.
    ordered = sorted((m for _, m, _ in data), reverse=True)
    tails = [direct(Q(20), True)]
    for w in ordered:
        tails.append(tails[-1]-w)
    require(tails[-1] == remainder, "total")
    for k in (40, 80, 160, 320, 640, 1280, 2560):
        e = Q(1, 2**k)
        require(remainder < e/4, k)
        low = sum(m > e for m in ordered)
        high = sum(m > e/4 for m in ordered)
        require(tails[high] <= e and tails[low-1] > e, "cover", k)
        require(low == sum(v > e for v in parts[0].values()) +
                sum(v > e and loc not in parts[0] for loc, v in parts[1].items())
                + sum(loc in parts[1] and v == e for loc, v in parts[0].items()),
                "dyadic rank", k)
    require(Q(263,238)-Q(281,256) == Q(225,30464), "difference")
    print("Block inequalities and dyadic covering tests passed.")


if __name__ == "__main__":
    verify()
