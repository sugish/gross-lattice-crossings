"""Finite certificate for the eight limiting values above 1/4.

Run python -B -O check_upper_atoms.py [--table] with Python 3.9+.
The large-axis estimate and the interpretation of the binary markings as
Gross types are mathematical inputs. This file checks the short axes,
the first primitive differences, the congruence conditions, the corrections
and the CRT probabilities. The sample primes test one pair per row.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import gcd, isqrt


P = 10**6
MAX_D = 85
# d, a, required Legendre symbols (p/abs(q)) = sign(q), prime density.
# Take the first satisfied row, in descending order of 4a/d.
ROWS = (
    (23, 2, (-23,), Fraction(1, 2)),
    (39, 3, (-3, 13), Fraction(1, 8)),
    (55, 4, (5, -11), Fraction(3, 32)),
    (44, 3, (-11,), Fraction(3, 32)),
    (15, 1, (-3, 5), Fraction(1, 32)),
    (31, 2, (-31,), Fraction(5, 64)),
    (47, 3, (-47,), Fraction(5, 128)),
    (63, 4, (-3, -7), Fraction(1, 256)),
)


def require(condition, context):
    if not condition:
        raise ArithmeticError(context)


def prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n)+1))


def check_endpoints():
    """Numerical checks under the geometric bounds of the paper.

    For 86 <= d <= 3*p^(2/3) and p >= P, g/p is bounded by the convex
    function 4/sqrt(3d) + d/(4p). Test both endpoints at the smallest p.
    Separately bound d/p, the k=4 shift and the k>=6 third lift.
    """
    R = Fraction(2491, 10000)
    require(P == 100**3, "cube root of P")
    for d in (MAX_D+1, 3*100**2):
        rest = R-Fraction(d, 4*P)
        require(rest > 0 and rest**2 > Fraction(16, 3*d), (d, "second lift"))
    require(Fraction(16, MAX_D+1)+Fraction(3, 100) < R, "index four")
    require(Fraction(2, 9)+Fraction(3, 400) < R, "third lift")


def vectors(d, a, b, w, m):
    """F = b*x^2-w*x*y+a*y^2. Complete each square for the box."""
    X, Y = isqrt(4*a*m//d), isqrt(4*b*m//d)
    return [(x, y) for x in range(-X, X+1) for y in range(-Y, Y+1)
            if b*x*x-w*x*y+a*y*y == m]


def markings(d):
    """One mark (a,b,w,L,R) per type, grouped by r = p mod d.

    Use the reduced polar block [2a,w;w,2b] and last column (v,u,2c).
    Translating that column by the block changes the linear term Lx+Ry
    by d times an integral form. The remaining identifications are binary
    isometries, including -I to cover the sign on the short axis.
    """
    groups = defaultdict(set)
    for a in range(1, isqrt(d//3)+1):
        for w in range(a+1):
            b, rem = divmod(d+w*w, 4*a)
            if rem or b < a or gcd(a, b, w) != 1:
                continue
            aut = []
            for (i, j), (k, l) in product(vectors(d, a, b, w, b),
                                         vectors(d, a, b, w, a)):
                if abs(i*l-j*k) == 1 and 2*b*i*k-w*(i*l+j*k)+2*a*j*l == -w:
                    aut.append((i, j, k, l))
            require((1, 0, 0, 1) in aut, (d, "identity"))
            for u, v in product(range(d), repeat=2):
                r = (w*u*v-a*u*u-b*v*v) % d
                if gcd(r, d) != 1:
                    continue
                L, R = w*u-2*b*v, w*v-2*a*u
                h, j = min(((L*i+R*j) % d, (L*k+R*l) % d)
                           for i, j, k, l in aut)
                groups[r].add((a, b, w, h, j))
    return groups


def layer(d, mark, m):
    """Signed primitive counts for F=m indexed by t=|dz+Lx+Ry| <= d."""
    a, b, w, L, R = mark
    counts = Counter()
    for x, y in vectors(d, a, b, w, m):
        for i in range(-d, d+1):
            z, rem = divmod(i-L*x-R*y, d)
            if rem == 0 and gcd(x, y, z) == 1:
                counts[abs(i)] += 1
    require(all(n == 2 for n in counts.values()), (d, mark, m, counts))
    return counts


def enumerate_axes():
    """Compare every ordered pair for 3 <= d <= 85, including ties at a=4.

    At the first projected layer m=a of X, d*N = 4*p*a+t^2. The tested
    t <= d satisfy t^2 < 4p, so no larger layer can intervene. Since
    d*N < p^2, equality of norms fixes the absolute pairing t by the
    square congruence modulo 4p. Only the same layer of Y can match.
    The common primitive axial pair cancels.
    """
    require(MAX_D**2 < 4*P and 20*P+MAX_D**2 < P**2, "layer separation")
    require(isqrt(MAX_D//3) == 5, "maximum layer")
    # Two unequal slopes differ by at least 1/MAX_D^2. All corrections
    # t^2/d are at most MAX_D, so the ordering is fixed for p >= P.
    require(P > MAX_D**3, "slope separation")
    table = defaultdict(dict)
    marks = pairs = delays = upper_delays = 0
    for d in range(3, MAX_D+1):
        for r, group in markings(d).items():
            marks += len(group)
            for X, Y in product(sorted(group), repeat=2):
                if X == Y:
                    continue
                pairs += 1
                a = X[0]
                A, B = layer(d, X, a), layer(d, Y, a)
                require(A-B, (d, r, X, Y, "no excess through t=d"))
                t = min(A-B)
                require((4*r*a+t*t) % d == 0, (d, r, X, Y, t))
                if t > min(A):
                    require(a == 4, (d, r, "unexpected matched layer"))
                    delays += 1
                    upper_delays += (16*a > d)
                require(16*a != d, (d, r, "slope exactly 1/4"))
                if 16*a > d:
                    row = table[d, a]
                    row[r] = max(row.get(r, ()), (t, X, Y))
                else:
                    require(Fraction(4*a, d)+Fraction(t*t, d*P) < Fraction(2491, 10000),
                            (d, r, "lower slope"))
    print(f"{marks} marks, {pairs} ordered comparisons, {delays} delayed first "
          f"layers ({upper_delays} above 1/4)")
    return table


def correction(d, a, r):
    """A short rule for the largest correction among eligible directions."""
    roots = [t for t in range(d//2+1) if (4*a*r+t*t) % d == 0
             and (4*a*r+t*t)//d % 4 in (0, 3)]
    require(len(roots) == (2 if d in (15, 55, 63) else 1), (d, r, roots))
    if d == 15 or (d in (55, 63) and roots[0] % 2):
        return roots[-1]
    return roots[0]


def signs(p, primes):
    return {q: {1: 1, q-1: -1}[pow(p, (q-1)//2, q)] for q in primes}


def matches(values, conditions):
    return all(values[abs(q)] == (1 if q > 0 else -1) for q in conditions)


def winner(values):
    return next(((d, a) for d, a, cond, _ in ROWS if matches(values, cond)), None)


def check_table(table, verbose):
    """Test all unit residues, then use CRT and the PNT in progressions."""
    observed = sorted(table, key=lambda z: Fraction(4*z[1], z[0]), reverse=True)
    require(observed == [(d, a) for d, a, _, _ in ROWS], ("rows", observed))
    primes = sorted({abs(q) for _, _, cond, _ in ROWS for q in cond})
    for q in primes:
        require(q > 2 and prime(q), ("odd prime", q))
        require(Counter(signs(r, [q])[q] for r in range(1, q)) ==
                {-1: (q-1)//2, 1: (q-1)//2}, ("balance", q))
    # All sign vectors have equal density, including those failing all rows.
    freq = Counter(winner(dict(zip(primes, v)))
                   for v in product((-1, 1), repeat=len(primes)))
    total = 2**len(primes)
    print("slope d a signs density")
    for d, a, cond, expected in ROWS:
        local = {abs(q) for q in cond}
        require(all(d % q == 0 for q in local), (d, cond))
        for r in range(1, d):
            if gcd(r, d) != 1:
                continue
            row = table[d, a]
            require((r in row) == matches(signs(r, local), cond), (d, r, "signs"))
            if r in row:
                require(row[r][0] == correction(d, a, r), (d, a, r, "correction"))
        density = Fraction(freq[d, a], total)
        require(density == expected, (d, density))
        print(Fraction(4*a, d), d, a, cond, density)
        if verbose:
            print("  residue:t", " ".join(f"{r}:{row[r][0]}" for r in sorted(row)))
    require(Fraction(freq[None], total) == Fraction(9, 256), "residual mass")
    print(f"{total} equally likely sign vectors, residual density 9/256")
    return primes


def direct_shells(p, d, mark, cap):
    """Cross-check one actual witness by full ternary adjugate enumeration."""
    a, b, w, L, R = mark
    for u, v in product(range(d), repeat=2):
        c, rem = divmod(p+a*u*u-w*u*v+b*v*v, d)
        if not rem and (w*u-2*b*v) % d == L and (w*v-2*a*u) % d == R:
            break
    else:
        raise ArithmeticError((p, d, mark, "no polar lift"))
    require(4*a*b-w*w == d and d*c-a*u*u+w*u*v-b*v*v == p, "minors")
    # G = adj(M), G^-1 = M/(2p) bounds every coordinate by Cauchy.
    A, B = 4*b*c-u*u, 4*a*c-v*v
    J, K, T = u*v-2*c*w, u*w-2*b*v, v*w-2*a*u
    box = [isqrt(cap*h//p) for h in (a, b, c)]
    result = Counter()
    for x, y, z in product(*(range(-h, h+1) for h in box)):
        if gcd(x, y, z) != 1:
            continue
        n = A*x*x+B*y*y+d*z*z+2*(J*x*y+K*x*z+T*y*z)
        if n <= cap:
            result[n] += 1
    return result


def samples(table, primes):
    pending = set(table)
    print("Sample pairs only: slope prime residue initial_t t first_excess")
    for p in range(P+1, 2*P, 2):
        if not prime(p):
            continue
        choice = winner(signs(p, primes))
        if choice not in pending:
            continue
        d, a = choice
        t, X, Y = table[choice][p % d]
        initial = min(layer(d, X, a))
        if a == 4 and initial == t:
            # Select a witness for the extra delay in each index-four row.
            continue
        n, rem = divmod(4*p*a+t*t, d)
        require(not rem, (p, "nonintegral target"))
        A, B = (direct_shells(p, d, mark, n) for mark in (X, Y))
        require(A-B == {n: 2} and B[n] == 0, (p, X, Y, n))
        if initial != t:
            e = (4*p*a+initial**2)//d
            require(e < n and A[e] == B[e] == 2, (p, "tied second minimum"))
        print(Fraction(4*a, d), p, p % d, initial, t, n)
        pending.remove(choice)
        if not pending:
            return
    raise ArithmeticError(("missing samples", pending))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", action="store_true", help="print residue corrections")
    check_endpoints()
    data = enumerate_axes()
    qs = check_table(data, parser.parse_args().table)
    samples(data, qs)
    print("PASS: short axes, corrections, CRT densities and sample pairs")
