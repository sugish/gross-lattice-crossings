"""Finite tests for the two return notes. Python standard library, exact integers."""

from functools import cache
from itertools import product
from math import gcd, isqrt


def check(actual, expected):
    if actual != expected:
        raise ArithmeticError((actual, expected))


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def divmod_monic(poly, divisor):
    p = list(poly)
    q = [0] * max(0, len(poly) - len(divisor) + 1)
    for i in reversed(range(len(q))):
        q[i] = p[i + len(divisor) - 1]
        for k, c in enumerate(divisor):
            p[i + k] -= q[i] * c
    return q, p[:len(divisor) - 1]


@cache
def cyclotomic(n):
    poly = [-1] + [0] * (n - 1) + [1]
    for d in divisors(n)[:-1]:
        poly, rem = divmod_monic(poly, cyclotomic(d))
        check(any(rem), False)
    return poly


def vanishes(histogram):
    """Test sum_i histogram[i]*exp(2*pi*i*sqrt(-1)/length) == 0."""
    return not any(divmod_monic(histogram, cyclotomic(len(histogram)))[1])


def form(a, b, u, x, y):
    return b*x*x - 2*u*x*y + a*y*y


def low_frequencies():
    # Linear algebra modulo d without using the rank-one Gauss reduction.
    for d in (3, 5, 7, 9, 15, 21, 25, 27):
        hist = [0] * d
        blocks = 0
        for a, b, u in product(range(d), repeat=3):
            if (a*b - u*u) % d or gcd(a, b, u, d) != 1:
                continue
            blocks += 1
            for x, y in product(range(d), repeat=2):
                hist[form(a, b, u, x, y) % d] += 1
        check(sum(hist), d*d*blocks)
        if isqrt(d)**2 == d:
            # The primitive additive sum vanishes at every unit argument.
            check(vanishes([int(gcd(j, d) == 1) for j in range(d)]), True)
        else:
            # A unit multiplier (including inverse two) preserves vanishing.
            check(vanishes(hist), True)
        print(f"primitive residue blocks mod {d}: {blocks}")


def completion():
    # Include non-squarefree determinants and examples where neither diagonal
    # is a unit. Compare complete phases by exact cyclotomic reduction.
    cases = 0
    for a, b, u in [(6, 4, 3), (2, 14, 1), (6, 14, 3), (18, 20, 15)]:
        D = a*b-u*u
        ex, ey = next((x, y) for x, y in product(range(D), repeat=2)
                      if gcd(form(a, b, u, x, y), D) == 1)
        A = form(a, b, u, ex, ey)
        for d in divisors(D)[1:]:
            k = D // d
            for j in (1, 2, d - 1):
                t = j * pow(2*A, -1, d) % d
                for r in range(D):
                    hist = [0] * D
                    for s in range(D):
                        hist[(r*s+k*t*s*s) % D] += 1
                    if r % k == 0:
                        phase = -pow(2*j, -1, d)*A*(r//k)**2 % d
                        for s in range(d):
                            hist[k*((t*s*s+phase) % d)] -= k
                        # A dual point with a nonzero lattice translation.
                        x, y = 2*r*ex + a-u, 2*r*ey + u-b
                        check(form(a, b, u, x, y) % D,
                              (-4*k*k*2*j*phase) % D)
                    check(vanishes(hist), True)
                    cases += 1
    print(f"completed quadratic sums: {cases}")


def shell(p, cap):
    """Enumerate by bounding M via cofactors of G, with no parity sieve."""
    check(all(p % q for q in range(2, isqrt(p) + 1)), True)
    check(0 < cap < p and cap**3 >= (2*p)**2, True)
    n = 2*p
    # If diag G <= cap, M_ii <= cap^2/n by Hadamard on pairs in G.
    # Every two-by-two principal minor in M is >= n/max M_ii.
    top = cap*cap // n
    low = (n + top - 1) // top
    entries = [a for a in range(2, top + 1, 2) if a*top >= low]
    count = weighted_twice = 0
    parity = [0, 0, 0, 0]
    for a, b in product(entries, repeat=2):
        if a*b < low:
            continue
        u0 = isqrt(a*b - low)
        x0, y0 = isqrt(a*top - low), isqrt(b*top - low)
        for u in range(-u0, u0 + 1):
            D = a*b-u*u
            if D > cap:
                continue
            for x, y in product(range(-x0, x0 + 1), range(-y0, y0 + 1)):
                ell, rem = divmod(n + form(a, b, u, x, y), D)
                if rem or ell % 2 or ell > top:
                    continue
                diag = b*ell-y*y, a*ell-x*x, D
                if max(diag) > cap:
                    continue
                check(len(set(diag)), 3)
                check(all([x*y-u*ell, u*y-b*x, u*x-a*y]), True)
                count += 1
                if u % 2:
                    odd = 1 + x % 2 + y % 2
                    weighted_twice += 6 // odd
                    parity[2*(x % 2) + y % 2] += 1
                    check(gcd(a, b, u), 1)
    check(weighted_twice, 2*count)
    check(count % 24, 0)
    print(f"p={p}, cap={cap}: matrices {count}, odd u by x,y parity {parity}")
    return count


if __name__ == "__main__":
    low_frequencies()
    completion()
    check(shell(10007, 860), 192)
    check(shell(20011, 1300), 48)
