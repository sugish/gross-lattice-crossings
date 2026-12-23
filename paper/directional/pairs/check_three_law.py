"""Finite arithmetic checks for a three-dimensional sign experiment.

Run with Python 3.10+ and -B -O. The CRT examples condition on a particular
thin lattice. The envelope checks use rational samples of a continuous
parameter, independently of the CRT examples. No Haar integral, error
estimate or asymptotic is certified here.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import factorial, perm, prod


def check(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def normal_test(primes):
    """Zero shift, x=1, closed Euclidean ball, the first m odd primes.

    Write P=prod p and L=diag(1/P,1/P,P^2) Z^3. For radius u defined by
    (4*pi/3)*M*u^3=1, we check 1/P < u < P using 3 < pi < 4.
    The horizontal covering radius is 1/(sqrt(2)*P). Every nonzero
    normal sum has distance at least P, so normal residues suffice.
    """
    P, M = prod(primes), 2 ** (len(primes) - 1)
    check(Q(16 * M, 3 * P**3) < 1 < 4 * M * P**3, "radius bounds")
    # Count horizontal lifts independently by enumerating the nonzero
    # triples in each finite field, retaining only the third coordinate.
    weights = [
        Counter(z for x, y, z in product(range(p), repeat=3) if x or y or z)
        for p in primes
    ]
    # Fix the first sign positive. Evaluate all M sign classes directly.
    rows = [(P // primes[0],) + tuple(e * (P // p) for e, p in zip(word, primes[1:]))
            for word in product((-1, 1), repeat=len(primes) - 1)]
    hist = Counter()
    for residues in product(*weights):
        hits = sum(sum(c * z for c, z in zip(row, residues)) % P == 0 for row in rows)
        check(hits == (0 if any(residues) else M), "unexpected normal relation")
        hist[hits] += prod(w[z] for w, z in zip(weights, residues))
    total = hist.total()
    B = prod(Q(p**2 - 1, p**3 - 1) for p in primes)
    check(total == prod(p**3 - 1 for p in primes), "lift counts")
    check(Q(hist[M], total) == B, "perfect score")
    for r in range(2, 7):
        check(r <= M, "too few labels")
        moment = sum(weight * perm(hits, r) for hits, weight in hist.items())
        check(Q(moment, total * perm(M, r)) == B, ("factorial moment", r))
    print(f"m={len(primes)} M={M} normal tuples={P} perfect={B} orders 2..6 OK")


def sign(value):
    return (value > 0) - (value < 0)


def envelope_checks():
    """Set C=2*lambda, modeled on 2^r/(m log m), with natural logs.

    Put f(t)=(1+t)log(1+t)-t log t. For t=lambda and 0<=w<=1,
      g(w) = integral_w^1 log(C/y) dy + integral_0^w log(1+t/y) dy
           = (1-w)(1+log C) + (t+w)log(t+w) - t log t.
    The chord from g(0)=1+log C to g(1)=f(t) majorizes g by convexity.
    We test the chord directly by exponentiating, with t=a/b, w=i/N
    and logs multiplied by b*N. All bases and exponents become integers.

    Define J(C)=C for C<=1 and 1+log C otherwise. Since 1+log C<=C,
    max{J(C), f(t)} bounds the two endpoints. The signs of f(t)-log 4
    and J(C)-log 4 are computed separately. The former changes at t=1,
    the latter at t=2/e (e<4 ensures log 4>1).
    """
    # After 1/n! the ratio of successive terms is at most 1/(n+1).
    n = 22
    lower = sum(Q(1, factorial(j)) for j in range(n+1))
    upper = lower + Q(1, n * factorial(n))
    lo, hi = Q("0.73575888234288464"), Q("0.73575888234288465")
    check(2 < lower < upper < 4 and lo < 2/upper < 2/lower < hi, "2/e bracket")
    grid = (Q(1, 32), Q(1, 4), Q(1, 2), Q(3, 5), Q(7, 10), Q(147, 200),
            Q(92, 125), Q(3, 4), Q(1), Q(2), Q(4), Q(8))
    N = 16
    for t in grid:
        a, b = t.numerator, t.denominator
        for i in range(N+1):
            A = a*N + i*b
            left = A**A
            right = N**A * a**(a*(N-i)) * (a+b)**(i*(a+b))
            check(left == right if i in (0, N) else left < right, ("chord", t, i))
        sf = sign((a+b)**(a+b) - 4**b * a**a * b**b)
        check(sf == sign(t-1), ("f crossing", t))
        C = 2*t
        if C <= 1:
            sj = -1
        else:
            sj = sign(C*lower-4)
            check(sj == sign(C*upper-4), ("ambiguous J sign", t))
        check(t < lo or t > hi, ("threshold precision", t))
        check(max(sf, sj) == sign(t-hi), ("envelope crossing", t))
    print(f"envelope OK: {len(grid)*(N+1)} chord checks, {len(grid)} threshold checks")
    print("0.73575888234288464 < 2/e < 0.73575888234288465")


if __name__ == "__main__":
    for m in (4, 5):
        normal_test((3, 5, 7, 11, 13)[:m])
    envelope_checks()
