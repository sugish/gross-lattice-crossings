"""Distinguish the two edge laws using outward integer and rational bounds.

Run with python -B -O check_edge_shift.py. Standard library only.
See joint-extreme-shift.md for the reduction and the infinite tail.
"""

from fractions import Fraction as Q
from math import isqrt, prod


SCALE = 10**10
K = 4**4
FIXED = (3, 5, 11, 31, 59, 79)


def jacobi(a, n):
    """Odd positive denominator, including n=1."""
    if n <= 0 or n % 2 == 0:
        raise ValueError(n)
    a %= n
    s = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                s = -s
        if a % 4 == n % 4 == 3:
            s = -s
        a, n = n % a, a
    return s if n == 1 else 0


def l_interval(D):
    """Sum 16 periods with outward rounding, then use partial summation."""
    m = abs(D)
    if m % 4 or (D > 0 and isqrt(D)**2 == D):
        raise ValueError(D)
    partial = mx = 0
    lo = hi = 0
    for n in range(1, m, 2):
        s = jacobi(D, n)
        if s:
            partial += s
            mx = max(mx, abs(partial))
            for j in range(16):
                den = n + j*m
                lo += (s*SCALE) // den
                hi -= (-s*SCALE) // den
    if partial:
        raise ArithmeticError((D, partial))
    err = Q(mx, 16*m)
    lo, hi = Q(lo, SCALE) - err, Q(hi, SCALE) + err
    if not 0 < lo <= hi:
        raise ArithmeticError((D, lo, hi))
    return lo, hi


def sqrt_down(r):
    return Q(isqrt((r.numerator*SCALE*SCALE)//r.denominator), SCALE)


def omega(n):
    f, t = 0, 2
    while t*t <= n:
        if n % t == 0:
            f += 1
            while n % t == 0:
                n //= t
        t += 1
    return f + (n > 1)


def prefactor(k):
    w = {3: Q(8, 3), 7: Q(4)}.get(k % 8, Q(2))
    fixed = prod(Q(q, q-jacobi(-k, q)) for q in FIXED)
    return (2**omega(k)-2)*w*fixed/k**4


def interval(k):
    # Factors at 2 are already absent from both Kronecker L-series.
    # Only the negative discriminant may have a factor at 3 to remove.
    a, b = l_interval(-4*k)
    c, d = l_interval(24*k)
    remove3 = 1 - Q(jacobi(-k, 3), 3)
    lo = sqrt_down(a*remove3/d)
    hi = sqrt_down(b*remove3/c*Q(13, 12)) + Q(1, SCALE)
    return lo, hi*Q(29, 28)


def main():
    if prod(Q(q, q-1) for q in FIXED) >= Q(9, 4):
        raise ArithmeticError("fixed-prime bound")
    lower, upper = Q(0), Q(0)
    for k in range(2, K+1):
        s = jacobi(-k, 7)
        if not s or isqrt(6*k)**2 == 6*k or omega(k) < 2:
            continue
        a, b = interval(k)
        c = prefactor(k)
        lower += c*(a if s == 1 else -b)
        upper += c*(b if s == 1 else -a)
    err = Q(42, 4**9)
    low, high = lower-err, upper+err
    if not 0 < low <= high:
        raise ArithmeticError((float(low), float(high)))
    def down(t):
        return (10**7 * t.numerator)//t.denominator
    print("D =", "(24*pi/63) times the difference of edge means")
    print(f"{down(lower)}/10^7 < D_256 < {-down(-upper)}/10^7")
    print(f"Tail < {err}")
    print(f"{down(low)}/10^7 < D < {-down(-high)}/10^7")


if __name__ == "__main__":
    main()
