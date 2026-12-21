"""Check the shifted-lattice area over a full period with stock Python 3.10+.

Run from the repository root:
    python -B -O paper/directional/pairs/check_marked_farey.py

The boundary test independently solves for all active horizontal translates
using integers, including when the height is zero. The area tests use floats.
"""

from fractions import Fraction
from functools import cache
from math import asin, ceil, fsum, gcd, isqrt, pi, sqrt


def check(ok, *where):
    if not ok:
        raise ArithmeticError(where)


def pairs(U, V):
    """Consecutive denominators for T=U/V>1."""
    Q = (U-1)//V
    for b in range(1, Q+1):
        for d in range(Q+1-b, Q+1):
            if gcd(b, d) == 1:
                yield b, d


def weight(U, V, b, d):
    """The radicand is computed as an integer ratio, including exact 1."""
    return pi + 2*asin(sqrt(((U-b*V)*(U-d*V))/(b*d*V*V)))


@cache
def area(r):
    """Evaluate the area A(r) by summing over ordered coprime pairs."""
    check(0 < r < Fraction(1, 2), r)
    U, V = r.denominator, 2*r.numerator
    return fsum(weight(U, V, b, d) for b, d in pairs(U, V))


def active(r, x, h):
    """Independently test y^2=h, without any Farey denominator cutoff."""
    # Use a common denominator D for r+m+nx. For each signed n choose the
    # smallest absolute numerator modulo D, thus checking every integer m.
    D = r.denominator*x.denominator
    R = r.numerator*x.denominator
    X = x.numerator*r.denominator
    H, K = h.numerator, h.denominator
    check(H >= 0, r, x, h)
    if not H:
        # At height zero the expression is periodic in n.
        indices = range(x.denominator)
    else:
        # Larger |n| cannot tie or improve the reference norm.
        M = isqrt(R*R*K//(D*D*H))
        indices = range(-M, M+1)
    hits = []
    for n in indices:
        rem = (R+n*X) % D
        diff = K*(min(rem, D-rem)**2 - R*R) + H*(n*D)**2
        check(diff >= 0, "shorter shift", r, x, h, n)
        if n and diff == 0:
            hits.append(n)
    return hits


def check_arcs(T):
    Q = ceil(T)-1
    U, V = T.numerator, T.denominator
    r = 1/(2*T)
    # Generate and sort the actual fractions. Do not use a Farey recurrence.
    fs = sorted({Fraction(a,b) for b in range(1, Q+1) for a in range(b+1)})
    ab = [(l.denominator, h.denominator) for l, h in zip(fs, fs[1:])]
    check(sorted(ab) == list(pairs(U,V)), "denominator pairs", T)
    for l, h in zip(fs, fs[1:]):
        b, d = l.denominator, h.denominator
        check((h-l)*b*d == 1, T, l, h)
        cut = l + (h-l)*(T-b)/(2*T-b-d)
        A, B = 1/(b*T), 1/(d*T)
        left = (cut-l)*(A-(cut-l))
        right = (h-cut)*(B-(h-cut))
        check(left == right and (left == 0) == (b+d == T), T, l, h)
        hits = active(r, cut, left)
        if left:
            check(hits == [-b, d], "crossing", T, l, h, hits)
        for end, width, n in [(l, A, -b), (h, B, d)]:
            active(r, end, Fraction(0))
            t = abs(cut-end)/2
            hits = active(r, (cut+end)/2, t*(width-t))
            check(hits == [n], "arc interior", T, l, h, hits)
        arc_integral = 2*(asin(sqrt((cut-l)/A)) + asin(sqrt((h-cut)/B)))
        check(abs(arc_integral-weight(U,V,b,d)) < 5e-13, "integral", T, l, h)
    return len(ab)


def main():
    # Cases exactly on, below, and above changes in the active denominators.
    ts = sorted({Fraction(u,v) for v in range(1, 6) for u in range(v+1, 18*v+1)}
                | {Fraction(n*100+eps,100) for n in range(2,19) for eps in (-1,1)})
    print("parameters and Farey intervals:", len(ts), sum(map(check_arcs, ts)))
    for n in (3, 5, 7, 11, 17):
        for j in range(1,n//2+1,2):
            r = Fraction(2*n-j,4*n)
            check(abs(area(r) - 4*asin(sqrt(n/(2*n-j)))) < 5e-13, "large offset", n, j)
    errors = []
    for n in range(3, 301):
        J = sum(gcd(x,y,n) == 1 for x in range(n) for y in range(n))
        vals = [(j, area(Fraction(j,n))) for j in range(1,(n+1)//2)]
        for obs, mul in [(fsum(A for _,A in vals), n*n-gcd(n,2)**2),
                         (fsum(A for j,A in vals if gcd(j,n)==1), J)]:
            errors.append(abs(6*obs/(pi*mul)-1))
            check(errors[-1] < 5e-13, "area sum", n, obs, mul)
    print("two area identities, N=3..300:", len(errors), "tests with relative error < 5e-13")
    for N in (12,20):
        for j in range(1,N//4,2):
            J = sum(gcd(x,y,N) == 1 for x in range(N) for y in range(N))
            mass = 2*area(Fraction(N//2-j,N))/(pi*J/6)
            print(f"N={N} ratio={Fraction((N//2-j)**2,j*j)} mass={mass:.10f}")


if __name__ == "__main__":
    main()
