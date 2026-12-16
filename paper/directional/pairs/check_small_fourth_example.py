"""Integer certificate for small-fourth-example.md. Python 3.8+."""

from fractions import Fraction
from math import gcd, isqrt, prod

from check_unequal_parity import check, exact, label, plane_shell, trial_prime


def certify(p):
    a = 15182923513
    b = 406477228290037
    c = 43401213113877420577465229589513065491
    primes = {6959, 90907, 124183}
    check(all(trial_prime(q) for q in primes), "base primes")
    for n, factors in [(a, {6959, 90907}), (b, {a}), (c, {124183, b}), (p, {c})]:
        check(factors <= primes and prod(factors)**2 > n, "known part")
        check(pow(2, n-1, n) == 1, "Pocklington power")
        for q in factors:
            check(gcd(pow(2, exact(n-1, q), n)-1, n) == 1, "Pocklington gcd")
        primes.add(n)


def corrections(p, h):
    # Enclose x = (48p/169)^(1/8) and subtract each term before rescaling.
    S = 10**52
    v = 48*p*S**8
    i = isqrt(isqrt(isqrt(v//169)))
    check(169*i**8 <= v < 169*(i+1)**8, "eighth root")
    x, y = Fraction(i, S), Fraction(i+1, S)
    lo, hi = Fraction(13, 3)*x**6-h, Fraction(13, 3)*y**6-h
    for power, coeff, scale in [(4, Fraction(1, 3), 3), (3, Fraction(11, 6), 1),
                                (2, Fraction(37, 156), 1)]:
        check(0 < lo <= hi, "positive remainder")
        a, b = scale*lo/y**power, scale*hi/x**power
        m = int(10**14*a)
        check(m < 10**14*a <= 10**14*b < m+1, "decimal enclosure")
        print(f"power {power}: ({m}, {m+1}) / 10^14")
        lo -= coeff*y**power
        hi -= coeff*x**power


def example():
    r = 63703
    check(trial_prime(r) and r == 48*1327+7, "index")
    k, W, A = r*r, r*r-1, exact(3*(r+1), 2)
    d = exact(13*k*k+2*k-3, 3)
    e, u = d-8, exact(d, 2)-r-1
    p = exact(d*e-u*u, 4)
    check(p == 954826688505303252704235050969287440803, "input")
    certify(p)
    label(d, u, e, 0, 0, 1, p)
    label(d, r*u, k*e, r*A, W, k, p)
    L = exact(12*k*d-10*r**3-93*k-8*r+15, 12)
    check(0 < 2*u < e < d < L < k*e < p, "ordering")
    check(4*k*p > d*d and 4*p > k*L and 16*p > d*d, "transverse costs")
    j = exact(r+5, 4)
    err = 2*k*d*j-r*(A*d+u*W)
    check(abs(err) < k*d, "unique nearest integer")
    check(err**2+4*k*p*(d+W*W) == 4*k*k*d*L, "exterior norm")
    counts = (2+plane_shell(d, r*u, k*e, L), plane_shell(d, u, e, L))
    check(counts == (2, 0), "primitive counts")
    print(f"r={r}, p={p}, d={d}, e={e}")
    print(f"h_X={L}, counts={counts}, ke={k*e}")
    corrections(p, L)


if __name__ == "__main__":
    example()
