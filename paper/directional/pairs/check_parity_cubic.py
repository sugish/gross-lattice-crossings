"""Certificates for unequal-parity-cubic.md. Python 3.8+, no dependencies."""

from math import comb, gcd, prod

from check_unequal_parity import (
    check, exact, label, plane_shell, rem, trial_prime, value,
)


# Ascending coefficients of 768 P(r), for D = 1.
F = [-816, -1320, -4339, -4510, -4099, 1144, -5096, 0, 2704]
CLASSES = {451: 1, 35: 5, 163: 13, 67: 17}


def parameters(r, D=1):
    k, W = r*r, r*r-1
    b = exact(4*k-7, 3)
    d = 4*k*b-W*W
    e = d-D
    n = exact(39*r+11, 8)
    m = n*r+2
    u = exact(d, 2)-m
    p = exact(d*e-u*u, 4)
    A = exact(3*r+5, 2)
    check(n % 4 == 0 and m % 4 == 2 and exact(d, 4) % 4 == 3, "parities")
    check(768*p == value(F, r)-192*d*(D-1), "prime polynomial")
    label(d, u, e, 1, 0, 1, p)
    label(d, r*u, k*e, r*A, W, k, p)
    # A direct evaluation of the norm at (x,0,1).
    x = exact(r+5, 4)
    X = 2*k*x-r*A
    L = exact(d*X*X-2*r*u*X*W+k*e*W*W+4*k*p, 4*k*k)
    check(768*(k*e-L) == 48*r**3+2947*k+1566*r+8699+256*(k-7)*(D-1),
          "exterior norm")
    return k, d, e, u, A, W, p, L


def polynomial_checks():
    for s, c in CLASSES.items():
        # P(s+576t) is integral and constant modulo 24 coefficientwise.
        coeffs = [exact(sum(F[j]*comb(j, i)*s**(j-i)*576**i
                            for j in range(i, 9)), 768) for i in range(9)]
        check([a % 24 for a in coeffs] == [c]+[0]*8, "progression")
        check(gcd(s*coeffs[0], (s+576)*sum(coeffs)) == 1, "fixed divisor")
        # After clearing denominators the two polynomial identities in
        # parameters() have degree <= 10 in r and are affine in D.
        for t in range(11):
            for D in (1, 5):
                parameters(s+576*t, D)
    print("integral prime polynomials modulo 24 and norm identities verified")

    a = [0, 1]
    check(F[-1] % 7 != 0, "degree")
    for i in range(1, 9):
        # Seventh power in F_7[T]/(F) by direct exponent dilation.
        b = [0]*(7*len(a))
        b[::7] = a
        a = rem(b, F)
        if i == 4:
            check(a == [0, 2, 2, 2, 5, 2, 4], "fourth Frobenius iterate")
            f, g = F, a[:]
            g[1] -= 1
            while g:
                f, g = g, rem(f, g)
            check(len(f) == 1, "proper factors")
    check(a == [0, 1], "eighth Frobenius iterate")
    print("degree 8 irreducible modulo 7")

    check(F[7] == 0 and F[8] == 52**2, "leading terms")
    check(2*F[8]*F[3]-F[6]*F[5] == -2**8*3*13**3*11, "square obstruction")
    check((73-10)**2 > 49*73, "Weil cutoff")
    primes = [l for l in range(5, 73) if trial_prime(l)]
    for l in primes:
        signs = {pow(value(F, r)*pow(768, -1, l), (l-1)//2, l)
                 for r in range(1, l)}
        check({1, l-1} <= signs, f"missing sign at {l}")
    print(f"both Legendre signs for nonzero arguments at all {len(primes)} primes 5 to 71")


def example():
    r = 111043
    k, d, e, u, A, W, p, L = parameters(r)
    check(r % 576 == 451 and p % 24 == 1 and trial_prime(r), "prime progression")
    # Every prime divisor of p is 1 modulo the product of these distinct
    # primes, by considering the order of 2 modulo that divisor.
    factors = [7069079, 2470745701, 422487239]
    check(len(set(factors)) == len(factors) and prod(factors)**2 > p, "size")
    check(pow(2, p-1, p) == 1, "power")
    for q in factors:
        check(trial_prime(q), "factor primality")
        check(gcd(pow(2, exact(p-1, q), p)-1, p) == 1, "Pocklington gcd")

    check(0 < 2*u < e < d < L < k*e < p, "norm ordering")
    check(16*p > d*d and 4*k*p > d*d, "minima and transverse cost")
    check(4*p > k*k*e, "absolute height at least two")
    x = exact(r+5, 4)
    # For z=1 and y=0 this is 2kd times the positive rounding error.
    error = 2*k*d*x-r*(A*d+u*W)
    check(0 < error < k*d and k-W == 1, "nearest lift")
    check(error*error+4*k*p*(d+W*W) == 4*k*k*d*L, "completed square")
    counts = (2+plane_shell(d, r*u, k*e, L), plane_shell(d, u, e, L))
    check(counts == (2, 0), "primitive counts at the threshold")
    print(f"r = {r}, p = {p}, minima = {d}, {e}")
    print(f"first X excess = {L} (2 versus 0), plane obstruction = {k*e}")


if __name__ == "__main__":
    polynomial_checks()
    example()
