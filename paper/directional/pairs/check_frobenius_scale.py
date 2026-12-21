"""Rational enclosures for the four-denomination optimum, frobenius-cutoff.md.

Run with python -B -O paper/directional/pairs/check_frobenius_scale.py.
The proof there reduces the optimizer to the unique root of (1).
This check certifies the strict inequalities

    0.96430112998259769021 < b_* < 0.96430112998259769023
    0.36329475067749148748 < M_3 < 0.36329475067749148754.

Every operation below is on integers or fractions. The formulas in the
comments give the corresponding finite hand calculation. The numerical
enclosures play no role in proving the optimality of the density w=1.
"""

from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


TERMS = 52


def log_bounds(x):
    """Sum 2 arctanh(z), with a geometric upper bound on the omitted tail."""
    x = Q(x)
    require(1 <= x <= 3, "logarithm outside the certified interval")
    z = (x - 1) / (x + 1)
    a = sum(2 * z ** (2 * i + 1) / (2 * i + 1) for i in range(TERMS))
    j = 2 * TERMS + 1
    return a, a + 2 * z**j / (j * (1 - z**2))


@lru_cache(None)
def rho(x):
    """Dickman density without its constant multiplier, for 0 <= x <= 3."""
    require(0 <= x <= 3, "Dickman argument outside the certified interval")
    if x <= 1:
        return Q(1), Q(1)
    lo, hi = log_bounds(x)
    if x <= 2:
        return 1 - hi, 1 - lo

    # In the integral in section 1 put z=(t-2)/t. The new integrand is
    # log((1+z)/(1-z))/(1-z). The coefficient of z^j equals the sum
    # of 2/h over odd h <= j. After integration it is divided by j+1,
    # so each coefficient in the integrated series is between 0 and 2.
    z = (x - 2) / x
    coeff = total = Q(0)
    for j in range(1, TERMS + 1):
        if j % 2:
            coeff += Q(2, j)
        total += coeff * z ** (j + 1) / (j + 1)
    return 1 - hi + total, 1 - lo + total + 2 * z ** (TERMS + 2) / (1 - z)


# F and G integrate rho(t) and t*rho(t) from zero to x. Integration by
# parts with x*rho'(x)=-rho(x-1) gives the two recursions. Every weight
# in these recursions is nonnegative. Side 0 means lower and 1 upper.
def F(x, side):
    if x <= 1:
        return x
    return x * rho(x)[side] + F(x - 1, side)


def G(x, side):
    if x <= 1:
        return Q(x)**2 / 2
    return (x**2 * rho(x)[side] + F(x - 1, side) + G(x - 1, side)) / 2


def balance(b, side):
    return F(3 * b, side) - 2 * F(3 * b / 2, 1 - side) + F(b, side)


def harmonic_correction(n, degree, sign):
    """Bracket H_n - log(n) - gamma by telescoping rational differences."""
    # A(x) has the coefficients listed below up to the selected degree.
    # Write y=x/(1+x). For x=1/j the target difference is
    # log(1+x)-y = (H_j-log j) - (H_{j+1}-log(j+1)).
    # E(x)=A(x)-A(y)-log(1+x)+y vanishes at zero. Check the sign of
    # (1+x)^(degree+1) E'(x) coefficient by coefficient, then telescope
    # over j >= n. Degree 6 is a lower bound, degree 8 an upper bound.
    a = (0, Q(1, 2), -Q(1, 12), 0, Q(1, 120), 0, -Q(1, 252), 0, Q(1, 240))
    poly = [Q(0)] * (2 * degree + 1)
    for i in range(1, degree + 1):
        for j in range(degree + 2):
            poly[i - 1 + j] += i * a[i] * comb(degree + 1, j)
        for j in range(degree - i + 1):
            poly[i - 1 + j] -= i * a[i] * comb(degree - i, j)
    for j in range(degree):
        poly[1 + j] -= comb(degree - 1, j)
    require(all(sign * c >= 0 for c in poly), "harmonic remainder sign")
    return sum(Q(a[i]) / n**i for i in range(1, degree + 1))


def normalization():
    n = 2**11
    harmonic = sum(Q(1, j) for j in range(1, n + 1))
    lo, hi = log_bounds(Q(2))
    lower = harmonic - 11 * hi - harmonic_correction(n, 8, 1)
    upper = harmonic - 11 * lo - harmonic_correction(n, 6, -1)
    # Round outwards before using the alternating series for exp(-gamma).
    scale = 10**25
    x = Q((lower * scale) // 1, scale)
    y = Q((upper * scale) // 1 + 1, scale)
    require(0 < x <= lower <= upper <= y < 1, "Euler constant bracket")
    return (
        sum((-y) ** j / factorial(j) for j in range(26)),
        sum((-x) ** j / factorial(j) for j in range(27)),
    )


def verify():
    lo = Q("0.9643011299825976902213")
    hi = Q("0.9643011299825976902214")
    require(balance(lo, 0) > 0 > balance(hi, 1), "root bracket")
    require(Q("0.96430112998259769021") < lo < hi < Q("0.96430112998259769023"),
            "reported b interval")

    # At the root, the two probabilities in (1) agree. Thus all terms
    # proportional to b in the two linear pieces cancel. The unnormalized
    # maximum is 4G(3b/2) - 3G(b) - G(3b). Use monotonicity of G.
    c, d = normalization()
    left = 4 * G(3 * lo / 2, 0) - 3 * G(hi, 1) - G(3 * hi, 1)
    right = 4 * G(3 * hi / 2, 1) - 3 * G(lo, 0) - G(3 * lo, 0)
    require(0 < c <= d and 0 < left <= right, "integral bracket")
    require(Q("0.36329475067749148748") < c * left <= d * right
            < Q("0.36329475067749148754"), "reported M_3 interval")
    print("0.96430112998259769021 < b_* < 0.96430112998259769023")
    print("0.36329475067749148748 < M_3 < 0.36329475067749148754")


if __name__ == "__main__":
    verify()
