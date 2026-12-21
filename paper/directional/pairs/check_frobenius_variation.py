"""Exact intervals for the fixed and optimized quadratic coefficients.

Run beside check_frobenius_scale.py with python -B -O. The function values
and their derivatives use the normalization c = exp(-gamma) divided out.
"""

from fractions import Fraction as Q
from itertools import product

from check_frobenius_scale import F, G, balance, require, rho


B = (Q("0.96430112998"), Q("0.96430112999"))
T = (Q("0.283575"), Q("0.283578"))
ZERO = (Q(0), Q(0))


def linear(*terms):
    return tuple(sum(a * v[i if a >= 0 else 1 - i] for a, v in terms) for i in (0, 1))


def divide(v, w):
    require(w[0] > 0, "positive denominator required")
    values = [x / y for x, y in product(v, w)]
    return min(values), max(values)


def profile(shift):
    # At x = k*b - shift, H(x) = x F(x) - G(x) is increasing.
    # The coefficients of the triangle annihilate the affine terms.
    f, h = [], []
    for k in (1, Q(3, 2), 3):
        args = linear((k, B), (-1, shift))
        require(0 < args[0] <= args[1] < 3, "knot argument")
        f.append(tuple(F(x, i) for i, x in enumerate(args)))
        h.append(tuple(x * F(x, i) - G(x, 1 - i) for i, x in enumerate(args)))
    g = linear((3, h[0]), (-4, h[1]), (1, h[2]))
    gt = linear((-3, f[0]), (4, f[1]), (-1, f[2]))
    gb = linear((3, f[0]), (-6, f[1]), (3, f[2]))
    return g, gt, gb


def density(k, shift=ZERO):
    # rho decreases on the positive half-line.
    x, y = linear((k, B), (-1, shift))
    require(0 < x <= y < 3, "density argument")
    return rho(y)[0], rho(x)[1]


def multiply(v, w):
    values = [x * y for x, y in product(v, w)]
    return min(values), max(values)


def inside(v, a, b):
    require(Q(a) < v[0] <= v[1] < Q(b), f"interval outside ({a}, {b})")


def verify():
    require(balance(B[0], 0) > 0 > balance(B[1], 1), "scale bracket")
    g0, _, _ = profile(ZERO)
    for i, x in enumerate(T):
        g, gt, _ = profile((x, x))
        num = linear((x, gt), (-1, g), (1, g0))
        require(num[0] > 0 if i == 0 else num[1] < 0, "peak bracket")
    g1, gt1, gb = profile(T)
    g2, gt2, _ = profile(linear((2, T)))
    j = divide(linear((1, g2), (-2, g1), (1, g0)), tuple(x * x for x in T))
    # The derivative in b vanishes at shift zero by optimality.
    k = divide(gb, T)
    d = linear((-3, density(1)), (9, density(Q(3, 2))), (-9, density(3)))
    inside(j, "-0.30", "-0.29")
    inside(k, "1.16", "1.18")
    inside(d, "2.12", "2.14")
    adjusted = linear((1, j), (1, divide(tuple(x * x for x in k), d)))
    inside(adjusted, "0.34", "0.36")
    # Scaled derivatives at the peak. beta and tau are unscaled.
    r, s, u = [density(x, T) for x in (1, Q(3, 2), 3)]
    minus_ptt = divide(linear((-3, r), (4, s), (-1, u)), T)
    pbt = divide(linear((-3, r), (6, s), (-3, u), (-1, k)), T)
    half_jt = divide(linear((1, divide(linear((1, gt2), (-1, gt1)), T)), (-1, j)), T)
    beta = divide(linear((-1, k)), d)
    tau = divide(linear((1, multiply(pbt, beta)), (-1, half_jt)), minus_ptt)
    inside(beta, "-0.56", "-0.54")
    inside(tau, "0.19", "0.21")
    print("0.283575 < t_* < 0.283578")
    print("-0.30 < J/c < -0.29, 0.34 < adjusted J/c < 0.36")
    print("-0.56 < beta < -0.54, 0.19 < tau < 0.21")


if __name__ == "__main__":
    verify()
