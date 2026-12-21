"""Rational bounds in Section 1 of poisson-second-order.md.

These constants give sufficient divergence tests, with no claim of sharpness.
Run with python -B -O paper/directional/pairs/check_poisson_transition.py.
"""

from fractions import Fraction as Q


def log_bounds(x):
    # 2 atanh(z) with the remaining positive terms bounded geometrically.
    if not 1 <= x <= 5:
        raise ArithmeticError("log argument")
    z = Q(x - 1, x + 1)
    low = 2 * sum(z**j / j for j in range(1, 100, 2))
    return low, low + 2 * z**101 / (101 * (1 - z * z))


def verify():
    left, right = "0.29381537334041549", "0.29381537334041550"
    a, b = Q(left), Q(right)

    # f(d) = log(1+d) + d log(1+1 / d) is strictly increasing.
    def f(d, side):
        return log_bounds(1 + d)[side] + d * log_bounds(1 + 1/d)[side]

    lo, hi = log_bounds(Q(2))
    if not f(a, 1) < lo < hi < f(b, 0):
        raise ArithmeticError("root bracket")
    print(f"{left} < d_* < {right}")

    for label, k, left, right in (
        ("c_*", 2, "-0.53165651018201380", "-0.53165651018201376"),
        ("c_* - log 2", 1, "-1.22480369074195911", "-1.22480369074195906"),
    ):
        lower = -log_bounds(1 / (k * a))[1]
        upper = -log_bounds(1 / (k * b))[0]
        if not Q(left) < lower < upper < Q(right):
            raise ArithmeticError(label)
        print(f"{left} < {label} < {right}")


if __name__ == "__main__":
    verify()
