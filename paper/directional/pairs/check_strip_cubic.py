"""Rational certificate for the logarithmic weights in strip-cubic.md."""
from fractions import Fraction as Q


def require(test):
    if not test:
        raise ArithmeticError("failed rational inequality")


def small_log(x):
    require(1 <= x <= 2)
    u = (x - 1) / (x + 1)
    low = 2 * sum(u ** i / i for i in range(1, 24, 2))
    return low, low + 2 * u ** 25 / (25 * (1 - u * u))


def bounds(x):
    require(x >= 1)
    k = 0
    while x > 2:
        x /= 2
        k += 1
    lo, hi = small_log(x)
    return lo + k * log_two[0], hi + k * log_two[1]


def h_upper(x, y):
    require(0 < x <= y <= b < theta)
    return bounds(y / x)[1] + (1 - theta / b) * bounds((theta - x) / (theta - y))[0]


def down(x):
    return Q(x.numerator * 10 ** 10 // x.denominator, 10 ** 10)


def up(x):
    return -down(-x)


log_two = small_log(Q(2))
eta, theta, a, b, c = Q(999, 1000), Q(1036, 1000), Q(195, 1000), Q(1025, 1000), Q(9989, 10000)

if __name__ == "__main__":
    require(Q(24, 25) < eta < 1 < theta < Q(8, 9) * (eta + Q(1, 6)))
    require(0 < a < c < eta < b < theta)
    require(8 * c + a > 8 and Q(8, 9) < b)
    S = theta / a
    U = S - 1
    require(4 < S < 6 and theta - 3 * a < c)
    lower = down(bounds(U)[0])
    upper = up(h_upper(a, b) + 6 * h_upper(c, b))
    step = (U - 3) / 256
    for i in range(256):
        u = 3 + i * step
        v = u + step
        lower += down(step * bounds(u - 2)[0] / (v - 1) * bounds(U / v)[0])
        upper += up(step * bounds(v - 2)[1] / (u - 1) * h_upper(a, theta - a * u))
    require(lower > Q(148998, 100000) and upper < Q(177631, 100000))
    require(8 / b - 1 + upper / lower < Q(79971, 10000))
    print("scaled lower bound > 1.48998, scaled upper bound < 1.77631")
    print("8/b - 1 + upper/lower < 7.9971 < 8")
