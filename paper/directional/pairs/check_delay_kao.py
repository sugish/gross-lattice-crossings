"""Rational upper bound for Kao (26), k = 8. Run with Python 3, -B -O."""
from fractions import Fraction as Q
from math import factorial


def require(test):
    if not test:
        raise ArithmeticError("failed rational inequality")


def log_bounds(x):
    """Sum 16 odd powers of u=(x-1)/(x+1) and bound the positive tail."""
    require(1 <= x <= 3)
    u = (x - 1) / (x + 1)
    low = 2 * sum(u ** i / i for i in range(1, 32, 2))
    return low, low + 2 * u ** 33 / (33 * (1 - u * u))


def constants():
    h = sum(Q(1, k) for k in range(1, 129))
    l, u = log_bounds(Q(2))
    g0, g1 = h - 7 * u - Q(1, 256), h - 7 * l - Q(1, 258)
    require(0 < g0 < g1 < 1)
    # The ratio of successive terms starting at degree 11 is below 1/12.
    def partial(g):
        return sum(g ** j / factorial(j) for j in range(11))
    require(E0 < partial(g0))
    require(partial(g1) + Q(12, 11) * g1 ** 11 / factorial(11) < E1)
    require(log_bounds(Q(3))[0] > Q(1098, 1000))
    require(log_bounds(Q(3, 2))[0] > Q(4054, 10000))
    require(E1 * (1 - Q(4054, 10000)) < Q(106, 100))


def upper1(u):
    require(0 < u <= 5)
    if u <= 3:
        return 2 * E1 / u
    if u < 4:
        return min(2 * E1 / 3, 2 * E1 * (1 + (u - 3) ** 2 / 4) / u)
    return Q(106, 100)


def upper2(u):
    v = min(u, Q(5))
    require(v > 0)
    g = Q(0)
    if v > 2:
        g = log_bounds(v / 2)[1] + 4 / v - 2 / v ** 2 - Q(3, 2)
    require(0 <= g < Q(1, 2))
    return 8 * E1 ** 2 / (v ** 2 * (1 - 2 * g))


def interval_sum(lo, hi, offset, upper):
    """Upper rectangles, rounded upwards one at a time to control bit sizes."""
    step = (hi - lo) / 1000
    units = 0
    for i in range(1000):
        s = lo + i * step
        u = (offset - (s + step)) / alpha
        term = step * (1 / s - 1 / beta) * upper(u) * 10 ** 9
        units += -(-term.numerator // term.denominator)
    return Q(units, 10 ** 9)


E0, E1 = Q(1781, 1000), Q(1782, 1000)
alpha, delta, beta = Q(1, 12), Q(47, 100), Q(43, 50)

if __name__ == "__main__":
    constants()
    require(0 < alpha < delta < Q(1, 2) < beta < 1 and beta > Q(8, 13))
    lower1 = (2 * E0 * Q(1098, 1000) + 2) / 6
    i1 = interval_sum(alpha, delta, Q(1, 2), upper1)
    i2 = interval_sum(delta, beta, Q(1), upper2)
    bound = 8 / beta - 1 + (i1 + i2 / (E0 * alpha)) / lower1
    require(bound < Q(11981, 1000) < 12)
    print("integral upper bounds in billionths:", int(i1 * 10 ** 9), int(i2 * 10 ** 9))
    print("Kao (26), k=8: upper bound < 11.981 < 12")
