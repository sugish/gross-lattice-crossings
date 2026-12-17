"""Rational bounds for the separate prime-band optimization."""
from fractions import Fraction as Q


def require(condition):
    if not condition:
        raise ArithmeticError("failed comparison")


alpha, theta = Q("0.376"), Q("0.3759")
a, b, c = alpha / 2, Q(1, 5), Q(1, 4)
d = (1 - theta) / 3
z = (1 - 2 * d) / 3

require(a < z < b < d < c < theta < alpha)
require(1 - 2 * theta < c and Q(3, 8) < theta)
require(d - z + a > b and d + 4 * (z - a) < c)
require(1 - 4 * a < c)


def J(x, y):
    """Enclose (2/alpha) log(y(alpha-x)/(x(alpha-y)))."""
    require(a <= x < y < theta)
    t = y * (alpha - x) / (x * (alpha - y))
    h = (t - 1) / (t + 1)
    require(0 < h < 1)
    lower = 4 / alpha * sum(h**j / j for j in range(1, 32, 2))
    remainder = 4 / alpha * h**33 / (33 * (1 - h**2))
    return lower, lower + remainder


def w(x):
    require(a <= x <= theta)
    return 2 / (x * (alpha - x))


def W(x):
    return w(x) - w((1 - x) / 3) / 9


A, B, C = J(a, z), J(z, b), J(d, c)
cost = [2 / a + 5 * A[i] / 9 + 2 * B[i] / 3 + C[i] / 3 for i in (0, 1)]
slope = [1 / a - 2 * A[i] / 9 - B[i] / 3 - C[i] / 3 for i in (1, 0)]
require(Q("11.8853569") < cost[0] <= cost[1] < Q("11.8853570"))
require(Q("4.29") < slope[0] <= slope[1] < Q("4.30"))
require(1 + Q("11.88536") - Q("0.07432") + Q(1, 20000) < Q("12.8111"))

# The two functions in the minimum increase and decrease respectively.
n = 1000
step = (Q(1, 3) - c) / n
total = 0
for i in range(n):
    lo, hi = c + i * step, c + (i + 1) * step
    total += int(10**6 * min(W(lo), W((1 - hi) / 2) / 4))
require(step * total / 10**6 > Q("4.4"))
print("11.8853569 < minimum < 11.8853570, final constant < 12.8111")
print("4.29 < slope < 4.30, triple integral > 4.4")
