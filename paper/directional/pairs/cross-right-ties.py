"""Exact constants and counting coefficients for cross-right-ties.md."""
from fractions import Fraction as Q
from math import comb


def require(condition):
    if not condition:
        raise ArithmeticError("failed comparison")


for m in range(2, 6):
    for k in (1, 2):
        if 1 <= m - k <= 3:
            require(Q(k, m) * comb(m, k) == comb(m - 1, k - 1))

alpha, theta = Q("0.376"), Q("0.3759")
a, nu = alpha / 2, 1 - 2 * theta
require(1 + 2 / a - Q("0.07432") + Q(1, 20000) < Q("11.5641"))
require(Q("0.251") + Q("0.1249375") < Q("0.499625"))


def w(t):
    require(a <= t <= theta)
    return 2 / (t * (alpha - t))


def low(t):
    return max(0, w(t) - w((1 - t) / 2) / 4)


def high(t):
    return max(0, w(t) - 4 * w(1 - 2 * t))


steps = 10000
width = (Q(1, 3) - nu) / steps
total = 0
for i in range(steps):
    lo, hi = nu + i * width, nu + (i + 1) * width
    total += int(10**6 * min(w(lo), w((1 - hi) / 2) / 4))
require(width * total / 10**6 > Q("4.94"))

x, y = Q("0.3121"), Q("0.32")
s, t, shift = Q("0.3001"), Q("0.307"), Q("0.024")
require(nu < s < t < x < y < s + shift < t + shift < Q(1, 3))
require(Q("0.36") <= 1 - 2 * y < 1 - 2 * x < theta)
require(Q("0.36") <= 1 - shift - 2 * t < 1 - shift - 2 * s < theta)
require(low(x) > 54 and low(s) > 32 and low(s + shift) > 32)
require(high(Q("0.36")) > Q(27 + 32, 2))
require(Q("4.94") + 27 * (y - x) + 32 * (t - s) > 1 / a)
print("tie coefficients verified, corrected constant < 11.5641")
print("first triple mass > 4.94, combined mass > 1/0.188")
