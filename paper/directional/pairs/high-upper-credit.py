"""Exact endpoints and integrated costs for high-upper-credit.md."""

from fractions import Fraction as Q


def require(statement):
    if not statement:
        raise ArithmeticError("failed comparison")


def log_bound(t):
    require(t > 1)
    x = (t - 1) / (t + 1)
    return 2 * (sum(x**k / k for k in range(1, 32, 2))
                + x**33 / (33 * (1 - x**2)))


def cost(s, t):
    return 2 / theta * log_bound(t * (theta - s) / (s * (theta - t)))


theta = Q("0.3759")
a = theta / 2
z, b, d, c = map(Q, ("0.194643", "0.200003", "0.208031", "0.250003"))
h = Q("0.000001")
end = 1 + h
require(a < z < b < d < c < Q("0.25001"))
require(3*d + 4*h < 1 - theta)
require(end/4 + 2*h < c)
require(end/5 + 2*h < b)
require(3*z + 4*h + 2*d < 1)
require(end - 4*a < Q("0.24821") < c)
require(Q("0.249875") + Q("0.24821") < Q("0.499625"))
require(Q("0.249875") < 2*a)
require(2*Q("0.249875") - a < Q("0.499625"))
bound = 2/a + Q(5, 9)*cost(a, z) + Q(2, 3)*cost(z, b) + cost(d, c)/3
require(bound < Q("11.8908"))
require(1 + Q("11.8908") - Q("0.07432") + Q(1, 20000) < Q("12.817"))
print("cutoffs verified, cost < 11.8908, final constant < 12.817")
