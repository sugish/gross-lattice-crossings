"""Rational upper sums for the two Type II intervals. See strip-edge-margin.md."""

from fractions import Fraction as F


B, Q, R = F(3, 20), F(7, 20), F(3, 8)
C, HALF = (1-B)/2, F(1, 2)
N, SCALE = 1024, 10**12


def log_upper(r):
    z = (r-1)/(r+1)
    if not 0 <= z < 1:
        raise ArithmeticError("logarithm outside the majorant range")
    return 2*(sum(z**k/k for k in range(1, 23, 2))
              + z**23/(23*(1-z*z)))


def upper(lo, hi, numerator):
    """Numerator bound on [x,y] divided by the endpoint minimum of s(1-s)."""
    if not 0 < lo < hi < 1:
        raise ArithmeticError("empty or invalid integration interval")
    h = (hi-lo)/N
    total = 0
    for j in range(N):
        x = lo+j*h
        y = x+h
        v = SCALE*numerator(x, y)/min(x*(1-x), y*(1-y))
        total += -(-v // 1)
    return h*total/SCALE


def losses():
    if not (F(1, 7) < B < F(1, 6) and F(1, 3) < Q < R < C
            and C < 1-R-B < HALF == 1-Q-B
            and 2*Q == 1-2*B and 2*B < Q):
        raise ArithmeticError("check the order of breakpoints")
    d3 = 2*(
        upper(F(1, 3), Q, lambda x, y: log_upper(y/(1-2*y)))
        + upper(R, HALF, lambda x, y: log_upper(Q/(1-y-Q)))
        + upper(R, C, lambda x, y: log_upper(y*(1-x-R)/(R*(1-2*y))))
        + upper(C, 1-R-B, lambda x, y: log_upper((1-x-B)*(1-x-R)/(R*B)))
    )

    def pair(x, y):
        return log_upper((y-B)/B)

    d3 += upper(2*B, Q, pair) + upper(R, C, pair)

    def four(x, y):
        return pair(x, y)*log_upper(Q*(1-x-B)*(1-x-R)/(B*R*(1-y-Q)))

    d4 = upper(2*B, Q, four) + upper(R, C, four)
    u = 1-5*B
    v = (HALF-3*B)/u
    d5 = u**4*(F(7, 8)+80*v**3)/(24*120*B**4*(1-4*B))
    d6 = 25*(1-6*B)**5/(120*720*B**6)
    return d3, d4, d5, d6


if __name__ == "__main__":
    bounds = losses()
    caps = [F(s) for s in ("0.83945", "0.1345", "0.01015", "0.000255")]
    if any(v >= c for v, c in zip(bounds, caps)) or 1-sum(caps) <= F("0.0156"):
        raise ArithmeticError("edge bound failed")
    for k, value in enumerate(bounds, 3):
        print(f"d{k} <= {value}")
    print("edge integral margin > 0.0156")
