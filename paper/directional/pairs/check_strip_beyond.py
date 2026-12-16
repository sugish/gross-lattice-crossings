"""Check the explicit integral lower bound of strip-beyond.md."""

from fractions import Fraction as F
from math import factorial as fac

from check_strip_edge import log_upper, upper


def losses(EPS):
    T = F(7, 40)+EPS/8
    THETA, NU, GAMMA = F(3, 40)+EPS, F(3, 40)-2*EPS, F(23, 40)+EPS
    B, Q, R = THETA+NU, F(7, 20)+2*EPS, F(3, 8)-EPS
    C, HALF = (1-B)/2, F(1, 2)

    if not (0 < EPS < F(1, 1000)
            and 4*T-F(5, 8) < THETA < B < HALF-2*T
            and 2*T < Q < R < (2-5*T)/3
            and HALF+THETA == GAMMA < 1-2*T
            and 14*NU > 1 > 13*THETA and 2*NU+6*B > 1
            and (1-GAMMA)/2 > B and F(1, 3) < 1-GAMMA):
        raise ArithmeticError("invalid parameters")

    if not (F(1, 7) < B < F(1, 6) and F(1, 3) < Q < R < C
            and C < 1-R-B < 1-Q-B < HALF
            and 2*Q > 1-2*B and 2*B < Q):
        raise ArithmeticError("check the order of breakpoints")
    # For 1-Q-B < s <= 1/2 the z integral is extended to Q.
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

    L = (THETA-NU)/NU
    if not 0 < L < 1:
        raise ArithmeticError("geometric series outside its range")
    tail = sum((1-(j+1)*B)**(j-1)/(fac(j-1)*fac(j)*B**(j-1)*(1-j*B))
               for j in range(2, 6))
    a2 = 1/(1-2*THETA)+tail
    a3 = 1/B+tail
    dm = 33*L**2/4*(a2+a3*L/(1-L))
    return d3, d4, d5, d6, dm


if __name__ == "__main__":
    tests = [
        (12500, (842742, 135671, 10268, 262, 424), 10600),
        (10000, (843568, 135967, 10298, 263, 665), 9200),
    ]
    for den, caps, goal in tests:
        bounds = losses(F(1, den))
        if len(bounds) != 5 or len(caps) != 5:
            raise ArithmeticError("expected four large losses and the middle loss")
        if any(v >= F(c, 10**6) for v, c in zip(bounds, caps)):
            raise ArithmeticError("loss exceeds stated bound")
        if 10**6-sum(caps) <= goal:
            raise ArithmeticError("lower bound not established")
        print(f"epsilon = 1/{den}, integral margin > {F(goal, 10**6)}")
