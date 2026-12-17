"""Lower sum for the two linear sieves in cross-cm-rough.md."""
from fractions import Fraction as F


def logs(x):
    t = (x-1)/(x+1)
    lo = 2*sum(t**j/j for j in range(1,42,2))
    return lo, lo + 2*t**43/(43*(1-t*t))


s, n = F(376,75), 512
J = K = F(0)
for i in range(n):
    a, b = F(i,n), F(i+1,n)
    x, y = a*(s-4), b*(s-4)
    J += (y-x)*logs(1+x)[0]*logs((s-1)/(3+y))[0]/(2+y)
    K += (b-a)*logs(1+b)[1]/(2+a)
bound = F(500,47)*(logs(s-1)[0]+J) - (1+K)/75
if bound <= F(149305,10000):
    raise ArithmeticError("insufficient margin")
print((bound*10**6)//1, "millionths")
