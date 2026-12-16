"""Upper sums for the four losses in strip-transfer.md, Section 4."""
from fractions import Fraction as F

b, N = F(104, 625), 512
c = (1-b)/2
def L(r):
    z = (r-1)/(r+1)
    if not 0 <= z < 1:
        raise ArithmeticError("logarithm outside the majorant range")
    return 2*(sum(z**k/k for k in range(1, 23, 2))
              + z**23/(23*(1-z*z)))

def upper(a, e, f):
    h = (e-a)/N
    total = 0
    for j in range(N):
        x = a+j*h
        y = x+h
        v = 10**12*f(x,y)/min(x*(1-x), y*(1-y))
        total += -(-v // 1)
    return h*total/10**12

d3 = (2*upper(F(1,3), c, lambda x,y: L(y/(1-2*y)))
      + 2*upper(c, F(1,2), lambda x,y: L((1-x-b)/b))
      + upper(1-c, 1-2*b, lambda x,y: L((1-x-b)/b)))
d4 = upper(2*b, c, lambda x,y: L((y-b)/b)*L((1-x-b)/b))
u = 1-5*b
v = (F(1,2)-3*b)/u
d5 = u**4*(F(7,8)+80*v**3)/(24*120*b**4*(1-4*b))
d6 = 25*(1-6*b)**5/(120*720*b**6)
if not (d3 < F(9213,10000) and d4 < F(764,10000)
        and d5 < F(945,10**6) and d6 < F(1,10**10)
        and 1-d3-d4-d5-d6 > F(13,10000)):
    raise ArithmeticError("strip bound failed")
print("strip margin > 0.0013")
