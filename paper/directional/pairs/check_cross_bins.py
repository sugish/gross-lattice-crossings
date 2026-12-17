"""Rational checks for cross-limit-band.md and cross-right-columns.md."""
from fractions import Fraction as F

mass = energy = 0
for j in range(256):
    s = F(304,100) + F(96*j,25600)
    c = (s-3)/(s-1)
    w = 2*(c + c**3/3 + c**5/(5*(1-c*c)))
    A = F(4*849,75)*(1+w*w/4+w**3/12)/s
    mass += A*F(72,849*256)
    energy += A*A*F(72,849*256)
if not (mass < F(1158,1000) and energy < F(1583,100)):
    raise ArithmeticError("band estimate")
if (F(1493,100)-F(1158,1000)-F(1,10000))**2 <= F(20724,100)*F(259,283):
    raise ArithmeticError("residual margin")
print(int(mass*10**6), int(energy*10**6))  # 1157749 15829678


def upper_log(x):
    if x < 1:
        raise ArithmeticError("expected an argument at least 1")
    h = (x - 1) / (x + 1)
    return 2 * sum(h**j / j for j in range(1, 32, 2)) + 2 * h**33 / (33 * (1 - h*h))


total = F("1.158") + F(12, 225) + 4 * upper_log(F(225, 126))
second = F("15.83") + 16 * F(".849") * (
    F(".003") / F(".225")**2 + 1/F(".126") - 1/F(".225"))
if not (total < F("3.531") and second < F("64.072")):
    raise ArithmeticError("quarter-power band")
if (F("14.93") - F("3.531") - F(".001"))**2 <= F("163.4") * F(675, 849):
    raise ArithmeticError("quarter-power margin")
print("mass < 3.531, second moment < 64.072, residual threshold 163.4")

# Upper rectangle sum for 5 F(5)/(2 exp(gamma)).
ceiling = 10**12
ticks = 0
for j in range(4096):
    lo = 2 + F(j, 2048)
    hi = lo + F(1, 2048)
    ticks += 1 + int(ceiling * upper_log(hi - 1) / lo)
factor = 1 + F(ticks, 2048 * ceiling)
if not (factor < F("1.407") and F("13.32") * F(4, 5) * factor < 15):
    raise ArithmeticError("row partition upper bound")
print("row partition upper constant < 15")
