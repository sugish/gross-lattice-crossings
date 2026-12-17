"""Check the multiplicity and numerical steps of high-lower.md over Q."""

from fractions import Fraction as Q


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def patterns(length):
    """Each gap in a sorted list is either equal or a new prime."""
    for mask in range(1 << (length - 1)):
        labels = [0]
        for i in range(length - 1):
            labels.append(labels[-1] + ((mask >> i) & 1))
        yield labels


def check_faces(length):
    cases = maximum = 0
    for labels in patterns(length):
        distinct = labels[-1] + 1
        for close in range(1, distinct + 1):
            lost = 0
            for other in range(1, distinct):
                # u is the product of the least prime and one different prime.
                # q is the least prime of v after deleting just those copies.
                rest = labels.copy()
                rest.remove(0)
                rest.remove(other)
                lost += int(min(rest) < close)
            credit = (2 + Q(close, 3) if length == 4
                      else 2 + Q(distinct, 3) + Q(close, 9))
            require(lost <= credit, (labels, close, lost, credit))
            maximum = max(maximum, lost)
            cases += 1
    return cases, maximum


def log_upper(x):
    """Tail bound for 2 atanh((x-1)/(x+1)) with 16 terms."""
    require(x > 1, x)
    z = (x - 1) / (x + 1)
    return (2 * sum(z ** k / k for k in range(1, 32, 2))
            + 2 * z ** 33 / (33 * (1 - z * z)))


theta = Q("0.3759")
a = theta / 2
b = Q("0.20001")
c = Q("0.25001")
h = Q("0.000001")
require(6 * a > 1 and 3 * theta - 6 * h > 1, "number of factors")
require(Q(1, 5) + 2*h < b and Q(1, 4) + 2*h < c, "close primes")
require(1 - 4*a < c and a < b < c < theta, "fifth factor")
require(1 - 2 * theta > a, "the triple is rough")


def cost(s, t):
    return 2 / theta * log_upper(t*(theta-s)/(s*(theta-t)))


for size in (4, 5):
    cases, maximum = check_faces(size)
    print(f"Omega {size}: {cases} patterns and cuts, maximum loss {maximum}")

total = 2/a + Q(4, 9)*cost(a, b) + Q(1, 3)*cost(b, c)
back = Q(27, 6)*(3*theta-1)**2
require(total < Q("11.934"), "Selberg cost")
require(back > Q("0.073"), "triple credit")
require(1 + total - back + Q(1, 20000) < Q("12.87"), "final comparison")
print("cost < 11.934, triple credit > 0.073, final constant < 12.87")

width = 3*theta - 1
mean = theta**3 - width*theta**2 + width**2*theta/4 - width**3/60
jensen = width**2/(6*mean)
secant = width**2/6*(27 + (1-27*mean)/((1-2*theta)*theta**2))
require(jensen == Q(40768225000, 548529469063), "Jensen credit")
require(Q("0.07432") < jensen <= secant < Q("0.07437"), "triple interval")
err = Q(1, 20000) + Q(1, 200000)
require(Q("0.075") + err - jensen < Q("0.00074"), "sufficient")
require(Q("0.075") - err - secant > Q("0.00057"), "necessary")
print("sufficient 0.00074, necessary 0.00057")
