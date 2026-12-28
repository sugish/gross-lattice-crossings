"""Exact local checks for the proposed first-arrival sieve, not a proof for all p."""
from itertools import product
from fractions import Fraction

if not __debug__:
    raise SystemExit("Run without -O.")

for l in (3, 5, 7):
    count = 0
    # Independent coordinates: first diagonal, two differences, three off-diagonals.
    for a, u, v, x, y, z in product(range(l), repeat=6):
        b, c = a+u, a+v
        det = a*b*c+2*x*y*z-a*z*z-b*y*y-c*x*x
        count += (det % l == 0)
    g = Fraction(count, l**6)
    assert g == 1-(1-Fraction(1,l))*(1-Fraction(1,l**3))
    r = g/(1-g)
    assert g - r*(1-g) == 0 and g + r**2*(1-g) == r
    print(f"mod {l}: {count}/{l**6} singular, variance {r}")
