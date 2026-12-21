"""Exact prime products and small vertical fibers of coprime orders.

Run python3 -B -O paper/directional/pairs/check_poisson_fiber.py.

Take w = 2**(r-1), M = 2**(m-1) sign labels modulo reversal and
p_i the i-th prime starting at p_1 = 2. For pairwise coprime orders
N_i >= 3, let d_i = psi(N_i/gcd(2,N_i)) with Dedekind's psi.
The local event is 2*V_i = 0 for the vertical coordinate V_i modulo
one. For J the set of such indices, the normalized product is

    T = P/M,    P = E[w**|J|] = prod_{i=1}^m (d_i-1+w)/d_i.

The odd family (3,5,...,p_{m+1}) and the maximizing family
(4,3,5,...,p_m) give the following two specializations since psi(2)=3.

    T_odd = (1/M) * prod_{i=1}^m (p_{i+1}+w)/(p_{i+1}+1)
    T_max = (1/M) * prod_{i=1}^m (p_i+w)/(p_i+1).

For comparison only, (I) of poisson-inner-window.md has a different
score T_old = exp(S) = prod_{i=1}^m (p_i+w)/(2*p_i).
Thus T_max / T_old = 2 * prod_{i=1}^m p_i/(p_i+1). Section 7
of that note already uses T_odd in its lower bound.

The second table brackets D = C_r * P/M for the unit-window excess
in poisson-fiber-law.md (1), with C_r = 6*r/(pi**2*(r-3)). In
poisson-fiber-score.md the logarithmic score T_A equals log(D_A)
for A=O (odd) or U (maximizing). Its zero corresponds to D_A=1,
so that the predicted moment 1+D_A equals two.

The last check enumerates every exact-order input and every sign
vector in small examples, including even and composite orders. It compares
vertical coordinates up to reversal, including both possible vertical
shifts of order dividing two. These checks concern finite products
and fibers. They do not compute the whole-surface factorial moment
or establish the limiting behavior at a proposed transition.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod


# First m strictly below 1 for T_old, T_odd, T_max for r = 8,...,16.
FIRST = (
    (111, 102, 109),
    (196, 185, 193),
    (347, 334, 344),
    (619, 604, 616),
    (1111, 1095, 1108),
    (2011, 1993, 2007),
    (3664, 3645, 3661),
    (6724, 6703, 6721),
    (12414, 12391, 12410),
)

# First m strictly below 1 for D_odd and D_max for r = 8,...,16.
FIRST_EXCESS = (
    (101, 109), (184, 193), (334, 344),
    (604, 615), (1094, 1107), (1992, 2007),
    (3644, 3660), (6702, 6720), (12390, 12410),
)


def atan_bounds(n):
    """Strict bounds for atan(1/n) from 12 and 13 alternating terms."""
    lo = sum(Fraction((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(12))
    return lo, lo + Fraction(1, 25*n**25)


def coefficient_bounds(r):
    """Machin's identity and monotonicity of the inverse square."""
    # (5+i)**4 * (239-i) = 114244*(1+i). The argument
    # 4*atan(1/5)-atan(1/239) lies between 0 and 4/5, so equals pi/4.
    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    pi_lo, pi_hi = 16*a-4*d, 16*b-4*c
    if r <= 3 or not 3 < pi_lo < pi_hi < 4:
        raise ArithmeticError("coefficient bounds", r)
    factor = Fraction(6*r, r-3)
    return factor/pi_hi**2, factor/pi_lo**2


def first_primes(count):
    """Trial division by earlier primes, independent of the score sieve."""
    primes = [2]
    candidate = 3
    while len(primes) < count:
        bound = isqrt(candidate)
        for p in primes:
            if p > bound:
                primes.append(candidate)
                break
            if candidate % p == 0:
                break
        candidate += 2
    return primes


def prefix_ratio(primes, w, m, *, legacy=False):
    """Return the unreduced numerator and denominator at index m."""
    offset = 0 if legacy else 1
    scale = (1 << m) if legacy else (1 << (m-1))
    return (prod(p+w for p in primes[:m]),
            scale * prod(p+offset for p in primes[:m]))


def bracket(primes, w, m, *, legacy=False, coeff=(Fraction(1), Fraction(1))):
    """Check both sides of a claimed crossing and return the two ratios."""
    # Factors (p+w)/(2*(p+offset)) decrease with p. Starting above
    # one, the product crosses once. The strict signs use integers.
    offset = 0 if legacy else 1
    if not (1 < m <= len(primes) and primes[0] < w - 2*offset):
        raise ValueError("invalid bracket parameters", m, w, offset)
    lo, hi = coeff
    first = prefix_ratio(primes, w, 1, legacy=legacy)
    f = primes[0]
    # M=1 at m=1. The first P/M factor is (f+w)/(f+1), twice
    # the recurrence factor. The first legacy factor is (f+w)/(2*f).
    if first != (f+w, 2*f if legacy else f+1) or not 0 < lo <= hi:
        raise ArithmeticError("first term", w, legacy, f)
    if first[0]*lo.numerator <= first[1]*lo.denominator:
        raise ArithmeticError("first term must exceed one", w, legacy, f)
    a, b = prefix_ratio(primes, w, m-1, legacy=legacy)
    q = primes[m-1]
    c, d = a*(q+w), b*2*(q+offset)
    if not (a*lo.numerator > b*lo.denominator
            and c*hi.numerator < d*hi.denominator and q > w - 2*offset):
        raise ArithmeticError("crossing", w, m, offset, primes[0])
    return (a, b), (c, d)


def floor6(ratio, coeff=(Fraction(1), Fraction(1))):
    a, b = ratio
    floors = [10**6*a*t.numerator//(b*t.denominator) for t in coeff]
    if floors[0] != floors[1]:
        raise ArithmeticError("need a tighter interval", floors)
    whole, frac = divmod(floors[0], 10**6)
    return f"{whole}.{frac:06d}"


def check_centers():
    primes = first_primes(1 + max(max(row) for row in FIRST))
    odd = primes[1:]
    print("First indices below 1. T_odd and T_max use P/M with M=2**(index-1).")
    print("Ratios rounded down to six decimal places. T_old=exp(S) for comparison.")
    print("r  old_index  m  T_odd(m-1)  T_odd(m)  n  T_max(n-1)  T_max(n)")
    for r, (full, m, n) in enumerate(FIRST, 8):
        w = 1 << (r-1)
        bracket(primes, w, full, legacy=True)
        left, right = bracket(odd, w, m)
        before, after = bracket(primes, w, n)
        print(r, full, m, floor6(left), floor6(right),
              n, floor6(before), floor6(after))
    print("First indices for D = (6*r/(pi^2*(r-3))) * P/M below 1.")
    print("r  m  D_odd(m-1)  D_odd(m)  n  D_max(n-1)  D_max(n)")
    for r, (m, n) in enumerate(FIRST_EXCESS, 8):
        w = 1 << (r-1)
        coeff = coefficient_bounds(r)
        left, right = bracket(odd, w, m, coeff=coeff)
        before, after = bracket(primes, w, n, coeff=coeff)
        print(r, m, floor6(left, coeff), floor6(right, coeff),
              n, floor6(before, coeff), floor6(after, coeff))


def prime_divisors(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def psi(n):
    result = n
    for p in prime_divisors(n):
        result = result//p * (p+1)
    return result


def jordan2(n):
    result = n*n
    for p in prime_divisors(n):
        result = result//(p*p) * (p*p-1)
    return result


def input_points(n):
    points = [(a, b) for a in range(n) for b in range(n) if gcd(n, a, b) == 1]
    d = psi(n//gcd(2, n))
    if len(points) != jordan2(n) or d*sum(2*b % n == 0 for _, b in points) != len(points):
        raise ArithmeticError("local probability", n)
    return points


def check_fibers(qs):
    """Group the full sign cube by vertical distance and count modulo sign."""
    m, modulus = len(qs), 2*prod(qs)
    labels = 1 << (m-1)
    if not m or any(n < 3 or gcd(n, prod(qs[:i])) != 1 for i, n in enumerate(qs)):
        raise ValueError("orders must be pairwise coprime and at least three")
    inputs = [input_points(n) for n in qs]
    ds = [psi(n//gcd(2, n)) for n in qs]
    signs = list(product((-1, 1), repeat=m))
    inactive = Counter()
    sizes = Counter()
    for points in product(*inputs):
        h = sum(2*b % n == 0 for (_, b), n in zip(points, qs))
        inactive[h] += 1
        residues = [b*(modulus//q) for (_, b), q in zip(points, qs)]
        vertical = [sum(c*b for c, b in zip(row, residues)) % modulus
                    for row in signs]
        # Global reversal identifies opposite sign vectors. The two
        # representatives have the same distance for either shift.
        expected = 1 << min(h, m-1)
        for shift in (0, modulus//2):
            fibers = Counter()
            for v in vertical:
                y = (v+shift) % modulus
                fibers[min(y, modulus-y)] += 1
            if len(fibers)*expected != labels or set(fibers.values()) != {2*expected}:
                raise ArithmeticError("fiber", qs, points, shift)
            if shift == 0:
                sizes.update(count//2 for count in fibers.values())

    total = prod(jordan2(n) for n in qs)
    if sum(inactive.values()) != total or sum(n*c for n, c in sizes.items()) != total*labels:
        raise ArithmeticError("sample size", qs)
    if inactive[m]*prod(ds) != total:
        raise ArithmeticError("all vertical coordinates killed by two", qs)
    ps = first_primes(m+1)
    family = None
    if qs == tuple(ps[1:]):
        family = ps[1:]
    elif qs == (4, *ps[1:m]):
        family = ps[:m]
    # For h<m each fiber contains 2**h labels. At h=m the only
    # fiber has M labels, losing a factor 2 under global reversal.
    # Thus sum_F |F|**r / M = w**h, except that w**m becomes w**(m-1).
    for r in range(1, 17):
        w = 1 << (r-1)
        weighted = sum(count*w**h for h, count in inactive.items())
        num = prod(d-1+w for d in ds)
        # Compare T = P/M to a direct sum divided by the number
        # of inputs and the number of sign classes per input.
        den = labels * prod(ds)
        if family is not None and (num, den) != prefix_ratio(family, w, m):
            raise ArithmeticError("prime prefix normalization", qs, r)
        if weighted*den != total*len(signs)//2*num:
            raise ArithmeticError("fiber weight", qs, r)
        correction = inactive[m] * (w**m-w**(m-1))
        if sum(count*n**r for n, count in sizes.items()) != labels*(weighted-correction):
            raise ArithmeticError("power sum", qs, r)
    print(f"orders={qs} inputs={total} all-2-torsion={inactive[m]} "
          f"signed sums per shift={total*len(signs)} "
          f"fiber counts by size={dict(sorted(sizes.items()))}")


if __name__ == "__main__":
    check_centers()
    for n in range(3, 65):
        input_points(n)
    print("Checked local counts for 3 <= N <= 64.")
    for orders in ((3,), (3, 5), (3, 5, 7), (4,), (4, 3), (4, 3, 5),
                   (4, 3, 5, 7), (6, 5), (8, 3, 5), (4, 9, 5), (12, 5), (15, 4)):
        check_fibers(orders)
