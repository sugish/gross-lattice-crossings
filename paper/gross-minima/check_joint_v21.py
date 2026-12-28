"""Two finite evaluations of the signed correlation in diagonal-v20.md (8).

Standard library only. Exact integer geometry and certified rational enclosures.
Run with python -I -B paper/gross-minima/check_joint_v21.py.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd, isqrt, lcm


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


# Complex coordinates are integer multiples of 1/S. See check-v21.md.
S = 10**30
PI_NUM = 31415926535897932384626433832795028841971
PI_DEN = 10**40
ROOT_ERROR = Fraction(500_000, S)


def check_pi():
    def atan_bounds(q):
        terms = [Fraction((-1)**k, (2*k + 1) * q**(2*k + 1)) for k in range(41)]
        return sum(terms[:-1]), sum(terms)

    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    check(Fraction(PI_NUM, PI_DEN) < 16*a - 4*d)
    check(16*b - 4*c < Fraction(PI_NUM+1, PI_DEN))
    # Taylor error for exp(ix), 0 <= x < 7, in units of 1/S.
    factorial = 1
    for i in range(1, 98):
        factorial *= i
    check(S * 7**97 < factorial)


@lru_cache(None)
def roots(d):
    """Approximate e(k/d) for all k, with the same error bound for every d."""
    values = []
    for k in range(d):
        re, im, term = S, 0, S
        for i in range(1, 97):
            term = term * (2 * PI_NUM * k) // (i * PI_DEN * d)
            if i % 4 == 1:
                im += term
            elif i % 4 == 2:
                re -= term
            elif i % 4 == 3:
                im -= term
            else:
                re += term
        values.append((re, im))
    return values


def box(R, H, B):
    """All primitive blocks in the fixed scaled box, grouped by minor."""
    groups = defaultdict(list)
    diagonal = range(R, R + H//3 + 1, 2)
    edge = isqrt(9*B//16)
    for a, b, u in product(diagonal, diagonal, range(-edge, edge+1)):
        if u % 2 and gcd(a, b, u) == 1:
            D = a*b-u*u
            check(a > 0 and D > 0 and D % 2, a, b, u)
            groups[D].append((a, b, u))
    return groups


def vectors(B, parity):
    """The smooth cutoff has no lattice sample in its transition interval."""
    r = isqrt(27**2 * B // 100**2)
    check((r+1)**2 * 100 >= 9*B)
    for x, y in product(range(-r, r+1), repeat=2):
        if (x % 2, y % 2) == parity:
            yield x, y, B + (x+2*y)**2  # numerator with denominator B


def direct(D, blocks, points, n0):
    """Route 1. Reduced fractions first, evaluating the binary norms."""
    terms = []
    for a, b, u in blocks:
        for x, y, weight in points:
            half_norm = (b//2)*x*x - u*x*y + (a//2)*y*y
            terms.append((half_norm, weight))
    for d in range(1, D+1):
        if D % d:
            continue
        unit = roots(d)
        for j in range(d):
            if gcd(j, d) != 1:
                continue
            re = im = raw_re = raw_im = 0
            for n, weight in terms:
                x, y = unit[(j*n) % d]
                raw_re += weight*x
                raw_im += weight*y
                x, y = unit[(j*(n0+n)) % d]
                re += weight*x
                im += weight*y
            yield j * (D//d), d, raw_re, raw_im, re, im


def from_counts(D, blocks, points, n0):
    """Route 2. Enumerate admissible n mod D, then take the full DFT."""
    histogram = Counter()
    for a, b, u in blocks:
        for x, y, weight in points:
            # det [[a,u,x],[u,b,y],[x,y,0]] = det0.
            det0 = a*(-y*y) - u*(-x*y) + x*(u*y-b*x)
            accepted = [n for n in range(D) if (2*n-det0) % D == 0]
            check(len(accepted) == 1, D, det0)
            histogram[accepted[0]] += weight
    unit = roots(D)
    for k in range(D):
        re = im = raw_re = raw_im = 0
        for n, weight in histogram.items():
            x, y = unit[(-k*n) % D]
            raw_re += weight*x
            raw_im += weight*y
            x, y = unit[(k*(n0-n)) % D]
            re += weight*x
            im += weight*y
        yield k, D//gcd(k, D), raw_re, raw_im, re, im


def ordered_pairs(labels, period, width):
    """Enumerate positive circular displacements, accounting for both orders."""
    entries = sorted(labels)
    rows = entries + [(t+period, D, x, y) for t, D, x, y in entries]
    signed = real_abs = absolute = count = noncoprime = 0
    for i, (t, D, a, b) in enumerate(entries):
        j = i+1
        while rows[j][0] < t+width:
            v, E, x, y = rows[j]
            check(v > t and D != E, t, D, v, E)
            overlap = width-(v-t)
            term = 2*overlap*(a*x+b*y)
            signed += term
            real_abs += abs(term)
            absolute += 2*overlap*isqrt((a*a+b*b)*(x*x+y*y))
            count += 2
            if gcd(period//gcd(period, t), period//gcd(period, v)) > 1:
                noncoprime += 2
            j += 1
    check(abs(signed) <= real_abs <= absolute)
    return signed, real_abs, absolute, count, noncoprime


def arc_integral(labels, period, width):
    """Integrate the squared complex step function, never enumerating pairs."""
    events = defaultdict(complex_pair)
    diagonal = 0
    # Place the cut strictly inside the first arc to exercise wrapping.
    cut = labels[0][0] + width//2
    for t, _, re, im in labels:
        diagonal += re*re+im*im
        start = (t-cut) % period
        end = start+width
        for u, v in ((start, min(end, period)), (0, max(end-period, 0))):
            if u < v:
                events[u][0] += re
                events[u][1] += im
                events[v][0] -= re
                events[v][1] -= im
    total = last = re = im = 0
    for t in sorted(events):
        total += (t-last)*(re*re+im*im)
        re += events[t][0]
        im += events[t][1]
        last = t
    check(last == period and re == im == 0)
    return total - width*diagonal, diagonal


def complex_pair():
    return [0, 0]


def rounded(value, radius):
    """Return a decimal only if both rational endpoints round identically."""
    scale = 10**8
    lo, hi = round(scale*(value-radius)), round(scale*(value+radius))
    check(lo == hi, value, radius)
    return ("-" if lo < 0 else "") + f"{abs(lo)//scale}.{abs(lo)%scale:08}"


def run(R, k, inv_h):
    # alpha = 1/k, beta = 3/k, tau = 1/20, inf I = R^3/2.
    check(inv_h**k == R**3//2 and R % inv_h == 0)
    check(Fraction(1, 20) < min(Fraction(1, 3), Fraction(3, 6*(k-3))))
    H, B = R//inv_h, R**2//inv_h
    N = R*B
    n0 = R**3//2 + N//4
    groups = box(R, H, B)
    check(max(groups)-min(groups) <= B and max(groups) < 8*N)
    period = lcm(16*N, *groups)
    width = period//(8*N)
    scale = period*B*S
    block_count = sum(map(len, groups.values()))
    print(f"R={R} blocks={block_count} minors={len(groups)} full={sum(groups)}")
    for parity in product((0, 1), repeat=2):
        points = list(vectors(B, parity))
        weights = sum(w for _, _, w in points)
        budget = Fraction(0)
        left, right = [], []
        proper = 0
        for D, blocks in groups.items():
            first = sorted(direct(D, blocks, points, n0))
            second = list(from_counts(D, blocks, points, n0))
            check(first == second and len(first) == D, R, parity, D)
            for frequency, d, _, _, re, im in first:
                if d**20 > B**20 * H:
                    z = period//D
                    left.append((frequency*z, D, re*z, im*z))
                    budget += Fraction(weights*len(blocks), D*B)
                    proper += int(d < D)
            for frequency, d, _, _, re, im in second:
                if d**20 > B**20 * H:
                    z = period//D
                    right.append((frequency*z, D, re*z, im*z))
        check(left and len({row[0] for row in left}) == len(left))
        signed, real_abs, absolute, count, common = ordered_pairs(left, period, width)
        other, diagonal = arc_integral(right, period, width)
        check(signed == other and count > 0, R, parity, signed, other)
        check(signed >= -width*diagonal)
        denom = width*scale**2
        radius = (2+ROOT_ERROR)*ROOT_ERROR*budget**2 + Fraction(count, scale**2)
        check(radius < Fraction(1, 10**12), radius)
        data = [rounded(Fraction(signed, denom), radius),
                rounded(Fraction(real_abs, denom), radius),
                rounded(Fraction(absolute, denom), radius),
                rounded(Fraction(diagonal, scale**2), radius)]
        print(f"  {parity[0]}{parity[1]} high={len(left)} proper={proper}"
              f" pairs={count} common={common} signed={data[0]}"
              f" real_abs={data[1]} absolute={data[2]} diagonal={data[3]}")


def main():
    check_pi()
    for parameters in ((8, 4, 4), (16, 11, 2), (32, 7, 4)):
        run(*parameters)


if __name__ == "__main__":
    main()
