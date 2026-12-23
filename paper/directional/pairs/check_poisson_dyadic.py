"""Finite checks for the ordinary, unweighted dyadic tail.

Run python3 -B -O paper/directional/pairs/check_poisson_dyadic.py

The CRT and small fixed-shape experiments use exact predicates. The last
two tests check the integral and the proposed main terms numerically.
They neither sample the rare Haar event nor certify an asymptotic error.
O uses odd prime orders. U starts with order 4, of effective prime 2.
"""

from cmath import exp
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import acos, asin, cos, fsum, gcd, isclose, isqrt, lcm, log10, pi, prod, sin


def check(condition, *data):
    if not condition:
        raise ArithmeticError(*data)


def near(x, y):
    check(isclose(x, y, rel_tol=2e-11, abs_tol=2e-11), "numerical check", x, y)


def atan_bounds(q):
    # Consecutive alternating sums for arctan(1/q).
    lo = sum(Fraction((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(12))
    return lo, lo + Fraction(1, 25*q**25)


a0, a1 = atan_bounds(5)
b0, b1 = atan_bounds(239)
PI_LO, PI_HI = 16*a0 - 4*b1, 16*a1 - 4*b0  # Machin's formula


def two_rows(ps):
    """External signs only. The radius h/(2D) runs through all jumps."""
    d = prod(ps)
    phi = prod(p-1 for p in ps)
    copies = 2 if 2 in ps else 1
    # Nonfree ordinates mod 1 in units 1/(2D). For order 4 take 1/4, 3/4.
    axes = [[d//2, 3*d//2] if p == 2 else range(2*d//p, 2*d, 2*d//p)
            for p in ps]
    samples = list(product(*axes))
    check(len(samples) == phi*copies, "population", ps)
    rows = [(1,) + rest for rest in product((-1, 1), repeat=len(ps)-1)]
    totals = [[sum(c*x for c, x in zip(row, xs)) for xs in samples] for row in rows]
    tests = 0
    for i, j in combinations(range(len(rows)), 2):
        a = prod(p for p, x, y in zip(ps, rows[i], rows[j]) if x == y)
        b = d//a
        check(a > 1 and b > 1, "both groups", ps, i, j)
        # Check the entire joint law of the two doubled group sums.
        counts = Counter()
        for x, y in zip(totals[i], totals[j]):
            v, rem = divmod(x+y, 2*b)
            t, rem2 = divmod(x-y, 2*a)
            check(rem == rem2 == 0 and gcd(v, a) == gcd(t, b) == 1, "unit", ps)
            counts[v % a, t % b] += 1
        check(len(counts) == phi and set(counts.values()) == {copies}, "CRT", ps)
        for shift in (0, d):
            def distance(x):
                return abs((x + shift + d) % (2*d) - d)

            jumps = Counter(max(distance(x), distance(y))
                            for x, y in zip(totals[i], totals[j]))
            passed = 0
            for h, number in sorted(jumps.items()):
                passed += number  # include every tie on the closed boundary
                cap = 4*copies*(h//b)*(h//a)
                check(passed <= cap and cap*d <= 4*copies*h*h, "joint bound", ps, h)
                tests += number
    return tests


def crt_checks():
    sets = {sub for ps in ((3, 5, 7, 11), (2, 3, 5, 7))
            for n in range(2, len(ps)+1) for sub in combinations(ps, n)}
    tests = {ps: two_rows(ps) for ps in sorted(sets)}
    check(tests[3, 5, 7, 11] == 26880, "baseline size")
    print(f"CRT external sets={len(sets)} row-pair/shift/input cases={sum(tests.values())}")


def disk_table(d, m, B, e, f, radius):
    """s^2=1/B, shear e/f. Use u^2=1/(pi M), or a rational calibration."""
    lo, hi = (radius, radius) if radius else (1/(PI_HI*m), 1/(PI_LO*m))
    check(2*abs(e) <= f and B >= 1 and hi/B <= Fraction(1, 4), "shape")
    scale = B*(f*d)**2

    def inside(n):
        if n*lo.denominator <= lo.numerator*scale:
            return True
        check(n*hi.denominator > hi.numerator*scale, "indeterminate radius")
        return False

    table = {}
    for x, y in product(range(d), repeat=2):
        # Only j = 0,1 can pass. With either lift, the sheared abscissa
        # lies in [-1/2,3/2] before subtracting the horizontal integer.
        norm = min((f*(x-i*d)+e*(y-j*d))**2 + (B*f*(y-j*d))**2
                   for i in (-1, 0, 1, 2) for j in (0, 1))
        # Independently center the vertical lift and test the horizontal arc.
        # If the centered lift is ambiguous, take the union of both arcs.
        v = min(y, d-y)
        vertical = (B*f*v)**2
        lifts = (v, -v) if 2*v == d else (y if y == v else -v,)
        offsets = [(f*x + e*t) % (f*d) for t in lifts]
        arc = any(inside(vertical + min(t, f*d-t)**2) for t in offsets)
        direct = inside(norm)
        check(direct == arc, "arc", x, y, d, B, e, f)
        edge = radius is not None and norm*lo.denominator == lo.numerator*scale
        table[x, y] = direct, inside(vertical), inside(vertical + (f*d//2)**2), edge, arc
    return table


def disk_checks():
    """Compare direct hits with threshold tests on individual vertical fibers."""
    count = Counter()
    for orders, edge in (((3, 5, 7), 61), ((4, 3, 5), 13)):
        d = lcm(*orders, 2)
        m = 2**(len(orders)-1)
        shapes = [(1, 1, 3, None), (16, -2, 5, None),
                  (1, 0, 1, Fraction(edge, d)**2), (1, 0, 1, Fraction(1, 4))]
        tables = [disk_table(d, m, *s) for s in shapes]
        axes = [[(a*(d//n), b*(d//n)) for a, b in product(range(n), repeat=2)
                 if gcd(a, b, n) == 1] for n in orders]
        for points in product(*axes):
            j = sum(2*y % d == 0 for _, y in points)
            size = min(m, 2**j)  # all-free still identifies opposite labels
            labels = [tuple(sum(c*v for c, v in zip((1,)+tail, axis))
                            for axis in zip(*points))
                      for tail in product((-1, 1), repeat=len(points)-1)]
            for dx, dy in product((0, d//2), repeat=2):
                fibers = {}
                for x, y in labels:
                    v = (y+dy) % d
                    fibers.setdefault(min(v, d-v), []).append(((x+dx) % d, v))
                check(len(fibers)*size == m and all(len(g) == size for g in fibers.values()),
                      "fiber size", orders, j)
                for table in tables:
                    total = sum(table[(x+dx) % d, (y+dy) % d][0] for x, y in labels)
                    h, hits = 0, []
                    for group in fibers.values():
                        _, vertical, full, _, _ = table[group[0]]
                        h += vertical
                        number = sum(table[xy][4] for xy in group)
                        check(size*full <= number <= size*vertical, "coverage")
                        hits.append(number)
                        count["full"] += full
                        count["partial"] += 0 < number < size
                        count["edge"] += sum(table[xy][3] for xy in group)
                    check(sum(hits) == total, "partition")
                    # Count cross-fiber ordered pairs when no single fiber
                    # can account for more than half of the observed hits.
                    if total > 2*size:
                        same = sum(x*(x-1) for x in hits)
                        check(2*same <= total*(total-1), "mixed pairs")
                        count["mixed"] += 1
                    for n in range(1, m+2):
                        # At most one passing vertical row gives equality even
                        # when n is a power of two. Multiple rows allow both
                        # overcounting and an exceedance split across rows.
                        err = sum(x >= n for x in hits) - int(total >= n)
                        check(abs(err) <= h*(h-1)//2, "pair correction", h, n)
                        if n > size and total >= n:
                            check(h >= 2, "small fiber")
                        count["over"] += err > 0
                        count["under"] += err < 0
                        count["thresholds"] += 1
    check(all(count[k] > 0 for k in ("edge", "partial", "full", "over", "under", "mixed")),
          count)
    print("fixed disks", " ".join(f"{k}={v}" for k, v in sorted(count.items())))


def geometry():
    # Integrate first in z, then y=sin(v). Compare to the CDF of tau*z.
    for tau in (0.5, 0.5+2**-15, 0.75, 1):
        for a in (0.5, 1.5, 2, 3.5, 4):
            theta = asin(min(1, tau*a/2))
            cut = acos(min(1, tau*a/2))
            area = 0
            for left, right in ((0, cut), (cut, pi/2)):
                step = (right-left)/1024
                def integrand(i):
                    c = cos(left+step*i)
                    return 2*c*min(a, 2*c/tau)**3/3
                area += step/3*fsum((1 if i in (0, 1024) else 4 if i%2 else 2)
                                    * integrand(i) for i in range(1025))
            near(tau**3*area, 2*theta-sin(4*theta)/2)
            if a == 4:
                # Density 6s/pi, dv=us dy, s=uz. Suppress b_k and use M=128, k=4.
                near((6/pi)*area/(128*pi)**2*(128/16), 6/(pi*pi*128*16*tau**3))
    print("geometry 20 truncations, full-mass coefficient OK")


def crossing(r, start):
    """Bracket the first D <= 1 by integer products and rational pi bounds."""
    sieve = bytearray(b'\x01')*12000
    for i in range(2, isqrt(len(sieve)-1)+1):
        if sieve[i]:
            for h in range(i*i, len(sieve), i):
                sieve[h] = 0
    top, bottom = 12*r, r-3
    ps = []
    for p in range(start, len(sieve)):
        if sieve[p]:
            top *= p+2**(r-1)
            bottom *= 2*(p+1)
            ps.append(p)
            if top < bottom*PI_LO**2:
                return ps
            check(top > bottom*PI_HI**2, "ambiguous crossing")
    raise ArithmeticError("increase the sieve")


def coefficients(r, start, expected):
    ps = crossing(r, start)
    m, w = len(ps), 2**(r-1)
    # Integer coefficients of prod(p+t), evaluated also at t=w.
    a = [1]
    for p in ps:
        a = [p*x+y for x, y in zip(a+[0], [0]+a)]
    den, tilted = prod(p+1 for p in ps), prod(p+w for p in ps)
    check(sum(a) == den and sum(x*w**j for j, x in enumerate(a)) == tilted, "mass")
    k = round(Fraction(sum(w*(tilted//(w+p)) for p in ps), tilted))
    check((m, k) == expected, "center", m, k)
    # Independent extraction by Fourier inversion on m+1 roots, no aliasing.
    beta = [w/(p+w) for p in ps]
    roots = [exp(2j*pi*h/(m+1)) for h in range(m+1)]
    cf = [prod(1+b*(z-1) for b in beta) for z in roots]
    q = {}
    for j in (k-1, k, k+1):
        q[j] = fsum((c*z**(-j)).real for c, z in zip(cf, roots))/(m+1)
        near(q[j], a[j]*w**j/tilted)

    def main(n):
        # Exact proposed leading term with the common 6/pi^2 removed.
        j = (n-1).bit_length()
        return Fraction(a[j]*2**(2*j), den*2**(m-1)*n**3)

    h = 2**k
    inside, jump = main(h)/main(h-1), main(h+1)/main(h)
    check(inside == Fraction(h-1, h)**3, "within a band")
    check(jump == 4*Fraction(a[k+1], a[k])*Fraction(h, h+1)**3, "jump")
    near(float(jump), 8*2**(-r)*q[k+1]/q[k]*(h/(h+1))**3)
    log_l = log10(6/pi**2)+log10(main(h).numerator)-log10(main(h).denominator)
    near(log_l, log10(6/pi**2*(tilted/(den*2**(m-1)))*q[k])-r*k*log10(2))
    print(f"{'O' if start == 3 else 'U'} {r:2} {m:4} {k:3} {log_l:11.5f} "
          f"{float(jump):.10g} {8*2**(-r):.10g}")


if __name__ == "__main__":
    crt_checks()
    disk_checks()
    geometry()
    print("Leading terms only, no measured Haar probabilities")
    print("   r    m   k  log10(L_k)  jump ratio  8*2^(-r)")
    for order, center in ((8, (101, 43)), (10, (334, 139)), (12, (1094, 456))):
        coefficients(order, 3, center)
    coefficients(12, 2, (1107, 459))
