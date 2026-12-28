"""Finite checks for gap-covariance-v21.md, including the weight in (G).

Run with python -B -I paper/gross-minima/check_shift_v22.py.
Uses integer coordinates at a common scale. See check-shift-v22.md for
the error bounds and the two constructions of the gap coefficients.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import factorial, gcd, isqrt


S = 10**32
PI = 31415926535897932384626433832795028841971


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


def floor_root(x, k):
    """Largest integer n with n**k <= x, for a nonnegative rational x."""
    a, b = 0, 1
    while b**k <= x:
        b *= 2
    while a + 1 < b:
        n = (a+b)//2
        if n**k <= x:
            a = n
        else:
            b = n
    return a


def check_precision():
    def atan(q):
        partial = sum(F((-1)**n, (2*n+1)*q**(2*n+1)) for n in range(40))
        return partial, partial+F(1, 81*q**81)

    lo, hi = atan(5)
    lo2, hi2 = atan(239)
    check(F(PI, 10**40) < 16*lo - 4*hi2)
    check(16*hi - 4*lo2 < F(PI+1, 10**40))
    check(S*4**91 < factorial(91))


@lru_cache(None)
def root(d, k):
    """Integer approximation to S*exp(2*pi*i*k/d) by Horner evaluation."""
    if 2*k > d:
        x, y = root(d, d-k)
        return x, -y
    p, q = 2*PI*k, d*10**40
    a, b = S, 0
    for n in range(90, 0, -1):
        a, b = S + (-b*p)//(q*n), (a*p)//(q*n)
    return a, b


def coefficient(D, blocks, points, n0, d):
    """Direct half norms and, separately, counts from a ternary determinant."""
    terms, hist = Counter(), Counter()
    for (a, b, u), (x, y) in product(blocks, points):
        terms[(b//2)*x*x-u*x*y+(a//2)*y*y] += 1
        # det([[a,u,x],[u,b,y],[x,y,0]]) + 2*D*s = 2*n.
        det0 = -a*y*y + u*x*y + x*(u*y-b*x)
        accepted = [n for n in range(D) if (2*n-det0) % D == 0]
        check(len(accepted) == 1)
        hist[accepted[0]] += 1

    def evaluate(q, k, weights, sign):
        re = im = 0
        for t, weight in weights.items():
            x, y = root(q, (k*(n0+sign*t)) % q)
            re += x*weight
            im += y*weight
        return re, im

    direct = {j: evaluate(d, j, terms, 1) for j in range(d) if gcd(j, d) == 1}
    dft = {t//(D//d): evaluate(D, t, hist, -1)
           for t in range(D) if gcd(t, D) == D//d}
    check(direct == dft, "coefficients", D, d)
    return direct, dft, hist


def grid_pairs(d, e, limit, first, second):
    """All ordered unit pairs, first centered modulo de."""
    for j in first:
        ej = e*j
        for jp in second:
            raw = ej - d*jp
            g = raw - d*e if 2*raw > d*e else raw + d*e if 2*raw < -d*e else raw
            if 0 < abs(g) <= limit:
                yield g, j, jp


def fibres(d, e, limit):
    """Enumerate each fibre starting with its signed integer gap."""
    a = gcd(d, e)
    inv = pow(e//a, -1, d//a)
    for g in range(-limit, limit+1):
        if not g or g % a:
            continue
        j0 = ((g//a)*inv) % (d//a)
        for j in range(j0, d, d//a):
            jp, rem = divmod(e*j-g, d)
            check(rem == 0)
            if gcd(j, d) == gcd(jp, e) == 1:
                yield g, j, jp % e


def grouped(pairs, first, second, de, scaled_N):
    """Sum before squaring. The common denominator is D*E*de*S**3."""
    rows, sizes = {}, Counter()
    for g, j, jp in pairs:
        x, y = first[j]
        u, v = second[jp]
        weight = de*S - 8*abs(g)*scaled_N
        check(weight > 0)
        a, b = rows.get(g, (0, 0))
        rows[g] = a+weight*(x*u+y*v), b+weight*(y*u-x*v)
        sizes[g] += 1
    return rows, sizes


def check_joint(z, sizes, pairs, first, second, d, e, n0, scaled_N):
    """Evaluate both phases in a single root of order de, before summing."""
    real, imag = Counter(), Counter()
    de = d*e
    for g, j, jp in pairs:
        for n, m in first.items():
            for np, mp in second.items():
                exponent = (n0*g - e*j*n + d*jp*np) % de
                x, y = root(de, exponent)
                real[g] += m*mp*x
                imag[g] += m*mp*y
    check(z.keys() == real.keys() == imag.keys())
    for g, (x, y) in z.items():
        w = de*S - abs(g)*8*scaled_N
        # Two roots multiplied versus one root. Multiply through by S**2.
        budget = (600*S+200**2)*sizes[g]*sum(first.values())*sum(second.values())*w
        error2 = (x-S*w*real[g])**2 + (y-S*w*imag[g])**2
        check(error2 <= budget**2, "joint phase", d, e, g)


def dot(x, y):
    return x[0]*y[0] + x[1]*y[1]


def compare_shifts(z, J, stats):
    """Compare positive shifts with all moving windows, with zero extension."""
    diag = sum(dot(v, v) for v in z.values())
    off = cross = 0
    for g, v in z.items():
        for gp, w in z.items():
            r = gp-g
            if 0 < r < J:
                term = (J-r)*dot(w, v)
                off += term
                stats["shifts"] += 1
                if g < 0 < gp:
                    cross += term
                    stats["crossings"] += 1
    energy = 0
    for s in range(min(z)-J, max(z)):
        x, y = 0, 0
        for i in range(1, J+1):
            u, v = z.get(s+i, (0, 0))
            x += u
            y += v
        energy += x*x+y*y
    check(energy == J*diag+2*off, "moving windows", J, diag, off, energy)
    return diag, F(off, J), F(cross, J)


def display(x, error, power=1, degree=1):
    """Certify rounding x / power**(1/degree), including signed x."""
    lo = F(floor_root(power*S**degree, degree), S)
    values = {round(10**8*y/s) for y in (x-error, x+error) for s in (lo, lo+F(1, S))}
    check(len(values) == 1, "rounding", x, error)
    v = values.pop()
    return ("-" if v < 0 else "") + f"{abs(v)//10**8}.{abs(v)%10**8:08}"


def run(R, p):
    # beta=p/7, h**21=1/A, tau=1/20, epsilon=1/7.
    A = (R**3//2)**p
    H = floor_root(F(R**21, A), 21)
    edge = floor_root(F((R//2)**42, A), 42)
    scaled_N = floor_root(F((S*R**3)**21, A), 21)
    J = floor_root(F(A, R**6), 7)
    J += int(J**7*R**6 < A)
    n0 = R**3//2 + scaled_N//(4*S)

    groups = defaultdict(list)
    diagonals = range(R, R+H+1, 2)
    for a, b, u in product(diagonals, diagonals, range(-edge, edge+1)):
        if u % 2 and gcd(a, b, u) == 1:
            D = a*b-u*u
            check(D > 1 and D % 4 == 3)
            groups[D].append((a, b, u))
    # A fixed smooth plateau on [-.47,.47]^2 with support in (-.49,.49)^2.
    check((300**42)*A < (47*R)**42 and (49*R)**42 < (400**42)*A)
    points = list(product((-2, 0, 2), (-3, -1, 1, 3)))
    labels = {}
    for D, blocks in groups.items():
        for d in range(1, D+1):
            if D % d == 0 and d**20*A > R**41:
                labels[D, d] = coefficient(D, blocks, points, n0, d)

    c = diag = off = cross = F(0)
    c_mass = z_mass = F(0)
    stats = Counter()
    for (D, d), (E, e) in product(labels, repeat=2):
        if D == E:
            continue
        stats["tuples"] += 1
        limit = floor_root(F((d*e)**21*A-1, (8*R**3)**21), 21)
        check(2*limit < min(d, e))
        first, f_hist, left = labels[D, d]
        second, s_hist, right = labels[E, e]
        pairs = sorted(grid_pairs(d, e, limit, first, second))
        via_gaps = sorted(fibres(d, e, limit))
        check(pairs == via_gaps, "pairs", D, E, d, e)
        if not pairs:
            continue
        z, sizes = grouped(pairs, first, second, d*e, scaled_N)
        check_joint(z, sizes, via_gaps, left, right, d, e, n0, scaled_N)
        check(0 not in z)
        a = gcd(d, e)
        check(max(sizes.values()) <= a and all(g % a == 0 for g in z))
        check(all(z[-g] == (x, -y) for g, (x, y) in z.items()))
        stats["active"] += 1
        stats["pairs"] += len(pairs)
        stats["proper"] += len(pairs)*int(d < D or e < E)
        stats["shared"] += len(pairs)*int(a > 1)
        stats["multiple"] += sum(v > 1 for v in sizes.values())
        denom = D*E*d*e*S**3
        mE = len(groups[E])
        norm = F(R**2, mE*denom)
        # Undo the Z normalization, cancelling a**(1/4) algebraically.
        subtotal = F(mE, R**2)*norm*sum(x for x, _ in z.values())
        raw = sum((d*e*S-8*abs(g)*scaled_N)*dot(f_hist[j], s_hist[jp])
                  for g, j, jp in via_gaps)
        check(subtotal == F(raw, denom))
        c += subtotal
        d0, vj, opposite = compare_shifts(z, J, stats)
        multiplier = norm**2*F(isqrt(S*S//a), S)
        diag += multiplier*d0
        off += multiplier*vj
        cross += multiplier*opposite
        budget = F(len(pairs)*len(points)**2*len(groups[D])*mE, D*E)
        c_mass += budget
        z_mass += (budget*R**2/mE)**2

    err = (1+F(200, S))**2*(1+F(8, S))-1
    sq_err = z_mass*((1+err)**2*(1+F(1, S))-1)
    check(err*c_mass < F(1, 10**16) and sq_err < F(1, 10**16))
    check(stats["proper"] and stats["shared"] and stats["multiple"] and stats["crossings"])
    print(f"R={R} beta={p}/7 n0={n0} J={J} blocks={sum(map(len, groups.values()))}"
          f" minors={len(groups)}")
    print(" ", " ".join(f"{k}={v}" for k, v in stats.items()))
    print("  C=" + display(c, err*c_mass) + " D0=" + display(diag, sq_err)
          + " V=" + display(off, sq_err) + " Vcross=" + display(cross, sq_err))
    print("  D0/scale=" + display(diag, sq_err, F(R**24, A), 3)
          + " G=" + display(off/J, sq_err/J, R**(63-10*p), 7)
          + " G_local=" + display(off/J, sq_err/J, F(R**189, A**10), 21))


if __name__ == "__main__":
    check_precision()
    for parameters in ((16, 4), (16, 5), (32, 6)):
        run(*parameters)
