"""Independent finite checks for prime-values-status-v09.md.

Run python3 -B -O paper/directional/pairs/check_prime_values_v09.py.

Count local classes on full periods, test the CRT phases, compare exponents
exactly and bound the linear sieve functions directly in their original
integration order. These checks do not prove the distribution estimates,
the linear sieve, or any infinitude of prime values.
"""

from decimal import Context, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction as Q
from math import gcd, prod


def require(ok, *data):
    if not ok:
        raise ArithmeticError(*data)


def polynomial(r):
    return 13*r**4 + 2*r*r - 3


def row(r, t):
    g = polynomial(r)
    q, remainder = divmod(g, 12)
    m = r+t
    x = 3*q*q + m*q - (m//2)**2
    require(remainder == 0 and q % 2 == 1 and m % 4 == 0 and x % 4 == 3, r, t)
    require(48*x == g*g + 4*m*g - 12*m*m, r, t)
    return q, x


def factors(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def unit_fraction(p):
    roots = [x for x in range(p) if polynomial(x) % p == 0]
    require(0 not in roots and len(roots) <= 4 and len(roots) < p-1, p)
    return Q(p-1-len(roots), p-1)


def beta(n):
    return prod((unit_fraction(p) for p in factors(n) if p >= 5), start=Q(1))


def residue(t, modulus):
    if modulus % 3 == 0:
        return 19 if t == 1 else 1
    return 31 if t == 1 else 5


def local_counts():
    # Every unit c = 3 mod 4, including when the modulus has powers of 2 or 3.
    tested = 0
    for m in (*range(1, 81), 81, 125, 128, 169, 243, 288, 529):
        b = beta(m)
        for t in (1, -1):
            a = residue(t, m)
            units = accepted = 0
            for r in range(a, a+288*m, 288):
                if gcd(r, 288*m) > 1:
                    continue
                units += 1
                q, x = row(r, t)
                if m % 3 == 0:
                    require(q % 3 == 1, m, t, r)
                else:
                    require(q % 3 == 0 and (r+t) % 3 != 0, m, t, r)
                if gcd(q, m) > 1:
                    continue
                accepted += 1
                q1, x1 = row(r+288*m, t)
                require((x1-x) % (4*m) == (q1-q) % m == 0, m, r)
                seen = {(x-4*q*j) % (4*m): j for j in range(m)}
                require(len(seen) == m, m, r)
                inv = pow(q, -1, m)
                for c in range(3, 4*m, 4):
                    if gcd(c, 4*m) == 1:
                        j0 = ((x-c)//4 * inv) % m
                        require(seen[c] == j0 and gcd(x-4*q*j0, 6*m) == 1, m, r, c)
                        tested += 1
            require(Q(accepted, units) == b, t, m, accepted, units, b)
    return tested


def joint_counts():
    # r runs over reduced classes in the prescribed row modulo 288*M*d.
    # Count all permitted j modulo M*d by first fixing the class modulo M.
    tested = phases = 0
    for m in (1, 4, 9, 12, 23, 25, 35):
        c = 51 if m == 23 else 4*m-1
        for d in (5, 7, 11, 13, 23, 35, 55, 65, 77):
            if gcd(d, m) > 1:
                continue
            for t in (1, -1):
                a = residue(t, m)
                units = accepted = 0
                for r in range(a, a+288*m*d, 288):
                    if gcd(r, 288*m*d) > 1:
                        continue
                    units += 1
                    q, x = row(r, t)
                    if gcd(q, m) != 1:
                        continue
                    j0 = ((x-c)//4 * pow(q, -1, m)) % m
                    hits = [j for j in range(j0, m*d, m) if (x-4*q*j) % d == 0]
                    if gcd(polynomial(r), d) > 1:
                        require(not hits, m, d, t, r)
                        continue
                    f = 3*x*pow(polynomial(r), -1, d) % d
                    require(len(hits) == 1 and hits[0] % d == f, m, d, t, r)
                    accepted += 1
                    # Clear denominators in the two additive characters.
                    for n in (-d, -5, 1, 7, 13):
                        u = gcd(n, d)
                        b = d//u
                        phase_m = n*pow(d, -1, m)*j0*d
                        phase_b = (n//u)*pow(m, -1, b)*f*m*u
                        require((n*hits[0] - phase_m - phase_b) % (m*d) == 0, m, d, n)
                        phases += 1
                require(Q(accepted, units*m*d) == beta(m)*beta(d)/(m*d), m, d, t)
                tested += 1
    return tested, phases


eta, tau, theta = Q("0.9995"), Q("0.0004"), Q("1.036")
a, b, c = Q("0.195"), Q("1.025"), Q("0.9989")


def exponents():
    sigma = Q(1, 24) - Q(1, 60000)
    errors = [tau/2 + 2 - (eta-tau)*sigma,
              tau/2 + Q(5, 6) + theta*(Q(7, 6)-sigma),
              tau/2 + theta + Q(1, 2)]
    margin = 1 + eta - tau - max(errors)
    require(max(errors) == Q("1.9990506") and margin == Q("0.0000494"), errors)
    require(Q(1, 4)+tau < Q(1, 2), "zero frequency")
    require(tau < a < c < eta-tau and theta-b > tau, "squares or cutoff ratio")
    require(8*c+a > 8 and 9*b > 8, "a ninth factor excludes eight large repeats")
    print(f"largest exponent={float(max(errors)):.7f} margin={float(margin):.7f}")


down = Context(prec=32, rounding=ROUND_FLOOR)
up = Context(prec=32, rounding=ROUND_CEILING)
scale = 10**12


def log_bounds(x):
    # Decimal.ln is correctly rounded to nearest. Move out one further ulp.
    lo = down.divide(x.numerator, x.denominator)
    hi = up.divide(x.numerator, x.denominator)
    return Q(down.next_minus(down.ln(lo))), Q(up.next_plus(up.ln(hi)))


def integrals(cells=2048):
    """Bound the scaled sieve functions without exchanging integrals.

    B(v)=v F_1(v)/(2 exp(gamma)) equals one up to three, then has
    derivative log(v-2)/(v-1) up to five. L_* is the integral of B(v)/v
    from 1 to U. I_* integrates h(s) B((theta-s)/a), with factor seven
    from c onwards. Both h and B((theta-s)/a) decrease in s.
    """
    def h(s):
        return theta*(b-s)/(b*s*(theta-s))

    top = theta/a - 1
    cut = theta - 3*a
    require(3 < top < 5 and a < cut < c < b < theta, top)
    step = (top-3)/cells
    low_b = high_b = scale  # bounds for scale * B(v)
    lower = int(scale*log_bounds(Q(3))[0])
    upper = 0
    prev = Q(0)
    for i in range(cells):
        u = 3 + i*step
        v = u + step
        left, right = log_bounds(v-2)
        # Lower rectangle for L on [u,v] uses B(u)/v.
        lower += int(step*low_b/v)
        low_b += int(scale*step*prev/(v-1))
        high_b += int(scale*step*right/(u-1)) + 1
        # Upper rectangle for I on [theta-av,theta-au] uses B(v).
        upper += int(a*step*h(theta-a*v)*high_b) + 1
        prev = left
    for start, end, weight in ((cut, c, 1), (c, b, 7)):
        step = (end-start)/cells
        for i in range(cells):
            upper += int(scale*weight*step*h(start+i*step)) + 1
    bound = 8/b - 1 + Q(upper, lower)
    require(bound < Q("7.996543") < Q("7.9971") < 8, lower, upper, bound)
    print(f"L_* >= {lower/scale:.12f} I_* <= {upper/scale:.12f}")
    print("8/b - 1 + I_*/L_* < 7.996543 < 7.9971 < 8")


if __name__ == "__main__":
    print("unit classes checked", local_counts())
    counts, phases = joint_counts()
    print("joint density tests", counts, "phase identities", phases)
    exponents()
    integrals()
