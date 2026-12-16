"""Two prime cubic discriminants in extremal classes mod 23. Python 3.9+.

B uses the directional theorem. L concerns one explicit ordered pair.
We do not identify L with the unequal-minimum maximum U(p).
"""

from fractions import Fraction
from math import gcd, isqrt, prod


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def trial_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


# Distinct certified prime divisors of n-1, all with witness 2.
# Each row uses trial division or an earlier row for its factors.
CERT = [
    (33943381597163, (280921, 4363)),
    (203660289582979, (33943381597163,)),
    (63396556548655461285043067, (203660289582979,)),
    (64765232721776538007387093985389053611, (63396556548655461285043067,)),
    (5828870944959888420664838458685014824991, (64765232721776538007387093985389053611,)),
    (13528284323038621, (485654479,)),
    (23056321530913591120315321, (13528284323038621,)),
    (88213486177275399626326418147, (23056321530913591120315321,)),
]


def certify():
    known = set()
    for n, factors in CERT:
        F = prod(factors)
        require(n > 1 and len(set(factors)) == len(factors), "certificate")
        require((n-1) % F == 0 and F*F > n, "Pocklington size")
        require(pow(2, n-1, n) == 1, "Fermat")
        for q in factors:
            require(q in known or trial_prime(q), "prime factor")
            require(gcd(pow(2, (n-1)//q, n)-1, n) == 1, "Pocklington gcd")
        known.add(n)
    return known


def discriminant(r, D):
    G = 13*r**4 + 2*r*r - 3
    require(G % 12 == 0, "integral q")
    q = G // 12
    return 3*q*q + (r+1-D)*q - ((r+1)//2)**2


def pair_norm(r, D, p):
    # Check the inequalities of delay-cubic-order.md at these specific r.
    k, m, W = r*r, r+1, r*r-1
    A, d = 3*m//2, (13*k*k + 2*k - 3)//3
    e, u = d-D, d//2-m
    require(d*e-u*u == 4*p and 0 < 2*u <= e < d, "plane")
    require(e % 4 == u % 2 == (A*W-u) % (2*r) == 0, "labels")
    require((W*W+d) % (4*k) == (A*A+e) % 4 == 0, "completion")
    num = 12*k*d - 10*r**3 + (35-16*D)*k - 8*r + 4*D - 17
    L = num // 12
    require(12*L == num and d < L < k*e < p, "exterior norm")
    require(16*p > d*d and 4*p > k*k*e and 4*k*p > d*d, "heights")
    # Independently round the shifted first coordinate at height one.
    shift = A*d + u*W
    a = (shift + r*d) // (2*r*d)
    require(abs(2*r*d*a - shift) < r*d, "unique rounding")
    v = 2*k*a - r*A
    require(d*v*v - 2*r*u*v*W + k*e*W*W + 4*k*p == 4*k*k*L, "vector")
    # Q_Y(a,b) >= (e-u)(a^2+b^2) forces the Eisenstein shell k.
    # The constant term in (2) then excludes every collision.
    require(abs(L-k*d)*(e-u) + (m+D)*L < d*(e-u), "shell reduction")
    require(2*r**3 - 43*k + 8*r - 4*D + 17 > 0, "no collision")
    return L


def j_interval(p, L):
    # x^8 = 48p/169. Bound each term in J separately by rational endpoints.
    S = 10**60
    a = isqrt(isqrt(isqrt(48*p*S**8 // 169)))
    require(169*a**8 <= 48*p*S**8 < 169*(a+1)**8, "eighth root")
    lo, hi = Fraction(a, S), Fraction(a+1, S)

    def bound(x, y):
        return (13*x**4 - y*y)/3 - 11*y/6 - L/(x*x)

    scale = 10**12
    n = bound(lo, hi)*scale // 1
    require(n < scale*bound(lo, hi) and scale*bound(hi, lo) < n+1, "J interval")

    def decimal(v):
        return f"{v//scale}.{v%scale:012d}"

    return f"{decimal(n)} < J(p,L) < {decimal(n+1)}"


def check(known, D, residue, r, target, correction):
    require(r > 24 and r % 4 == 3 and r % 23 == residue and trial_prime(r), "index")
    p = discriminant(r, D)
    require(p in known and p % 23 == target, "certified discriminant")
    skipped = 0
    for s in range(27, r, 4):
        if s % 23 == residue and trial_prime(s):
            N = discriminant(s, D)
            require(N > 2 and pow(2, N-1, N) != 1, "earlier composite")
            skipped += 1
    # For a prime nonsquare modulo 23 the directional theorem uses
    # the unique h in [1,11] with h^2 = -8p mod 23.
    require(pow(p, 11, 23) == 22, "nonsquare")
    roots = [h for h in range(1, 12) if (h*h+8*p) % 23 == 0]
    B = (8*p+121)//23
    require(len(roots) == 1 and roots[0]**2 == 23*B-8*p == correction, "B")
    L = pair_norm(r, D, p)
    print(f"D={D} r={r} earlier composites with r>=24: {skipped} p={p}")
    print(f"p mod 23={target} 23B-8p={correction} L={L}")
    print(j_interval(p, L))



def check_expansions():
    # Truncated series in u=1/R through u^6, ascending powers.
    # Solve y^4 = 48 P(R) u^8 / 169 recursively, with y = (x/R)^2.
    def mul(a, b):
        return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(7)]

    for t in (-1, 1):
        for D in range(8 if t == 1 else 4, 557, 4):
            q = [Fraction(v, 12) for v in (13, 0, 2, 0, -3, 0, 0)]
            b = [0, 0, 0, 1, t-D, 0, 0]
            # (R+t)^2 u^8 / 4 contributes u^6 / 4 at this precision.
            target = [48*(3*c+e)/169 for c, e in zip(mul(q, q), mul(q, b))]
            target[6] -= Fraction(12, 169)
            y = [Fraction(1)] + [0]*6
            for i in range(1, 7):
                sq = mul(y, y)
                y[i] = (target[i]-mul(sq, sq)[i])/4
            sq = mul(y, y)
            require(mul(sq, sq) == target, "series root")
            sixth = mul(y, sq)
            # Real L(R)*u^6. The normalized third power (x/R)^3
            # is needed only through u^3 and the second through u^2.
            ell = [4*a + Fraction(c, 12) for a, c in zip(
                q, (0, 0, 0, -10, 22*t-16*D+13, -2-6*t, 4*D-10*t-7))]
            gamma = Fraction(52*D-130*t-249, 156)
            third = [0, 0, 0, 1, 0, 3*y[2]/2, 3*y[3]/2]
            residual = [(13*s-w)/3 - l - Fraction(11, 6)*v - gamma*h
                        for s, w, l, v, h in zip(sixth, [0, 0]+sq[:5], ell,
                                                third, [0]*4+y[:3])]
            rho = Fraction(144*t-60*D+29, 156)
            require(rho < 0 and residual == [0]*5+[Fraction(26*t-1, 52), rho],
                    ("expansion", t, D))
    print("Signed correction and constant term verified on both periods.")


def check_table():
    # Full period in r (denominators cleared), and in D for outputs mod 552.
    M = 24*23
    units = [u for u in range(48*M) if gcd(u, 48*M) == 1]
    by_class = {}
    by_alpha = {}
    branches = {5: 0, 22: 0, "either": 0}
    for t in (1, -1):
        start = 8 if t == 1 else 4
        lifts = []
        for u in units:
            if (u+t) % 4:
                continue
            q = (13*u**4 + 2*u*u - 3)//12
            lifts.append((q % M, (3*q*q + (u+t)*q - ((u+t)//2)**2) % M))
        for D in range(start, start+M, 4):
            digit = 52*D-130*t-249
            # Independent computation in F_23 using the cleared octic.
            image = {}
            for v in range(1, 23):
                G = 13*v**4 + 2*v*v - 3
                c = (G*G + 4*(v+t-D)*G - 12*(v+t)**2)*pow(48, -1, 23) % 23
                if c:
                    image.setdefault(c, set()).add(v)
            if D < start+92:
                for c in (5, 22):
                    branches[c] += int(c in image)
                branches["either"] += int(5 in image or 22 in image)
            roots = {
                (1, 8): (set(), {5}),
                (-1, 4): (set(), {1, 2, 14}),
                (1, 12): ({11}, {20}),
                (-1, 8): (set(), {5}),
                (1, 16): ({18}, {4, 6}),
            }
            if (t, D) in roots:
                require((image.get(5, set()), image.get(22, set())) == roots[t, D],
                        ("table", t, D))
            # Compare the complete set modulo 552 with the product of local sets.
            actual = {(v % 23, v % 24) for q, X in lifts
                      if gcd(v := (X-D*q) % M, M) == 1}
            expected = {(c, a) for c in image for a in (7, 11, 19, 23)
                        if (a+D) % 8 == 3}
            require(actual == expected, ("classes", t, D))
            for c, a in actual:
                by_class[c] = min(digit, by_class.get(c, digit))
                by_alpha[c, a] = min(digit, by_alpha.get((c, a), digit))
    require(branches == {5: 31, 22: 30, "either": 40}, branches)
    require(len(by_alpha) == 88, "missing residue")
    for c in range(1, 23):
        expected = 89 if c in (9, 20) else 245 if c in (5, 11, 14, 17, 21) else 37
        require(by_class[c] == expected, ("minimum", c))
    require([by_alpha[17, a] for a in (7, 11, 19, 23)] == [245, 1129, 1129, 245],
            "modulo 24 refinement")
    for alpha in [None, 7, 11, 19, 23]:
        row = [by_class[c] if alpha is None else by_alpha[c, alpha] for c in range(1, 23)]
        print(f"p mod 24 = {alpha or 'any'}: {row}")
    print("Admissible parameter classes per 46:", branches)

if __name__ == "__main__":
    check_table()
    check_expansions()
    primes = certify()
    check(primes, 12, 11, 79867, 5, 121)
    check(primes, 8, 5, 3547, 22, 100)
