"""Finite tests for the balanced sieve.  Standard library, no floats."""

from fractions import Fraction
from math import isqrt


def require(ok, where):
    if not ok:
        raise ArithmeticError(where)


def factors(n):
    out = []
    p = 2
    while p * p <= n:
        while n % p == 0:
            out.append(p)
            n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out


def blocks(ps, small, den):
    """Test a product c <= n^nu using c^den <= small."""
    out = []
    for p in ps:
        if out and (out[-1] * p)**den <= small:
            out[-1] *= p
        else:
            out.append(p)
    return out


def test_blocking(limit, theta):
    primes = central = triples = tested = 0
    num, den = theta.numerator, theta.denominator
    for n in range(2, limit + 1):
        ps = factors(n)
        edge, small = n**num, n**(den - 2*num)
        # Direct test using every divisor (or its complementary divisor).
        divs = [d for d in range(1, isqrt(n) + 1) if n % d == 0]
        hit = divs[-1]**den >= edge
        central += hit
        h = 0
        for d in divs:
            if d**den > edge:
                continue
            ds = factors(d)
            if len(ds) != len(set(ds)):
                continue
            h += (-1)**len(ds)
            products = [1]
            for b in blocks(ds, small, den) + blocks(factors(n//d), small, den):
                products += [a*b for a in products]
            found = any(a*a <= n and a**den >= edge for a in products)
            require(found == hit, ("central", n, d))
            tested += 1
        if hit:
            continue
        if len(ps) == 1:
            primes += 1
            expected = 1
        elif ps[0]**den <= small:
            expected = 0
        elif len(ps) == 2:
            expected = 0
        else:
            require(len(ps) == 3 and ps[-1]**den < edge, ("triple", n))
            triples += 1
            expected = 1 - len(set(ps))
        require(h == expected, ("mobius", n, h, expected))
    return primes, central, triples, tested


def check_rows():
    # Include even representatives by translating the residue to an odd unit.
    counts = []
    residues = []
    for r in range(1, 28):
        if r % 3 == 0:
            continue
        t = r if r % 2 else r + 27
        q, rem = divmod(13*t**4 + 2*t*t - 3, 12)
        require(rem == 0, ("integrality", r))
        residues.append(q % 9)
        counts.append(sum((3*q*q + 4*q*(j-l) - 4*j*j) % 9 == 0
                          for j in range(9) for l in range(9)))
    row = [1, 2, 3, 6, 8, 4, 7, 5, 0]
    require(residues == row + row[::-1], residues)
    require(Fraction(sum(counts), 81*len(counts)) == Fraction(11, 81), counts)


def check_constants(theta):
    """Outward bounds by rational power series in y=(s-nu)/(theta-nu)."""
    nu = 1 - 2*theta
    d = theta - nu
    t, r, p = d/theta, d/nu, d/(1-nu)
    require(0 < max(t, r, p) < 1, theta)
    degree = 80
    recip = [(-r)**i/nu + p**i/(1-nu) for i in range(degree+1)]
    log = [Fraction(0)] + [t**i/i for i in range(1, degree+1)]
    lr = [Fraction(0)] * (2*degree+1)
    for i, x in enumerate(recip):
        for j, y in enumerate(log):
            lr[i+j] += x*y
    weight = lr.copy()
    for i, x in enumerate(recip):
        weight[i] += x
    er = r**(degree+1)/nu + p**(degree+1)/(1-theta)
    el = t**(degree+1)/((degree+1)*(1-t))
    # 0 <= log polynomial <= t/(1-t), exact reciprocal <= 1/(nu*(1-theta)).
    err = er/(1-t) + el/(nu*(1-theta))

    def integrate(coeff, start, power=0):
        z = (start-nu)/d
        return d * sum(x*(1-z**i)/i for i, x in enumerate(coeff, 1+power))

    def moment(start):
        return ((nu-Fraction(1, 3))*integrate(weight, start)
                + d*integrate(weight, start, 1))

    lo = Fraction("0.2848413173807")
    hi = Fraction("0.2848413173808")
    require(nu < lo < hi < Fraction(1, 3), (lo, hi))
    require(moment(lo) < -err and moment(hi) > err, "cutoff signs")
    cm = 1 - 2*integrate(lr, nu)/3
    require(Fraction("0.9104200251") < cm-err < cm+err < Fraction("0.9104200252"),
            "lower constant")
    cp_lo = cm - 2*err + 2*integrate(weight, hi)/3
    cp_hi = cm + 2*err + 2*integrate(weight, lo)/3
    require(Fraction("1.2780161045") < cp_lo < cp_hi < Fraction("1.2780161046"),
            "upper constant")
    print("0.9104200251 < C- < 0.9104200252")
    print("1.2780161045 < C+ < 1.2780161046")


if __name__ == "__main__":
    check_rows()
    print("all 18 unit classes modulo 27: divisibility by 9 has mass 11/81")
    theta = Fraction(19, 50)
    nu = 1 - 2*theta
    margin = 1 - (3*theta - 1)**2/(6*nu*theta**2)
    require(margin == Fraction(11771, 12996) > Fraction(905, 1000), margin)
    print("lower bound before the two analytic errors:", margin)
    check_constants(theta)
    total = 0
    for cut in (theta, Fraction(2, 5), Fraction(7, 20)):
        result = test_blocking(50000, cut)
        total += result[-1]
        print(cut, "primes, central, noncentral triples above cutoff, tests:", result)
    require(total == 493851, total)
    print("all central-divisor tests passed:", total)
