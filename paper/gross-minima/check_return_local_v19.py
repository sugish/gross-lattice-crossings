"""Exact finite checks for return-haar-v19.md, Sections 2 and 3.

Run from the repository root with Python 3.9 or later:
    python -B -S paper/gross-minima/check_return_local_v19.py

Expected totals:
    low: 28 moduli, 36272 primitive blocks (8856 at square moduli)
    high: 425 blocks, 32880 labels (6966 with gcd(k,d)>1), 28737 repeats
    mixed: 455625 residue vectors for D=675
    OK

All arithmetic is integral. These are regression tests on finite sets.
They do not test the power savings, truncation errors or prime asymptotics.
"""

from math import gcd, isqrt


def check(condition, *witness):
    if not condition:
        raise AssertionError(witness)


def ramanujan(d, h):
    """Sum of exp(2 pi i j h/d) over units j, via prime powers."""
    result = 1
    q = 2
    while q <= d:
        if d % q == 0:
            power = 1
            while d % q == 0:
                power *= q
                d //= q
            if h % power == 0:
                result *= power - power // q
            elif h % (power // q) == 0:
                result *= -(power // q)
            else:
                return 0
        q += 1
    return result


def low():
    """Enumerate primitive singular blocks modulo d and all input vectors.

    For nonsquares let T[z] count all (C,v) giving z=Q_C(v)/2 mod d.
    The sum over units of the squared Fourier magnitudes of T equals
    sum_{x,y} T[x] T[y] c_d(x-y), with c the Ramanujan sum. Testing zero
    checks every unit frequency, without needing complex approximations.
    For squares test the sum over frequencies separately for every C and
    every possible unit residue p. Normalizing factors d^-2 are omitted.
    """
    moduli = [*range(3, 52, 2), 63, 75, 81]
    blocks = square_blocks = 0
    for d in moduli:
        square = isqrt(d) ** 2 == d
        units = [p for p in range(d) if gcd(p, d) == 1]
        c = [ramanujan(d, h) for h in range(d)]
        inv2 = (d + 1) // 2
        total = [0] * d
        for a in range(d):
            ay = [(a * y * y * inv2) % d for y in range(d)]
            for b in range(d):
                for u in range(d):
                    if (a * b - u * u) % d or gcd(a, b, u, d) != 1:
                        continue
                    blocks += 1
                    counts = [0] * d if square else total
                    for x in range(d):
                        bx = b * x * x * inv2 % d
                        ux = u * x % d
                        for y, ay2 in enumerate(ay):
                            counts[(bx - ux * y + ay2) % d] += 1
                    if square:
                        square_blocks += 1
                        for p in units:
                            s = sum(t * c[(z + p) % d] for z, t in enumerate(counts))
                            check(s == 0, "square", d, a, b, u, p, s)
        if not square:
            energy = sum(tx * ty * c[(x - y) % d]
                         for x, tx in enumerate(total) for y, ty in enumerate(total))
            check(energy == 0, "nonsquare", d, energy)
    check((blocks, square_blocks) == (36272, 8856), blocks, square_blocks)
    print(f"low: {len(moduli)} moduli, {blocks} primitive blocks "
          f"({square_blocks} at square moduli)")


def high():
    """Check the dual norm attached to each phase, including proper divisors.

    Enumerate primitive even-diagonal C with 2<=a,b<=54, positive odd u<=13,
    and 1<=D<=1000 divisible by a nontrivial square. Choose e=(1,i) with
    A=Q_C(e) a unit. Keep |x|,|y|<=4 and 0<Q_C(x,y)<D. For each d>1 dividing
    D, k=D/d, k|r, the label (D,d,A*(r/k)^2 mod d) must determine the norm
    across all C, even when k cannot be inverted modulo d.
    """
    norms = {}
    blocks = labels = noncoprime = repeats = 0
    for a in range(2, 55, 2):
        for b in range(2, 55, 2):
            for u in range(1, 14, 2):
                D = a * b - u * u
                if not 1 <= D <= 1000 or gcd(a, b, u) != 1:
                    continue
                if all(D % (q * q) for q in range(3, isqrt(D) + 1, 2)):
                    continue
                blocks += 1
                i = next(i for i in range(D) if gcd(b - 2*u*i + a*i*i, D) == 1)
                A = b - 2*u*i + a*i*i
                inv = pow(2*A, -1, D)
                divisors = [d for d in range(3, D + 1, 2) if D % d == 0]
                for x in range(-4, 5):
                    for y in range(-4, 5):
                        m = b*x*x - 2*u*x*y + a*y*y
                        if not 0 < m < D:
                            continue
                        r = inv * ((b - u*i)*x + (a*i - u)*y) % D
                        check((4*A*r*r - m) % D == 0, "norm", D, a, b, u, x, y)
                        for d in divisors:
                            k = D // d
                            if r % k:
                                continue
                            labels += 1
                            noncoprime += gcd(k, d) > 1
                            label = (D, d, A * (r // k)**2 % d)
                            repeats += label in norms
                            old = norms.setdefault(label, m)
                            check(old == m, "collision", label, old, m, a, b, u, x, y)
    check((blocks, labels, noncoprime, repeats) == (425, 32880, 6966, 28737),
          blocks, labels, noncoprime, repeats)
    print(f"high: {blocks} blocks, {labels} labels "
          f"({noncoprime} with gcd(k,d)>1), {repeats} repeats")


def mixed():
    """Both diagonal entries are nonunits, but e=(1,1) works for D=675."""
    a, b, u = 18, 50, 15
    D = a*b - u*u
    A = a + b - 2*u
    check(D == 675 and gcd(a, D) > 1 and gcd(b, D) > 1 and gcd(A, D) == 1, D, A)
    inv = pow(2*A, -1, D)
    for x in range(D):
        for y in range(D):
            r = inv * ((b-u)*x + (a-u)*y) % D
            m = b*x*x - 2*u*x*y + a*y*y
            check((4*A*r*r - m) % D == 0 and
                  (b*x - u*y - 2*r*(b-u)) % D == 0 and
                  (a*y - u*x - 2*r*(a-u)) % D == 0, "mixed", x, y)
    print(f"mixed: {D*D} residue vectors for D={D}")


if __name__ == "__main__":
    low()
    high()
    mixed()
    print("OK")
