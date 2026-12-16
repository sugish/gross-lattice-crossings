"""Two exact examples near 7/40. Run with Python 3.9 or later.

The mathematical inputs are the fixed-axis parametrization and the
uniform truncation estimate of proof.md, sections 1 and 2.
The full enumeration is independent of the usual profile generator.
The last step compares the results with predict.py.

Here is the finite comparison argument. Let p >= 3*10**9. Take either
(R, t, A) = (720, 7/40, 120) or (732, 32/183, 122), so t = 1/6 + 1/A.
For d > R the volume bound 27*d**3 <= 256*p**2 gives
d <= U = 9*p**(2/3)/4. Convexity bounds 6/d + d/p by its maximum at
R+1 and U. At U use U >= 2250000 and U/p <= 9/4000. Both endpoint
bounds are strictly less than 1/A. Hence every such h/p is below t.

For d <= R we have p > R**3. A right lattice without the primitive
minimum of the left gives h <= d. Otherwise use the profile formula
h/p = 4*m/d + T**2/(d*p), with the correction less than R**2/(32*p).
Distinct scores are separated by at least 4/R**2, and a score other
than t differs from t by at least 1/(R*denominator(t)). Both gaps are
larger than the correction. Thus the largest score, breaking ties by
the largest T**2/d, determines B whenever the score reaches t.
If no score reaches t we can still conclude B/p < t. The correction
is strictly positive since T=0 would imply d divides 4*m*p and hence
d divides 4*m, impossible for 0 < 8*m < d. In particular it is the
score, not the exact ratio, that hits 7/40 in the first example.
"""

from fractions import Fraction
from itertools import permutations
from math import gcd, isqrt, prod


LOWER = 3_000_000_000
FACTORS = (3, 7, 11, 31, 59, 79, 13, 17, 19, 23, 37, 41, 43, 47,
           67, 71, 167, 191, 239, 263, 311, 359, 383, 431, 479)


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def certified_prime(k):
    """Prove p = 1 + 8*k*F prime, with F the odd squarefree product.

    For any prime r dividing p, the order of 2 mod r divides p-1, but
    divides none of (p-1)/q for q dividing F. Thus F divides the order
    and r-1, so r exceeds sqrt(p). No probable-prime test is needed.
    """
    require(len(set(FACTORS)) == len(FACTORS), "duplicate factor")
    for q in FACTORS:
        require(q >= 3 and all(q % j for j in range(2, isqrt(q) + 1)),
                f"bad factor {q}")
    f = prod(FACTORS)
    p = 1 + 8 * k * f
    require(f * f > p >= LOWER, "prime certificate size")
    require(pow(2, p - 1, p) == 1, "Fermat check")
    for q in FACTORS:
        require(gcd(pow(2, (p - 1) // q, p) - 1, p) == 1, f"order at {q}")
    return p


def check_bounds(R, t, A):
    """Check the rational inequalities used in the comparison."""
    require(t == Fraction(1, 6) + Fraction(1, A), "threshold")
    require(Fraction(6, R + 1) + Fraction(R + 1, LOWER) < Fraction(1, A),
            "lower endpoint")
    require(Fraction(6, 2250000) + Fraction(9, 4000) < Fraction(1, A),
            "upper endpoint")
    require(R**3 < LOWER and Fraction(R, LOWER) < t, "fixed axes")
    correction = Fraction(R**2, 32 * LOWER)
    require(correction < min(Fraction(4, R**2), Fraction(1, R*t.denominator)),
            "separation")


def profile(d, k, b, w, u, v):
    result = set()
    # Completing squares gives x^2 < k/2 and y^2 < b/2.
    for x in range(-isqrt(k), isqrt(k) + 1):
        for y in range(-isqrt(b), isqrt(b) + 1):
            m = b*x*x - w*x*y + k*y*y
            if not 0 < 8*m < d:
                continue
            lam = (w*u - 2*b*v)*x + (w*v - 2*k*u)*y
            j = max(r for r in range(1, isqrt(m) + 1) if m % (r*r) == 0)
            for z in range(j):
                if gcd(x, y, z) == 1:
                    result.add((m, (d*z + lam) % (d*j)))
    return frozenset(result)


def directions(p, d):
    models = {}
    for k in range(1, isqrt(d // 3) + 1):
        for w in range(k + 1):
            b, rem = divmod(d + w*w, 4*k)
            if rem or b < k or gcd(k, b, w) > 1:
                continue
            # Take (v,u) modulo A Z^2 for A = [[2k,w],[w,2b]].
            # Translating by A shifts lambda by d times an integral
            # linear form, absorbed by a unimodular change of z, and
            # preserves the congruence for c. The first projection of
            # A Z^2 is g Z and its vertical step is d/g by the index.
            g = gcd(2*k, w)
            for v in range(g):
                for u in range(d // g):
                    if (p + k*u*u - w*u*v + b*v*v) % d:
                        continue
                    models[profile(d, k, b, w, u, v)] = (k, b, w, u, v)
    for X, Y in permutations(models, 2):
        require(bool(X - Y), f"missing directional difference at {d}")
        # Sign symmetry gives the least absolute T by taking the
        # smallest nonnegative representative of the first layer.
        m, T = min(X - Y)
        require(0 < 32*T*T < d**3, f"centering at {d}")
        require((4*p*m + T*T) % d == 0, f"nonintegral norm at {d}")
        yield (Fraction(4*m, d), Fraction(T*T, d), d, m, T,
               models[X], models[Y])


def check_example(k, expected_counts, expected_head, expected_B):
    p = certified_prime(k)
    print(f"k = {k}, certified prime p = {p}")
    rows = [row for d in range(3, 733) for row in directions(p, d)]
    short = [row for row in rows if row[2] <= 720]
    require((len(short), len(rows)) == expected_counts, "direction counts")
    print(f"ordered distinct profiles through 720 and 732: {len(short)}, {len(rows)}")
    head = max(rows)
    require(head == max(short), "new winner above 720")
    require(head[2:5] == expected_head, "winning (d,m,T)")
    score, correction, d, m, T, X, Y = head
    require(score >= Fraction(32, 183), "threshold for 732")
    at_cut = sorted(row[2:5] for row in rows if row[0] >= Fraction(7, 40))
    require(at_cut == ([(160, 7, 34), (160, 7, 66)] if k == 79 else []),
            "directions reaching 7/40")
    B = p*score + correction
    require(B == expected_B, "B")
    require((40*B > 7*p) if k == 79 else (40*B < 7*p), "side of 7/40")
    print(f"at or above score 7/40: {at_cut}")
    print(f"winning models (k,b,W,u,v): {X} against {Y}")
    print(f"(d,m,T) = {(d,m,T)}, score = {score}, correction = {correction}")
    print(f"B(p) = {B}")
    return p, int(B), score, d


def compare_predictor():
    # The unpruned calculations below do not call the predictor.
    first = check_example(79, (2522, 2534), (160, 7, 66),
                          92031508993158257160115109739048573128693304736)
    other = check_example(16, (2110, 2166), (183, 8, 71),
                          18624742380654760488138790377925817228190386103)
    from predict import predict
    for p, B, score, d in (first, other):
        result = predict(p, certified_prime=True)
        if 40*B > 7*p:
            require((result["B"], result["d"], result["slope"]) == (B, d, str(score)),
                    "predictor mismatch above cutoff")
            require(result["signed_counts"] == [2, 0], "witness counts")
        else:
            require(B <= result["upper_bound"] and 40*result["upper_bound"] < 7*p,
                    "predictor mismatch below cutoff")
            require((result["fixed_slope"], result["fixed_d"]) == (str(score), d),
                    "predictor mismatch on the restricted maximum")
    print("Both examples agree with the predictor.")



if __name__ == "__main__":
    check_bounds(720, Fraction(7, 40), 120)
    check_bounds(732, Fraction(32, 183), 122)
    compare_predictor()
