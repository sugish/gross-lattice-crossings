"""Check the x > 20 lower-tail formula and its endpoint, using spectrum.csv.

Run python -B -O check_tail20.py. The input has one row per d < 300 and
unit residue. No comparison uses floating-point arithmetic. See tail.md.
"""
import argparse
import csv
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt
from pathlib import Path

UNITS = (1, 5, 7, 11, 13, 17, 19, 23)
SCALE = (0, 1, 4, 3, 8, 1, 12)
ALLOWED = {1: (23,), 2: (17,), 3: (13,), 4: (13, 19), 5: (23,), 6: (19,)}
KERNEL = (1, 5, 7, 11)
OUTSIDE = (13, 17, 19, 23)
FIXED = {11, 31, 59, 79}
HALF = F(31, 2)


def check(test, *where):
    if not test:
        raise ArithmeticError(where)


def prime(q):
    return q >= 2 and all(q % j for j in range(2, isqrt(q)+1))


def factors(d):
    qs = []
    for q in range(2, isqrt(d)+1):
        if d % q == 0:
            if q > 3:
                qs.append(q)
            while d % q == 0:
                d //= q
    if d > 3:
        qs.append(d)
    return tuple(qs)


def read_levels(path):
    # None means the limiting score is <= 1/6. A rational value t means
    # the row exceeds 1/6 + 1/(6x) exactly for x > t.
    seen, rows = set(), {}
    with path.open(encoding="utf-8-sig", newline="") as src:
        for row in csv.DictReader(src):
            d, r, m = (int(row[k]) for k in ("d", "r", "m"))
            check((d, r) not in seen and 3 <= d < 300, "input row", d, r)
            seen.add((d, r))
            check(F(4*m, d) == F(int(row["slope_num"]), int(row["slope_den"])),
                  "score", d, r)
            t = F(d, 24*m-d) if 24*m > d else None
            signs = tuple(q if pow(-6*r, (q-1)//2, q) == 1 else -q for q in factors(d))
            for a in UNITS:
                if (r-a) % gcd(24, d) == 0:
                    key = d, a, signs
                    check(rows.setdefault(key, t) == t, "sign ambiguity", key)
    check(seen == {(d, r) for d in range(3, 300) for r in range(1, d)
                   if gcd(d, r) == 1}, "missing row")
    for d in range(3, 300):
        for a in UNITS:
            for sig in product(*[(q, -q) for q in factors(d)]):
                check((d, a, sig) in rows, "missing signs", d, a, sig)
    hits = [(d, a, set(sig), t) for (d, a, sig), t in rows.items() if t is not None]
    print("Short axes:", len(seen), "unit rows,", len(hits), "positive thresholds")
    return hits


def local(w, b, a):
    c = SCALE[w]
    return any((a+6*u*u-w*u*v+b*v*v) % c == 0
               for u, v in product(range(c), repeat=2))


def long_conditions():
    for w in range(1, 7):
        c = SCALE[w]
        got = set()
        for b in range(24):
            d = 24*b-w*w
            m, rem = divmod(d, c)
            ok = gcd(6, b, w) == 1 and local(w, b, 1)
            if gcd(6, b, w) == 1:
                check(not rem and gcd(m, 6) == 1, "scale", w, b)
            check(ok == (not rem and m % 24 in ALLOWED[w]), "local", w, b)
            if ok:
                got.add(m % 24)
        check(got == set(ALLOWED[w]), w, got)
    check({r*s % 24 for r, s in product(KERNEL, repeat=2)} == set(KERNEL),
          "kernel")
    check(local(6, 17, 7) and 24*17-36 == 12*31, "axis 372")
    cmax = {r: max(F(w*w, SCALE[w]) for w in ALLOWED if r in ALLOWED[w])
            for r in OUTSIDE}
    check(cmax == {13: 3, 17: 1, 19: 3, 23: 25}, cmax)
    for e5, e7 in product((-1, 1), repeat=2):
        best = []
        for q in OUTSIDE:
            # Larger cofactors n >= 25 always have cmax/n <= 1.
            values = [cmax[q*n % 24]/n for n in KERNEL
                      if not (n == 5 and e5 < 0 or n == 7 and e7 < 0)]
            best.append(max(values))
        check(best == [3, F(25, 7) if e7 > 0 else 1, 5 if e5 > 0 else 3, 25],
              "cofactors", e5, e7, best)


def simplify(hits, e5, e7):
    fixed = FIXED | {5*e5, 7*e7}
    out = {}
    for _, a, sig, t in hits:
        if a != 1 or any(-q in fixed for q in sig):
            continue
        left = sig - fixed
        check(len(left) <= 1, "multiple signs", left)
        q = next(iter(left), 0)
        out[q] = min(t, out.get(q, t))
    return out


def short_conditions(hits):
    survivors = []
    for a in UNITS:
        for sig in product((11, -11), (13, -13), (31, -31)):
            if any(d in {31, 39, 44, 143, 248} and z == a and s <= set(sig) and t <= HALF
                   for d, z, s, t in hits):
                continue
            if a == 7 and 31 in sig:  # axis 372, x > 31/3
                continue
            survivors.append((a, sig))
    check(survivors == [(1, (11, -13, 31))], "core", survivors)
    for q in FIXED:
        check(any(a == 1 and sig == {-q} and t <= HALF for _, a, sig, t in hits), q)
    for e5, e7 in product((-1, 1), repeat=2):
        actual = simplify(hits, e5, e7)
        expected = {q: F(q, 3) for q in (13, 37, 61)}
        expected.update({q: F(7*q, 25) if e7 > 0 else F(q) for q in (17, 41)})
        expected[19] = F(19, 5)
        expected.update({q: F(q, 25) for q in (23, 47, 71, 167, 191, 239, 263)})
        if e5 > 0:
            expected[43] = F(43, 5)
        else:
            expected[0] = F(20)  # unconditional obstruction from 160
        check(actual == expected, "short thresholds", e5, e7, actual)
    print("Local and finite threshold tables verified, including x = 20.")


def direct(hits, x, inclusive):
    # Independent numerical regression. Visit every (w,b), even those
    # whose m has repeated prime factors. A long row triggers iff all its
    # factors have positive sign. Remove clauses implied by singletons.
    test = (lambda y: y <= x) if inclusive else (lambda y: y < x)
    total = F(0)
    for e5, e7 in product((-1, 1), repeat=2):
        fixed = FIXED | {5*e5, 7*e7}
        clauses = []
        for _, a, sig, t in hits:
            if a == 1 and test(t) and not any(-q in fixed for q in sig):
                clauses.append(sig-fixed)
        if set() in clauses:
            continue
        for w in range(1, 7):
            for b in range(6, int((w*w*(x+1)) // 24)+1):
                d = 24*b-w*w
                if d < 300 or not test(F(d, w*w)):
                    continue
                if gcd(6, b, w) != 1 or not local(w, b, 1):
                    continue
                sig = set(factors(d))
                if not any(-q in fixed for q in sig):
                    clauses.append(sig-fixed)
        blocked = {next(iter(s)) for s in clauses if len(s) == 1}
        check(all(q > 0 for q in blocked) and all(s & blocked for s in clauses),
              "unreduced clause", x, e5, e7)
        total += F(1, 2**(9+len(blocked)))  # 3 residue bits, six fixed signs
    return total


def prediction(x, inclusive):
    qs = [q for q in range(5, int(25*x)+1) if prime(q)]
    def pi(r, y):
        return sum(q % 24 == r and (q <= y if inclusive else q < y) for q in qs)
    n = pi(13, 3*x) + pi(17, x) + pi(19, 5*x) + pi(23, 25*x)
    m = pi(17, 25*x/7) - pi(17, x)
    extra = x < 20 or x == 20 and not inclusive
    extra_factor = 1+2**(pi(19, 5*x)-pi(19, 3*x)) if extra else 1
    return extra_factor * F(2**m+1, 2**(9+n+m))


def dyadic(value):
    d = value.denominator
    check(d & (d-1) == 0, "denominator", d)
    return str(value) if d == 1 else f"{value.numerator}/2^{d.bit_length()-1}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", type=Path, default=Path(__file__).with_name("spectrum.csv"))
    hits = read_levels(parser.parse_args().csv)
    long_conditions()
    short_conditions(hits)
    for x in map(F, (16, 20, 21, 41, 300, "7559/25", 353, "7679/25")):
        values = []
        for inclusive in (False, True):
            value = direct(hits, x, inclusive)
            check(value == prediction(x, inclusive), "direct enumeration", x, inclusive)
            values.append(value)
        print(f"x={x}: P(Y<=t)={dyadic(values[0])}, atom={dyadic(values[0]-values[1])}")


if __name__ == "__main__":
    main()
