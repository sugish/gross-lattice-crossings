"""Exact atom weights by subtraction of disjoint residue conditions.

Run python -B -O check_law.py [--csv PATH]. No stored local table is needed.
Times x=1/(6*slope-1) increase as the slope decreases. A signed prime +q
or -q prescribes the sign of the Legendre symbol (-6*p/q).
"""
import argparse
import csv
import json
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import gcd
from pathlib import Path

import check_spectrum as axes


def check(test, *where):
    if not test:
        raise ArithmeticError(where)


UNITS = (1, 5, 7, 11, 13, 17, 19, 23)
FIXED = frozenset((5, 11, 31, 59, 79))
OUT = {13: 3, 17: 1, 19: 5, 23: 25}
PRIMES = tuple(q for q in range(5, 36*300+1) if axes.prime(q))


def factors(n):
    return tuple(q for q in PRIMES if q <= n and n % q == 0)


def signed(q, r):
    return q if pow(-6*r, (q-1)//2, q) == 1 else -q


def short_events():
    """Verify the sign reduction for the actual score, including inactive rows."""
    rows = axes.generate(299, False)
    check(len(rows) == 27316, len(rows))
    obs = {}
    for d, r, _, _, high, _, _, m, *_ in rows:
        time = Q(d, 24*m-d) if high else None
        signs = frozenset(signed(q, r) for q in factors(d))
        for a in UNITS:
            if (a-r) % gcd(24, d) == 0:
                key = d, a, signs
                check(obs.setdefault(key, time) == time, key)
    for d in range(3, 300):
        for a in UNITS:
            for signs in product(*[(q, -q) for q in factors(d)]):
                key = d, a, frozenset(signs)
                time = obs[key]
                if time is not None:
                    yield time, a, key[2], d


def small_moduli():
    """All local tests at 2 and 3, including valuation of the determinant."""
    table = {}
    for w, c in enumerate((1, 4, 3, 8, 1, 12), 1):
        for b in range(24):
            if gcd(6, w, b) != 1:
                continue
            d = 24*b-w*w
            check(d % c == 0 and gcd(d//c, 6) == 1, w, b)
            reps = {(-6*u*u+w*u*v-b*v*v) % c
                    for u, v in product(range(c), repeat=2)}
            for a in UNITS:
                ok = {1: True, 2: (b+a) % 4 == 0, 3: (b+a) % 3 == 0,
                      4: (b+a) % 8 in (0, 6), 5: True, 6: (b+a) % 12 == 0}
                check((a % c in reps) == ok[w], w, b, a)
                table[w, b, a] = ok[w]
    return table


def long_events(limit):
    tests = small_moduli()
    for w in range(1, 7):
        for b in range(6, ((limit+1)*w*w)//24+1):
            d = 24*b-w*w
            if d < 300 or gcd(6, w, b) != 1:
                continue
            signs = frozenset(factors(d))
            for a in UNITS:
                if tests[w, b % 24, a]:
                    yield Q(d, w*w), a, signs, d


def weight(cube):
    return Q(1, 8 << len(cube))


def disjoint(events):
    """Split a surviving partial assignment at its first failed sign.

    The lists for a fixed a are disjoint. The matching part gets its
    first score now. Later events, even ties, cannot count it twice.
    """
    rest = {a: [frozenset()] for a in UNITS}
    masses = defaultdict(Q)
    for time, a, signs, _ in sorted(events, key=lambda r: (r[0], len(r[2]))):
        kept = []
        for cube in rest[a]:
            if any(-q in cube for q in signs):
                kept.append(cube)
                continue
            for q in sorted(signs-cube, key=abs):
                kept.append(cube | {-q})
                cube = cube | {q}
            masses[time] += weight(cube)
        rest[a] = kept
    remaining = sum(weight(c) for row in rest.values() for c in row)
    check(sum(masses.values())+remaining == 1, "total")
    return masses, remaining


def check_reduction(events):
    """Finite implications needed for the formula at every real x>20."""
    early = [e for e in events if e[0] <= 20]
    # The surviving disjoint cubes must force a=1 and all five signs.
    for a in UNITS:
        forced = [] if a != 1 else sorted(FIXED)
        tests = [frozenset({-q}) for q in forced] or [frozenset()]
        for forbidden in tests:
            # Count the union of all early successes on this slice.
            restricted = [(t, b, s | forbidden, d) for t, b, s, d in early
                          if b == a and not any(-q in s for q in forbidden)]
            check(sum(disjoint(restricted)[0].values()) == weight(forbidden),
                  "early", a, forbidden)
    short = [(t, s) for t, a, s, d in events if a == 1 and d < 300]
    for sigma in (-7, 7):
        fixed = FIXED | {sigma}
        rates = dict(OUT)
        if sigma == 7:
            rates[17] = Q(25, 7)
        # Each remaining short event entails an excluded prime.
        for t, signs in short:
            if not any(-q in fixed for q in signs):
                check(any(q > 0 and q % 24 in rates and
                          q <= max(t, 20)*rates[q % 24] for q in signs),
                      "uncovered short event", sigma, t, signs)
        # Conversely check every witness whose natural axis is too short.
        scales = {13: 3, 17: 7 if sigma == 7 else 4, 19: 5, 23: 1}
        for q in PRIMES:
            r = q % 24
            if r in scales and scales[r]*q < 300:
                check(any(s <= fixed | {q} and t <= max(20, Q(q)/rates[r])
                          for t, s in short), "missing short witness", q, sigma)


def tail(x, after=False):
    """Within the replay range x<=300. Include equality for the right limit."""
    x = Q(x)
    check(20 <= x <= 300, x)
    if x == 20 and not after:
        return Q(9, 2**28)
    def pi(r, y):
        return sum(q % 24 == r and (q <= y if after else q < y) for q in PRIMES)
    n = sum(pi(r, c*x) for r, c in OUT.items())
    m = pi(17, 25*x/7)-pi(17, x)
    return Q(1, 1 << (9+n)) + Q(1, 1 << (9+n+m))


def match_lean(events, masses):
    """Compare literal lists only. The separate Lean run verifies the replay."""
    source = (Path(__file__).resolve().parents[3] / "lean" / "GrossCrossings"
              / "Directional" / "HeadMass.lean").read_text(encoding="utf-8")

    def literal(name):
        body = source.split("def " + name + " :", 1)[1].split(":=", 1)[1].split("\n\n", 1)[0]
        return json.loads(body.replace("units", json.dumps(UNITS))
                          .replace("⟨", "[").replace("⟩", "]")
                          .replace("(", "[").replace(")", "]"))

    check(literal("units") == list(UNITS), "Lean units")
    recovered = [(Q(n, d), a, frozenset(signs), axis)
                 for n, d, tests in literal("batches")
                 for axis, signs, allowed in tests for a in allowed]
    early = [e for e in events if e[0] <= 20]
    check(len(recovered) == len(early) == len(set(early)) == 295 and
          set(recovered) == set(early), "Lean input events")
    expected = [(t, (t+1)/(6*t), m) for t, m in sorted(masses.items()) if t <= 20]
    check([(Q(a, b), Q(c, d)) for (a, b), (c, d) in literal("fractions")] ==
          [(s, m) for _, s, m in expected], "Lean fractions")


def verify():
    events = list(short_events()) + list(long_events(300))
    check_reduction(events)
    masses, remaining = disjoint(events)
    check(remaining == tail(Q(300), True) == Q(65537, 2**203), "residual")
    check(len(masses) == 221 and sum(t <= 20 for t in masses) == 39, len(masses))
    match_lean(events, masses)
    check(sum(m for t, m in masses.items() if t < 2) == Q(247, 256), "quarter")
    check(masses[20]+tail(20, True) == tail(20), "endpoint")
    # Compare all jumps in the overlap, including possible extra or missing ones.
    predicted = {Q(q)/c for q in PRIMES for r, c in
                 list(OUT.items()) + [(17, Q(25, 7))] if q % 24 == r}
    predicted = {t for t in predicted if 20 < t <= 300}
    check(predicted == {t for t in masses if t > 20}, "jump locations")
    for t in predicted:
        check(masses[t] == tail(t) - tail(t, True), "jump size", t)
    check(sum(m for t, m in masses.items() if t <= 20) + tail(Q(20), True) == 1,
          "join at 20")
    print("Checked the sign reduction, the cutoff at 20 and 182 further jumps.")
    print("221 atoms through x=300, residual 65537/2^203.")
    mean = sum(m*(t+1)/(6*t) for t, m in masses.items()) + remaining/6
    upper = mean + remaining/1800
    scale = 10**55
    check(int(mean*scale) == int(upper*scale), "ambiguous mean")
    print("Mean, first 55 decimal places (truncated): 0." + str(int(mean*scale)))
    return masses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", type=Path)
    parser.add_argument("--all", action="store_true", help="extend CSV from x=20 to x=300")
    args = parser.parse_args()
    masses = verify()
    if args.csv:
        with args.csv.open("w", encoding="ascii", newline="") as f:
            w = csv.writer(f, lineterminator="\n")
            w.writerow(("x", "slope", "mass"))
            for t, m in sorted(masses.items()):
                if args.all or t <= 20:
                    w.writerow((t, (t+1)/(6*t), m))


if __name__ == "__main__":
    main()
