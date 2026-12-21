"""Independently check the compression from a spectrum CSV to LawRows.lean.

Run with Python 3.10+ and the standard library, for example:
    python -B -O check_law_rows.py local-levels.csv

The CSV supplies the short-axis scores. This check starts at those scores
and recomputes all compatible signs, unit classes and strict thresholds.
It does not verify how the scores themselves were obtained.
"""
import argparse
import csv
from fractions import Fraction
from math import gcd
from pathlib import Path
import re


UNITS = {a for a in range(24) if gcd(a, 24) == 1}
ROW = re.compile(r"⟨(\d+), (\d+), (\d+), \[([\d, ]*)\], \[([\d, ]*)\]⟩([,\]])")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_scores(path):
    scores = {}
    with path.open(encoding="utf-8-sig", newline="") as stream:
        for record in csv.DictReader(stream):
            d, r, m = (int(record[field]) for field in ("d", "r", "m"))
            key = d, r
            require(3 <= d < 300 and 0 < r < d and gcd(d, r) == 1, f"Invalid unit {key}")
            require(key not in scores, f"Duplicate unit {key}")
            s = Fraction(int(record["slope_num"]), int(record["slope_den"]))
            require(m >= 0 and s == Fraction(4*m, d), f"Inconsistent score at {key}")
            scores[key] = s
    units = {(d, r) for d in range(3, 300) for r in range(1, d) if gcd(d, r) == 1}
    require(scores.keys() == units, f"Missing units, e.g. {sorted(units - scores.keys())[:3]}")
    return scores


def thresholds(scores):
    # Direct enumeration replaces factor extraction, Euler's criterion,
    # and the CRT compatibility test used to generate the Lean table.
    primes = [q for q in range(5, 300) if all(q % n for n in range(2, q))]
    squares = {q: {y*y % q for y in range(1, q)} for q in primes}
    factors = {d: [q for q in primes if d % q == 0] for d in range(3, 300)}
    levels = {}
    for (d, r), score in scores.items():
        pos = tuple(q for q in factors[d] if (-6*r) % q in squares[q])
        neg = tuple(q for q in factors[d] if q not in pos)
        classes = {(r + k*d) % 24 for k in range(24)} & UNITS
        # score > 1/6 + 1/(6x) for x > 0 iff x exceeds this threshold.
        level = 1 / (6*score - 1) if 6*score > 1 else None
        for a in classes:
            key = d, a, pos, neg
            if key in levels:
                require(levels[key] == level, f"Ambiguous threshold at {key}")
            levels[key] = level
    expected = len(UNITS) * sum(2**len(qs) for qs in factors.values())
    require(len(levels) == expected, "Some combinations of signs and units are missing")
    return levels


def signs(s):
    return tuple(map(int, s.split(", "))) if s else ()


def read_table(path):
    # Fail on a change to the generated row syntax, including its dispatch map.
    lines = iter(line.strip() for line in path.read_text(encoding="utf-8").splitlines()
                 if line.strip())
    header = next((line for line in lines if line.startswith("def rows")), None)
    result = {}
    seen = set()
    while header != "def rows : ℕ → List Row":
        block = re.fullmatch(r"def rows(\d+) : List Row := \[", header or "")
        require(block, f"Expected a row block, found {header!r}")
        a = int(block[1])
        require(a in UNITS and a not in seen, f"Unexpected or duplicate block {a}")
        seen.add(a)
        for line in lines:
            row = ROW.fullmatch(line)
            require(row, f"Unrecognized table entry {line!r}")
            key = int(row[1]), a, signs(row[4]), signs(row[5])
            require(key not in result, f"Duplicate table key {key}")
            n, k = int(row[2]), int(row[3])
            require(n > 0 and k > 0, f"Invalid threshold at {key}")
            result[key] = Fraction(n, k)
            if row[6] == "]":
                break
        else:
            raise ValueError(f"Unterminated row block {a}")
        header = next(lines, None)
    require(seen == UNITS, "Missing row block")
    expected = [f"| {a} => rows{a}" for a in sorted(UNITS)]
    expected += ["| _ => []", "end LowerLaw.Table"]
    require(list(lines) == expected, "Unexpected residue-class dispatch")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("levels", type=Path, help="CSV from check_spectrum.py --csv")
    args = parser.parse_args()
    scores = read_scores(args.levels)
    levels = thresholds(scores)
    expected = {key: value for key, value in levels.items() if value is not None}
    actual = read_table(Path(__file__).with_name("LawRows.lean"))
    for key in sorted(expected.keys() | actual.keys()):
        if actual.get(key) != expected.get(key):
            raise ValueError(f"{key}: expected {expected.get(key)}, got {actual.get(key)}")
    print(f"{len(scores)} unit rows, {len(levels)} sign patterns, "
          f"{len(actual)} positive thresholds. All agree with LawRows.lean.")


if __name__ == "__main__":
    main()
