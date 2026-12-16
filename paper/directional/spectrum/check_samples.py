"""Verify 953 <= p < 4096 and rebuild all types at eleven larger sample primes.

Run python -B -O check_samples.py with Python 3.9 or newer. Only the
standard library, sibling verification programs and the stored recognition
certificate are needed. Use --by-prime for CSV on stdout. The first test
completes the proof below 4096. The larger samples are cross-checks of
the argument using check_correction.py.
"""

import argparse
import csv
import gzip
import hashlib
import importlib.util
import sys
from collections import Counter
from itertools import groupby
from math import comb, isqrt
from pathlib import Path


# The first prime >= 2^16 for each E = -1,...,9. The starting point
# keeps these examples separate from the small-prime certificate.
SAMPLES = (65551, 65543, 65557, 65579, 65629, 65563,
           65537, 65539, 65609, 67411, 65657)


def load_program(path):
    spec = importlib.util.spec_from_file_location(path.stem, path)
    program = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(program)
    return program


def predicted(correction, p):
    return sum(correction.proposed(d, p) for d in range(1, 169))


def small_primes(counting, correction, report):
    """Check the entire interval needed below the geometric threshold."""
    if hashlib.sha256(counting.DATA.read_bytes()).hexdigest() != counting.SHA256:
        raise ArithmeticError("unexpected type certificate")
    rows = {}
    with gzip.open(counting.DATA, "rt", encoding="ascii", newline="") as f:
        for p, group in groupby(csv.DictReader(f), key=lambda row: int(row["p"])):
            if p < 953:
                continue
            _, N = counting.pair_count(p, group)
            h = counting.class_number(p)
            E = predicted(correction, p)
            if p in rows or (p > 953 and 16*N != h+8*E):
                raise ArithmeticError(("small-prime check", p, N, h, E))
            rows[p] = N, h, E
    primes = [p for p in range(953, 4096) if all(p % j for j in range(2, isqrt(p)+1))]
    if list(rows) != primes or len(rows) != 403 or rows[953] != (9, 88, 5):
        raise ArithmeticError("small-prime coverage or last exception")
    print("PASS: 402 primes in (953,4096). At 953, 2N-h/8 is 7, formula gives 5.",
          file=report)


def first_primes(correction):
    first = {}
    for p in range(65537, max(SAMPLES)+1, 2):
        if all(p % j for j in range(3, isqrt(p)+1, 2)):
            first.setdefault(predicted(correction, p), p)
    if first != dict(enumerate(SAMPLES, -1)):
        raise ArithmeticError(("sample selection", first))
    return first


def direct_counts(p, recognition):
    """Separate the types on a longer prefix, then group on the short one.

    A spectrum records the nonempty primitive shells. The verification
    program fails upon a repeated sign pair in a shell. Distinct long
    spectra give distinct types. Reaching the type number certifies
    coverage independently of the correction formula.
    """
    total = recognition.type_number(p)
    cap = (4*p + 4)//15
    spectra = {recognition.shell_bits(p, M, cap) for M in recognition.even_matrices(p)}
    if len(spectra) != total:
        raise ArithmeticError((p, "type coverage", len(spectra), total))
    mask = (1 << (p//6 + 1)) - 1  # 6 does not divide p
    groups = Counter(profile & mask for profile in spectra)
    return total, sum(comb(size, 2) for size in groups.values())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--by-prime", action="store_true", help="print CSV rows")
    parser.add_argument("--paper", type=Path, default=Path(__file__).resolve().parents[2],
                        help="path to the repository's paper directory")
    args = parser.parse_args()
    correction = load_program(Path(__file__).with_name("check_correction.py"))
    recognition = load_program(args.paper / "recognition" / "verify.py")
    counting = load_program(args.paper / "directional" / "limits" / "check_counts.py")
    small_primes(counting, correction, sys.stderr if args.by_prime else sys.stdout)
    samples = first_primes(correction)
    rows = []
    for E, p in sorted(samples.items()):
        types, N = direct_counts(p, recognition)
        h = counting.class_number(p)
        if 16*N != h + 8*E:
            raise ArithmeticError((p, "correction mismatch", N, h, E))
        rows.append((E, p, types, comb(types, 2), h, N))
    if args.by_prime:
        writer = csv.writer(sys.stdout, lineterminator="\n")
        writer.writerow(("E", "p", "types", "unordered_pairs", "h_minus_96p", "N"))
        writer.writerows(rows)
    report = sys.stderr if args.by_prime else sys.stdout
    print(f"PASS: all {len(rows)} corrections from -1 through 9, "
          f"{sum(row[2] for row in rows):,} types and "
          f"{sum(row[3] for row in rows):,} unordered pairs.", file=report)


if __name__ == "__main__":
    main()
