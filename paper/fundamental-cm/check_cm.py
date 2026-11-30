# /// script
# requires-python = ">=3.10"
# dependencies = ["python-flint==0.9.0"]
# ///
"""Compare first fundamental discriminants from CM curves and Gross lattices.

Run from the repository root with: uv run paper/fundamental-cm/check_cm.py
The CM calculation uses the Hilbert class polynomial and Hasse-invariant
procedures from the companion recognition paper.
"""
from collections import Counter
from pathlib import Path
from runpy import run_path


def first_norms(masks, fundamental_mask):
    histogram = Counter()
    for mask in masks:
        hits = mask & fundamental_mask
        if not hits:
            raise ArithmeticError("A type has no fundamental witness below p")
        first = (hits & -hits).bit_length() - 1
        histogram[first] += 1
    return histogram


def main():
    here = Path(__file__).resolve().parent
    companion = here.parent / "recognition"
    is_fundamental = run_path(str(here / "verify.py"))["fundamental"]
    cm = run_path(str(companion / "cm_crosscheck.py"))
    gross = run_path(str(companion / "verify.py"))
    prime_count = type_count = 0
    for p in cm["primes_through"](509):
        if p < 5:
            continue
        # Below p, a fundamental witness on a supersingular curve is inert:
        # p cannot ramify in a discriminant of smaller absolute value.
        fundamental_mask = sum(1 << n for n in range(3, p) if is_fundamental(n))
        orbit_masks = cm["primitive_masks"](p, p - 1)
        cm["verify_hasse"](p, orbit_masks)
        curve_counts = first_norms(orbit_masks.values(), fundamental_mask)

        spectra = {
            gross["shell_bits"](p, matrix, p - 1)
            for matrix in gross["even_matrices"](p)
        }
        lattice_counts = first_norms(spectra, fundamental_mask)
        if len(spectra) != gross["type_number"](p) or lattice_counts != curve_counts:
            raise ArithmeticError((p, lattice_counts, curve_counts))
        prime_count += 1
        type_count += len(spectra)
    if (prime_count, type_count) != (95, 1323):
        raise ArithmeticError(("unexpected coverage", prime_count, type_count))
    print(f"First fundamental norm multisets agree at {prime_count} primes, {type_count} types.")


if __name__ == "__main__":
    main()
