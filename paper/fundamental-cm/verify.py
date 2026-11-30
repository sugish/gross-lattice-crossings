"""Exact finite checks for the least fundamental CM discriminant.

Run with Python 3.9+ from a checkout of both paper directories:
    python -B paper/fundamental-cm/verify.py
Only the standard library and the accompanying recognition verifier are used.
"""

from fractions import Fraction
from itertools import product
from math import gcd, isqrt
from pathlib import Path
from runpy import run_path


def check(condition, description):
    if not condition:
        raise ArithmeticError(description)


def squarefree(n):
    return all(n % (i * i) for i in range(2, isqrt(n) + 1))


def fundamental(n):
    """Return whether -n is a negative fundamental discriminant, for n > 0."""
    if n % 4 == 3:
        return squarefree(n)
    return n % 4 == 0 and n // 4 % 4 in (1, 2) and squarefree(n // 4)


def reduced_blocks(d):
    """Primitive reduced unoriented blocks (a,w,b) of discriminant -d."""
    for a in range(1, isqrt(d // 3) + 1):
        # 0 <= 4ab - d = w^2 <= a^2 and a <= b.
        for b in range(max(a, (d + 4*a - 1) // (4*a)), (d + a*a) // (4*a) + 1):
            square = 4*a*b - d
            w = isqrt(square)
            if w*w == square and gcd(a, w, b) == 1:
                yield a, w, b


def prime_residues(d, block):
    """Admissible unit classes of p via det M = 2p for the marked block."""
    a, w, b = block
    classes = {(-a*u*u + w*u*v - b*v*v) % d for u, v in product(range(d), repeat=2)}
    return {r for r in classes if gcd(r, d) == 1}


def check_fixed_axes():
    expected = {
        12: [(1, 0, 3)],
        16: [(1, 0, 4)],
        27: [(1, 1, 7)],
        28: [(1, 0, 7)],
        32: [(1, 0, 8), (3, 2, 3)],
        36: [(1, 0, 9), (2, 2, 5)],
        44: [(1, 0, 11), (3, 2, 4)],
        48: [(1, 0, 12), (3, 0, 4)],
    }
    blocks = {
        d: list(reduced_blocks(d))
        for d in range(3, 49)
        if d % 4 in (0, 3) and not fundamental(d)
    }
    check(blocks == expected, ("finite block classification", blocks))
    leaders = [
        (Fraction(4*a, d), d, (a, w, b))
        for d, forms in blocks.items() for a, w, b in forms
        if 12*a >= d
    ]
    check(sorted(leaders) == [
        (Fraction(1, 3), 12, (1, 0, 3)),
        (Fraction(3, 8), 32, (3, 2, 3)),
    ], ("slopes at least 1/3", leaders))
    # At d >= 49 the reduction inequality 3a^2 <= d gives 4a/d < 1/3.
    check(prime_residues(32, (3, 2, 3)) == {5, 13, 21, 29}, "classes modulo 32")
    check(prime_residues(12, (1, 0, 3)) == {5, 11}, "classes modulo 12")
    print("Fixed axes: 12 blocks of 8 nonfundamental discriminants through 48.")
    print("Slope 3/8: p = 5,13,21,29 mod 32. Slope 1/3: p = 5,11 mod 12.")


def check_small_primes():
    recognition = run_path(str(Path(__file__).resolve().parents[1] / "recognition" / "verify.py"))
    examples = {59: 20, 97: 23, 293: 111, 389: 152, 509: 191}
    prime_count = 0
    type_count = 0
    for p in range(5, 512):
        if any(p % i == 0 for i in range(2, isqrt(p) + 1)):
            continue
        fundamental_mask = sum(1 << n for n in range(1, p+1) if fundamental(n))
        spectra = {
            recognition["shell_bits"](p, matrix, p) for matrix in recognition["even_matrices"](p)
        }
        check(len(spectra) == recognition["type_number"](p), ("type count", p))
        check(all(mask & fundamental_mask for mask in spectra), ("no fundamental norm through p", p))
        largest = max(recognition["first_bit"](mask & fundamental_mask) for mask in spectra)
        if p in examples:
            check(largest == examples[p], ("largest first fundamental norm", p, largest))
            print(f"p={p}: {len(spectra)} types, largest first fundamental norm {largest}.")
        prime_count += 1
        type_count += len(spectra)
    check((prime_count, type_count) == (95, 1323), ("small census totals", prime_count, type_count))
    print(f"Census: {prime_count} primes from 5 through 509, {type_count} types.")


if __name__ == "__main__":
    check_fixed_axes()
    check_small_primes()
