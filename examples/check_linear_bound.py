"""Exact arithmetic audit for Lemma 5.1 and Theorem 5.3 (Python 3.9+).

The geometric inputs are covol(L)=2p, separation at least 1 in
sqrt(p)L*, off-line length at least d^(1/4)/sqrt(2), and d^3 <= 8p^2.
The theorem also uses the 6p initial discrepancy and Lemma 5.2.
The shell count uses disjoint balls, and each unit-radius sinc factor
is bounded by 1/(2*pi*|z|) in the scaled dual coordinates. The
elementary bounds 3 < pi < 4 suffice. The checks below concern the
constants and uniform implications for all p,d under these inputs.
"""

from fractions import Fraction
from math import isqrt


INITIAL_CUTOFF = 6
PLATEAU_SQUARED = 7
CUTOFF = 1369


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def kernel_constants():
    dimension = 3
    factors = 16
    # Radii in units of sqrt(p). The two line-annihilating radii are <= 1/2.
    radii_sum = factors + 2 * Fraction(1, 2)
    plateau_upper = Fraction(8, 3)
    check(PLATEAU_SQUARED < plateau_upper**2, "plateau radius")
    ball_radius = plateau_upper + radii_sum
    support_radius = plateau_upper + 2 * radii_sum
    check(support_radius**2 < CUTOFF, "support strictly inside the cutoff")
    # (34 + sqrt(7))^2 = 1163 + 68*sqrt(7).
    check(68**2 * PLATEAU_SQUARED < (1343 - 1163)**2, "squared support radius below 1343p")
    check(ball_radius < 20, "radius before convolution")

    # 4*pi*R^3/(3*2p) < (8/3)*20^3*sqrt(p), including the covolume.
    volume_upper = Fraction(4 * 4, 3 * 2) * 20**3
    check(volume_upper < 22000, "volume divided by covolume")

    # On t <= |z| < 2t, t >= b >= 1, the whole outer ball contains
    # at most (1+4t)^3 <= (5t)^3 points. Take t=2^j*b and sum in j.
    decay = factors - dimension
    check(decay > 0, "absolute summability")
    shell_series = Fraction(5**dimension, 1) / (1 - Fraction(1, 2**decay))
    check(shell_series < 126, "dyadic tail constant")
    # b^(-decay) <= sqrt(2)^decay * d^(-decay/4). Certify the
    # manuscript's outward integer bound for sqrt(2)^decay by squaring.
    root_factor_upper = 128
    check(2**decay < root_factor_upper**2, "translation from b to d")
    tail_upper = 126 * root_factor_upper
    # 2*pi > 6. Use the manuscript's rounded-up constants independently.
    error = Fraction(22000 * tail_upper, 6**factors)
    tolerance = Fraction(1, 1000)
    check(error < tolerance, "one-lattice Fourier error")
    d_exponent = -Fraction(decay, 4)
    check(d_exponent == -Fraction(13, 4), "power of the squared minimum")
    # Integrate 16*t^(-17) N(t) with N(t) <= (1+2t)^3 <= 27 t^3 for t >= b >= 1.
    integral_tail = Fraction(3**dimension * factors, decay)
    integral_error = Fraction(22000 * root_factor_upper, 6**factors) * integral_tail
    check(integral_error < Fraction(1, 25000), "independent integrated counting bound")
    print(f"Support radius < {support_radius} sqrt(p), so squared radius < {CUTOFF}p.")
    print(f"Dyadic shell sum coefficient = {shell_series}; rounded upper bound 126.")
    print(f"One-lattice error coefficient < {error} < 1/1000.")
    print(f"Integral check: squared support radius < 1343p; error coefficient < {integral_error} < 1/25000.")
    return tolerance, d_exponent


def theorem_cases(tolerance, d_exponent):
    p_split = 100
    root = isqrt(p_split)
    check(root**2 == p_split, "small-prime endpoint must be an exact square")
    # Both positive integral minima are >= 1. This uses the full p <= 100 range.
    small_prime_bound = 2 * tolerance * root
    check(small_prime_bound < 1, "small primes")
    # If both minima are >= p^(1/4), include equality at the boundary.
    small_d_cutoff = Fraction(1, 4)
    large_minimum_exponent = Fraction(1, 2) + small_d_cutoff * d_exponent
    check(large_minimum_exponent < 0 and 2 * tolerance < 1, "large minima")
    # Unequal minima in the remaining case: d_s*d_t < 2*p^(1/4+2/3).
    product_exponent = small_d_cutoff + Fraction(2, 3)
    check(product_exponent <= 1 and 2 < 4, "product below the 4p area bound")
    # The same upper minimum is <= 2*p for p >= 1, so both signs at
    # the two distinct minima lie in the supported search range.
    check(Fraction(2, 3) <= 1 and 2 <= CUTOFF, "unequal minima within the search cutoff")
    # For the amplification branch, these power tests at 100 imply
    # 28*p^(1/4) < p and p^(3/8) > 2, respectively, for every p > 100.
    check((4 * PLATEAU_SQUARED)**4 < p_split**3, "inner-product uniqueness through 7p")
    check(2**8 < p_split**3, "enough terms in the lifted progression")
    # Lifted squared norms satisfy n <= n0 + p.
    check(INITIAL_CUTOFF + 1 <= PLATEAU_SQUARED, "all gains on the unit plateau")
    # Ratio of the two-lattice error to (1/2)*sqrt(p/d).
    ratio_coefficient = 4 * tolerance
    ratio_exponent = d_exponent + Fraction(1, 2)
    check(ratio_exponent <= 0 and ratio_coefficient < 1, "equal small minima")
    print(f"For p <= 100, the two-lattice error is < {small_prime_bound}.")
    print(f"When both minima are >= p^(1/4), the exponent of p is {large_minimum_exponent}.")
    print(f"For unequal minima with d_s < p^(1/4), d_s*d_t < 2*p^({product_exponent}) < 4p.")
    print(f"For equal small minima, error/gain < {ratio_coefficient}*d^({ratio_exponent}).")


if __name__ == "__main__":
    theorem_cases(*kernel_constants())
