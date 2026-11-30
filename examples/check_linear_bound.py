"""Exact arithmetic audit for Lemma 5.1 and Theorem 5.3 (Python 3.9+).

The geometric inputs are covol(L)=2p, separation at least 1 in
sqrt(p)L*, off-line length at least d^(1/4)/sqrt(2), and d^3 <= 8p^2.
The theorem also uses the 6p initial discrepancy and Lemma 5.2.
The counting input is N(t) <= (1+2t)^3 by disjoint balls. For the
eleven radii (2/3)*sqrt(p) we use the elementary bounds 3 < pi < 22/7.
All comparisons below are rational, including those for powers of d.
"""

from fractions import Fraction
from math import isqrt


INITIAL_CUTOFF = 6
PLATEAU_SQUARED = 7
CUTOFF = 400


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def kernel_constants():
    dimension = 3
    factors = 11
    radius = Fraction(2, 3)
    # The two shortest-line radii are each at most 1/2 in units of sqrt(p).
    radii_sum = factors * radius + 2 * Fraction(1, 2)
    plateau_upper = Fraction(8, 3)
    check(PLATEAU_SQUARED < plateau_upper**2, "plateau radius")
    # The strict bound on the plateau radius makes each of these strict too.
    ball_radius = plateau_upper + radii_sum
    support_radius = plateau_upper + 2 * radii_sum
    check(support_radius**2 < CUTOFF, "support strictly inside the cutoff")
    check(ball_radius == 11, "upper bound on radius before convolution")
    # Volume of the ball divided by covol(L) = 2p, in units of sqrt(p).
    volume_upper = Fraction(4, 3 * 2) * Fraction(22, 7) * ball_radius**3
    check(volume_upper < 2800, "volume divided by covolume")

    # For t >= b >= 1 the packing bound is at most 27*t^3. Integrate
    # 11*t^(-12)*N(t) from b to infinity to bound the sum of |z|^(-11).
    decay = factors - dimension
    check(decay > 0, "absolute summability")
    counting_constant = Fraction(factors * 3**dimension, decay)
    check(counting_constant == Fraction(297, 8), "integrated counting bound")
    # Independently integrate the four terms of (1+2t)^3. Each power
    # b^(k-11) is at most b^(-8) for 0 <= k <= 3 and b >= 1.
    expanded_constant = sum(Fraction(factors * coeff, factors - k)
                            for k, coeff in enumerate((1, 6, 12, 8)))
    check(expanded_constant < counting_constant, "expanded packing integral")
    # b >= d^(1/4)/sqrt(2) gives b^(-8) <= 2^4 * d^(-2).
    check(decay == 8, "power in the integral tail")
    tail_upper = counting_constant * 2**(decay // 2)
    check(tail_upper == 594, "translation from b to d")
    # Each sinc factor is at most 1/(2*pi*radius*|z|), and pi > 3.
    sinc_denominator = 2 * 3 * radius
    check(sinc_denominator == 4, "scaled sinc denominator")
    error = 2800 * tail_upper / sinc_denominator**factors
    tolerance = Fraction(2, 5)
    check(error < tolerance, "one-lattice Fourier error")
    d_exponent = -Fraction(decay, 4)
    check(d_exponent == -2, "power of the squared minimum")
    print(f"Support radius < {support_radius} sqrt(p), so squared radius < {CUTOFF}p.")
    print(f"Integrated packing coefficients: {expanded_constant} <= {counting_constant}.")
    print(f"One-lattice error < {error} sqrt(p)/d^2 < {tolerance} sqrt(p)/d^2.")
    return tolerance, d_exponent


def theorem_cases(tolerance, d_exponent):
    p_split = 100
    root = isqrt(p_split)
    check(root**2 == p_split, "small-prime endpoint must be an exact square")
    # Norm(2a-tr(a)) = 4*Norm(a)-tr(a)^2. Trace and norm are integers.
    residues = {(-trace**2) % 4 for trace in range(4)}
    min_norm = min(n for n in range(1, 5) if n % 4 in residues)
    check(min_norm == 3, "smallest possible positive Gross norm")
    small_prime_bound = 2 * tolerance * root / min_norm**2
    check(small_prime_bound < 1, "small primes")
    # If both minima are >= p^(1/4), include equality at the boundary.
    small_d_cutoff = Fraction(1, 4)
    large_minimum_exponent = Fraction(1, 2) + small_d_cutoff * d_exponent
    check(large_minimum_exponent == 0 and 2 * tolerance < 1, "large minima")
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
    check(ratio_exponent == Fraction(-3, 2), "equal-minimum exponent")
    check(ratio_coefficient**2 < min_norm**3, "equal small minima")
    print(f"For p <= 100, the two-lattice error is < {small_prime_bound}.")
    print(f"When both minima are >= p^(1/4), the two-lattice error is < {2 * tolerance}.")
    print(f"For unequal minima with d_s < p^(1/4), d_s*d_t < 2*p^({product_exponent}) < 4p.")
    print(f"For equal small minima, error/gain < {ratio_coefficient}*d^({ratio_exponent}).")


if __name__ == "__main__":
    theorem_cases(*kernel_constants())
