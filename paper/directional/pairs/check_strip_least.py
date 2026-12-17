"""Exhaustive check of the least-prime-factor identity on composite n.

Run python -B -O check_strip_least.py. All threshold tests use integer powers.
"""

LIMIT = 200_000

# Composite count, integral n^theta, nonzero S summands with equal least
# primes, and counts in T according to the number of distinct prime factors.
EXPECTED = {
    (47, 125): (182015, 0, 19639, (16, 186, 364)),
    (2, 5): (182015, 10, 19919, (16, 296, 1026)),
}


def factor_tables(limit):
    least = [0] * (limit + 1)
    least[1] = limit + 1  # Infinity in comparisons with P^-(1).
    largest = [0] * (limit + 1)
    mu = [0] * (limit + 1)
    mu[1] = 1
    distinct = [0] * (limit + 1)
    total = [0] * (limit + 1)
    for n in range(2, limit + 1):
        if least[n] == 0:
            for m in range(n, limit + 1, n):
                if least[m] == 0:
                    least[m] = n
                largest[m] = n
        p = least[n]
        q = n // p
        total[n] = total[q] + 1
        distinct[n] = distinct[q] + int(q % p != 0)
        if q % p:
            mu[n] = -mu[q]
    return least, largest, mu, distinct, total


def cutoffs(a, b):
    """Return floors and equality flags for n^(a/b) by a monotone scan."""
    floor = [0] * (LIMIT + 1)
    exact = bytearray(LIMIT + 1)
    k, lower, upper = 1, 1, 2**b
    for n in range(1, LIMIT + 1):
        value = n**a
        while upper <= value:
            k += 1
            lower, upper = upper, (k + 1)**b
        floor[n] = k
        exact[n] = lower == value
    return floor, exact


def check(a, b, tables):
    least, largest, mu, distinct, total = tables
    low, exact = cutoffs(a, b)
    high, _ = cutoffs(b - a, b)
    small, _ = cutoffs(b - 2*a, b)

    # H(n) directly from its defining divisor sum.
    h = [0] * (LIMIT + 1)
    for d in range(1, low[LIMIT] + 1):
        for n in range(d, LIMIT + 1, d):
            if d <= low[n]:
                h[n] += mu[d]

    # Compute S(n) and the excluded upper tail from the ordered products
    # u*v, counting a tied least prime exactly once for each such product.
    signed = [0] * (LIMIT + 1)
    tail = [0] * (LIMIT + 1)
    ties = 0
    for u in range(2, LIMIT + 1):
        if not mu[u]:
            continue
        p = least[u]
        d = u // p
        for v in range(1, LIMIT // u + 1):
            n = u * v
            if total[n] == 1 or p > least[v] or not d <= low[n] < u:
                continue
            if u <= high[n]:
                signed[n] += mu[u]
                ties += int(p == least[v])
            else:
                tail[n] += mu[u]

    count = on_cut = 0
    triple = [0, 0, 0]
    for n in range(2, LIMIT + 1):
        if total[n] == 1:
            continue
        count += 1
        on_cut += exact[n]
        # T requires strict inequalities n^nu < p_i < n^theta.
        in_t = (total[n] == 3 and least[n] > small[n]
                and largest[n] <= low[n] - exact[n])
        expected_tail = distinct[n] - 1 if in_t else 0
        if in_t:
            triple[distinct[n] - 1] += 1
        if tail[n] != expected_tail or h[n] + signed[n] + tail[n] != 0:
            raise ArithmeticError(
                f"theta={a}/{b}, n={n}, H={h[n]}, S={signed[n]}, "
                f"tail={tail[n]}, expected tail={expected_tail}"
            )

    observed = count, on_cut, ties, tuple(triple)
    if observed != EXPECTED[a, b]:
        raise ArithmeticError(f"theta={a}/{b}, unexpected counts {observed}")
    print(f"theta={a}/{b}: composites={count}, integral cuts={on_cut}, "
          f"ties in S={ties}, T by omega={tuple(triple)}")


if __name__ == "__main__":
    tables = factor_tables(LIMIT)
    for a, b in EXPECTED:
        check(a, b, tables)
    print("H + S + 1_T (omega - 1) = 0 for every composite n <= 200000")
