"""Exact finite checks of the strict dyadic truncation in frobenius-subcritical.md.

Run python -B -O paper/directional/pairs/check_frobenius_truncation.py.
Only the standard library and the adjacent check_frobenius_tail.py are used.
The constant below is measured on one finite grid. The bound for every q
and the common cutoff are proved in FrobeniusTruncated.upper and uniform_cutoff.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, prod

from check_frobenius_tail import check, jordan, last_missing


def verify(n, q):
    N = (n*q*q).bit_length()
    tail = [0]*(2*N+1)  # padded through the last shifted index
    rounded = Counter()
    gaps = {}
    ties = tests = 0
    for a in product(range(1, q+1), repeat=n):
        if gcd(q, *a) != 1:
            continue
        b = tuple(sorted(a))
        if b not in gaps:
            gaps[b] = last_missing(b, q)**n
        num, den = gaps[b], q*prod(a)  # Z^n = num/den
        check(den <= num < den*2**(n*N), "support", n, q, a)
        for j in range(N):
            tail[j] += num > den*2**(n*j)
        # Least e with Z <= 2^e. Subtract one before division to preserve ties.
        e = (((num-1)//den).bit_length()+n-1)//n
        rounded[e] += 1
        ties += num == den*2**(n*e)

    size = rounded.total()
    check(size == jordan(q, n), "sample", n, q)
    if n == q == 2:
        check(rounded == {1: 2, 2: 1} and tail[1] == 1, "ties at 2")
    K = max(Fraction(2**(n*j)*tail[j], size*(1+j)) for j in range(N+1))
    for s in range(n):
        L = [2**(s*j)*count for j, count in enumerate(tail)]
        for J in range(N+2):
            direct = sum(c*2**(s*e) for e, c in rounded.items() if e > J)
            shifted = L[J] + (2**s-1)*sum(L[J:J+N])
            short = L[J] + (2**s-1)*sum(L[J:N])
            check(direct == shifted == short, "strict layers", n, q, s, J)
            check(sum((1+j)*2**(J+N-j) for j in range(J, J+N))
                  == (2*J+4)*2**N - (2*(J+N)+4), "geometric", J, N)
            check(Fraction(direct, size) <= K*(1+J+(2**s-1)*(2*J+4))/2**J,
                  "grid bound", n, q, s, J)
            tests += 1
    return size, ties, tests


if __name__ == "__main__":
    rows = [verify(n, q) for n, end in [(2, 36), (3, 24), (4, 12)]
            for q in range(2, end+1)]
    totals = (len(rows), *map(sum, zip(*rows)))
    check(totals == (69, 154005, 204, 1993), "census", totals)
    print("Cases, samples, dyadic ties, truncation tests:", *totals)
