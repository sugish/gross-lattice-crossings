"""Search a bounded family of ternary Clifford orders for A true and B false.

Run with Python 3.9+ from the repository root:
    python examples/find_area_separation.py
The scan stops when both primitive counts and every left Gram determinant
have been checked for the first successful pair in this search order.
"""

from collections import Counter
from itertools import combinations, product
from math import isqrt

from crossings import CUTOFF, counts
from minimum_ties import inner, minimum_shells


def forms_at(p):
    """Generate a bounded sample of positive ternary inputs of discriminant p."""
    for a in range(1, 8):
        for b in range(a, 13):
            for w in range(a+1):
                minor = 4*a*b - w*w
                # The third basis vector has this norm. It gives a certified
                # upper bound for the minimum within the existing counter.
                if minor > CUTOFF:
                    continue
                for v in range(a+1):
                    for u in range(-b, b+1):
                        c, rem = divmod(p + a*u*u + b*v*v - u*v*w, minor)
                        if rem == 0 and c >= b:
                            yield (a, b, c, u, v, w)


def is_square(n):
    return n >= 0 and isqrt(n)**2 == n


def search():
    totals = dict.fromkeys(("primes", "forms", "signatures", "band",
                            "square_filter", "count_rejections"), 0)
    for p in range(103, 5001):
        if any(p % d == 0 for d in range(2, isqrt(p)+1)):
            continue
        totals["primes"] += 1
        # Distinct primitive-count signatures certify distinct types. Keep
        # one representative for each observed signature through CUTOFF.
        representatives = {}
        for form in forms_at(p):
            record = counts(p, form)
            totals["forms"] += 1
            representatives.setdefault(tuple(record.primitive), (form, record))
        totals["signatures"] += len(representatives)
        ordered = sorted(representatives.values(), key=lambda entry: (entry[1].minimum, entry[0]))
        for (left, left_counts), (right, right_counts) in combinations(ordered, 2):
            s, t = left_counts.minimum, right_counts.minimum
            if not (s < t <= p and 8*p <= s*t < 12*p):
                continue
            totals["band"] += 1
            if not is_square(s*t-8*p) or is_square(s*t-4*p):
                continue
            totals["square_filter"] += 1
            if left_counts.primitive[t] != right_counts.primitive[t]:
                totals["count_rejections"] += 1
                continue
            gram, shells = minimum_shells(p, left, left_counts, {s, t})
            right_gram, right_shells = minimum_shells(p, right, right_counts, {t})
            determinants = Counter(s*t - inner(gram, x, y)**2
                                   for x, y in product(shells[s], shells[t]))
            pair_count = len(shells[s]) * len(shells[t])
            if (not pair_count or len(shells[t]) != len(right_shells[t])
                    or determinants != {8*p: pair_count}):
                raise ArithmeticError("unexpected shell or determinant census")
            print(f"p={p}, s={s}, t={t}, st={s*t}, 8p={8*p}, 12p={12*p}")
            print(f"left={left}, right={right}")
            print(f"Gram left={gram}, right={right_gram}")
            print(f"left shells={shells}, right shell={right_shells[t]}")
            print(f"Gram determinants (value: signed pairs) = {dict(determinants)}")
            print(totals)
            return
    print("Partial family exhausted through 5000.")
    print(totals)


if __name__ == "__main__":
    search()
