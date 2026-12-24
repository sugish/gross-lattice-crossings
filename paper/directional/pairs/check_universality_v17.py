"""Integer checks for three-universality-v17.md, Python 3.9+.

Run: python -B -O paper/directional/pairs/check_universality_v17.py
The tests enumerate entire small Boolean cubes and small projective planes.
No asymptotic or arithmetic equidistribution statement is tested.
"""

from collections import defaultdict
from math import comb, factorial, prod


PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29)


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def check_pattern(qs, h, dimension, direction):
    """Count representatives directly in each residue vector space.

    Bit i is set for a point outside the chosen subtorus. All counts
    have the common denominator prod(q**3 - 1). Direct marginal sums
    are checked against products of counts on the observed coordinates.
    """
    m = len(qs)
    all_bits = (1 << m) - 1
    inside = tuple(q**dimension - 1 for q in qs)
    outside = tuple(q**3 - q**dimension for q in qs)
    totals = tuple(q**3 - 1 for q in qs)
    increment = direction * factorial(h) * prod(inside)
    weights = []
    for mask in range(1 << m):
        s = bin(mask).count("1")
        correction = (-1)**(s + h - 1) * comb(s - 1, h - 1) if s else 1
        delta = correction * increment
        original = prod(outside[i] if mask >> i & 1 else inside[i] for i in range(m))
        if s:
            require(abs(delta) * (1 << s) <= original, ("budget", m, h, mask))
        require(original + delta >= 0, ("negative atom", m, h, mask))
        weights.append(original + delta)
    require(weights[0] == prod(inside) * (1 + direction * factorial(h)), "target")
    require(sum(weights) == prod(totals), "normalization")

    cylinders = 0
    for hidden in range(1, 1 << m):
        if bin(hidden).count("1") < h:
            continue
        visible = all_bits ^ hidden
        marginals = defaultdict(int)
        for mask, mass in enumerate(weights):
            marginals[mask & visible] += mass
        for obs, actual in marginals.items():
            expected = prod(totals[i] if hidden >> i & 1 else
                            outside[i] if obs >> i & 1 else inside[i]
                            for i in range(m))
            require(actual == expected, ("marginal", m, h, hidden, obs))
            cylinders += 1
    return len(weights), cylinders


def projective_points(q):
    for y in range(q):
        for z in range(q):
            yield (1, y, z)
    for z in range(q):
        yield (0, 1, z)
    yield (0, 0, 1)


def check_conic(q):
    """For x^2+y^2+z^2, the plane normal has norm in the Gram
    determinant square class, by the cross product identity.
    """
    def dot(a, b):
        return sum(x*y for x, y in zip(a, b)) % q

    points = list(projective_points(q))
    conic = [a for a in points if dot(a, a) == 0]
    require(len(points) == q*q + q + 1 and len(conic) == q + 1, ("conic", q))
    squares = {x*x % q for x in range(1, q)}
    total = 0
    for line in points:
        n = sum(dot(line, point) == 0 for point in conic)
        d = -dot(line, line) % q
        expected = 1 if d == 0 else 2 if d in squares else 0
        require(n == expected, ("zero count", q, line))
        total += n
    require(total * (q**3 - 1) == len(points) * len(conic) * (q*q - 1),
            ("local mean", q))
    return len(points)


def main():
    count = atoms = cylinders = 0
    for m in range(2, len(PRIMES) + 1):
        for h in range(1, m):
            n, k = check_pattern(PRIMES[:m], h, 2, 1)
            count += 1
            atoms += n
            cylinders += k
    require((count, atoms, cylinders) == (36, 7172, 83644), "cube counts")
    print(f"plane boost: {count} laws, {atoms} patterns, {cylinders} cylinders")
    erased = 0
    for m in range(2, len(PRIMES) + 1):
        for dimension in (1, 2):
            check_pattern(PRIMES[:m], 1, dimension, -1)
            erased += 1
    print(f"line and plane extinction: {erased} laws")
    lines = sum(check_conic(q) for q in PRIMES)
    print(f"conic incidence: {len(PRIMES)} primes, {lines} lines")


if __name__ == "__main__":
    main()
