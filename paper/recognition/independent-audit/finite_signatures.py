"""Enumerate primitive Gross shells and count the actual order elements by degree.

Input: Finite Selling forms (p and the six entries of the even matrix M).
Output: one prefix and the exact first minimum per distinguishable type.
Uses only integer arithmetic and the Python standard library.
"""

import csv
from itertools import groupby
from math import gcd, isqrt
from audit_paths import GENERATED


MATRIX_FIELDS = ("m11", "m22", "m33", "m12", "m13", "m23")


def ellipsoid(m, p, cap):
    """Visit one vector per sign, including zero, in adj(M)[v] <= cap.

    Write D=M11*M22-M12^2, k=det M. Project first to (x,y)
    and then to x by completion of squares. The loops use integer bounds
    at each projection, including when its endpoints are integral.
    """
    m11, m22, m33, m12, m13, m23 = m
    d = m11*m22 - m12*m12
    k = 2*p
    g13 = m12*m23 - m22*m13
    g23 = m12*m13 - m11*m23

    for x in range(isqrt(cap*m11//k) + 1):
        ry = isqrt(d*(cap*m11 - k*x*x)//k)
        y_center = m12*x
        y_min = -((ry - y_center)//m11)
        if x == 0:
            y_min = max(0, y_min)
        for y in range(y_min, (y_center + ry)//m11 + 1):
            binary = k*(m22*x*x - 2*m12*x*y + m11*y*y)
            rz = isqrt(d*cap - binary)
            z_center = -g13*x - g23*y
            z_min = -((rz - z_center)//d)
            if x == y == 0:
                z_min = max(0, z_min)
            for z in range(z_min, (z_center + rz)//d + 1):
                norm, rem = divmod(binary + (d*z - z_center)**2, d)
                assert rem == 0 and norm <= cap
                yield x, y, z, norm


def count_shells(m, p):
    m11, m22, m33, m12, m13, m23 = m
    d = m11*m22 - m12*m12
    det = d*m33 + 2*m12*m13*m23 - m11*m23*m23 - m22*m13*m13
    assert (m11 | m22 | m33) % 2 == 0
    assert m11 > 0 and d > 0 and det == 2*p
    cutoff = (4*p + 4)//15
    last_degree = (cutoff + 3)//4
    degrees = [0]*(last_degree + 1)
    minimum = None
    primitive = []

    for x, y, z, norm in ellipsoid(m, p, 4*last_degree):
        sign_count = 2 if norm else 1
        if norm:
            minimum = norm if minimum is None else min(minimum, norm)
            if norm <= cutoff and gcd(x, y, z) == 1:
                primitive.append(norm)

        # In an integral order basis (1,i,j,k), twice the scalar
        # coordinate plus this linear form is the trace. Changing any
        # trace representative by an even integer only shifts the scalar.
        # Count all scalar coordinates of each of the signed triples,
        # independently of which Gross norms were primitive.
        trace0 = m23*x + m13*y + m12*z
        assert (norm + trace0*trace0) % 4 == 0
        radius = isqrt(4*last_degree - norm)
        scalar_lo = -((radius + trace0)//2)
        scalar_hi = (radius - trace0)//2
        for scalar in range(scalar_lo, scalar_hi + 1):
            trace = 2*scalar + trace0
            degree = (norm + trace*trace)//4
            degrees[degree] += sign_count

    # A small characteristic can have its first vector above the cutoff.
    # The least diagonal of adj(M) is an attained (hence safe) upper bound.
    if minimum is None:
        bound = min(d, m22*m33-m23*m23, m11*m33-m13*m13)
        minimum = min(n for _, _, _, n in ellipsoid(m, p, bound) if n)
    assert degrees[0] == 1
    primitive.sort()
    assert len(set(primitive)) == len(primitive)
    return tuple(primitive), tuple(degrees[1:]), minimum


def main():
    count_types = count_forms = count_primes = 0
    with ((GENERATED / "finite_forms.csv").open(encoding="ascii", newline="") as fin,
          (GENERATED / "finite_signatures.csv").open("w", encoding="ascii", newline="") as fout):
        forms = csv.DictReader(fin)
        writer = csv.writer(fout)
        writer.writerow(("p", "type_id", "primitive_norms", "order_counts", "minimum", *MATRIX_FIELDS))
        previous = 0
        for p, group in groupby(forms, lambda row: int(row["p"])):
            assert p > previous, "Input must be sorted by characteristic"
            previous = p
            count_primes += 1
            profiles = {}
            for row in group:
                m = tuple(int(row[field]) for field in MATRIX_FIELDS)
                primitive, degrees, minimum = count_shells(m, p)
                count_forms += 1
                if primitive in profiles:
                    assert profiles[primitive][:2] == (degrees, minimum)
                else:
                    profiles[primitive] = (degrees, minimum, m)
            for number, primitive in enumerate(sorted(profiles), 1):
                degrees, minimum, witness = profiles[primitive]
                writer.writerow((p, number, " ".join(map(str, primitive)),
                                 " ".join(map(str, degrees)), minimum, *witness))
            count_types += len(profiles)
    print(f"{count_primes} primes, {count_forms} matrices, {count_types} distinct primitive profiles.")


if __name__ == "__main__":
    main()
