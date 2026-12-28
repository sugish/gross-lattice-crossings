"""Finite checks of short-partners-v21.md, sections 2-3, with X = D*delta.

Use psi = 1_(1,2] + (1/2) 1_(2,3] for exact endpoint and circle tests.
This step test exercises the finite identities and inequalities. It does
not test rapid Fourier decay or prove the asymptotic constants in (3)-(5).
"""

from fractions import Fraction as Q
from math import gcd


def psi(x):
    return int(1 < x <= 2) + Q(2 < x <= 3, 2)


def check(D, X, seen):
    delta, integral = X / D, Q(3, 2)
    # Include the source itself and other noncoprime minors with positive mass.
    m = {E: 1 + (E*E + E + D) % 7 for E in range(3, D+16, 2)}
    B = max(abs(E-D) for E in m)
    grid = range(D)
    indices = range(1, max(m)+1)
    div = {E: [b for b in indices if E % b == 0] for E in indices}
    mu = {}
    for b in indices:
        mu[b] = 1 if b == 1 else -sum(mu[d] for d in div[b] if d < b)
    assert len(set(m.values())) > 1 and m[D] > 0

    # Direct calculation over n, including n = 0 and negative numerators.
    # Since 0 <= j/D < 1, only -3*delta <= n < E can contribute.
    N, M = [Q(0)] * D, Q(0)
    for E, weight in m.items():
        if gcd(E, D) != 1:
            # At j = 0, n = -1 these would contribute on some grids.
            if psi(1/delta):
                seen.add("equal excluded" if E == D else "nonunit E excluded")
            continue
        phi = sum(gcd(n, E) == 1 for n in range(E))
        assert sum(Q(mu[b], b) for b in div[E]) == Q(phi, E)
        M += delta * integral * weight * Q(phi, E)
        for j in grid:
            for n in range(-int(3*delta)-1, E+1):
                gap = E*j - D*n
                x = (Q(E*j, D) - n) / delta
                if x in (0, 1, 2, 3):
                    seen.add(("endpoint", int(x)))
                assert sum(mu[b] for b in div[E] if n % b == 0) == (gcd(n, E) == 1)
                if x > 1 and x <= 3 and gcd(n, E) == 1:
                    assert gap > 0
                    N[j] += weight * psi(x)
                    if n < 0:
                        seen.add("negative n")
                    if 0 < j < D and gcd(j, D) > 1:
                        seen.add("nonunit j")
                    if j == D-1:
                        seen.add("last j")

    # Build F_b independently, first via lattice points in the periodization
    # and then by inverting E modulo D for each positive gap divisible by b.
    F, C, V, A = {}, {}, {}, {}
    def mean_square(row):
        return sum(t*t for t in row) / D

    units = {u for u in grid if any(u*v % D == 1 for v in grid)}
    for b in indices:
        partners = [E for E in m if E % b == 0 and E % D in units]
        F[b] = [Q(0)] * D
        C[b] = delta * integral / b * sum(m[E] for E in partners)
        for E in partners:
            period = [sum(psi((Q(E//b*j, D)-k) / (delta/b))
                          for k in range(-int(3*delta/b)-1, E//b+1)) for j in grid]
            gaps = [Q(0)] * D
            inv = pow(E, -1, D)
            for t in range(1, int(3*X/b)+1):
                g = b*t
                j = g*inv % D
                n = (E*j-g) // D
                assert n % b == 0 and E*j - D*n == g > 0
                if g > X:
                    gaps[j] += 1 if g <= 2*X else Q(1, 2)
            assert period == gaps and sum(gaps) <= 3*X/b
            if b > X and any(gaps):
                seen.add("large b hit")
            if mu[b] == 0 and any(gaps):
                seen.add("zero Mobius hit")
            if b > 3*X:
                assert not any(gaps)
                seen.add("large b empty")
            for j in grid:
                F[b][j] += m[E]*gaps[j]
        V[b] = mean_square([v-C[b] for v in F[b]])
        A[b] = Q(1, b) + B/X
        # Explicit finite input for (4), checked on these examples only.
        assert V[b] <= 4*delta*A[b]*sum(m[E]**2 for E in m if E % b == 0)
    assert N == [sum(mu[b]*F[b][j] for b in indices) for j in grid]
    assert M == sum(mu[b]*C[b] for b in indices)

    tau = max(len(div[E]) for E in m)
    mass = sum(len(div[E])*m[E] for E in m)
    second = sum(len(div[E])*m[E]**2 for E in m)
    cuts = (1, Q(5, 2), X, 2*X, max(m))
    for P in cuts:
        small = [b for b in indices if b <= P]
        large = [b for b in indices if b > P]
        S = [sum(mu[b]*(F[b][j]-C[b]) for b in small) for j in grid]
        G = [sum((F[b][j] for b in large), Q(0)) for j in grid]
        circles = sum(C[b] for b in large)
        # (4) with weighted Cauchy, then (5) and the quadratic tail bound.
        cost = sum(A[b] for b in small)
        cs = cost*sum(mu[b]**2*V[b]/A[b] for b in small)
        assert mean_square(S) <= cs <= 4*delta*cost*second
        for j in grid:
            assert 0 <= G[j] <= tau*F[1][j]
            assert abs(N[j]-M-S[j]) <= G[j]+circles
        L1, L2sq = sum(G)/D, mean_square(G)
        assert L1 + circles <= (3+integral)*delta*mass/P
        assert max(0, L2sq-tau*C[1]*L1)**2 <= tau**2 * L2sq * V[1]
    return len(cuts)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable exact checks.")
    seen = set()
    cases = [(15, Q(6)), (21, Q(15, 2)), (25, Q(13)), (35, Q(23, 2))]
    checks = sum(check(D, X, seen) for D, X in cases)
    assert seen == {("endpoint", x) for x in range(4)} | {
        "equal excluded", "nonunit E excluded", "zero Mobius hit",
        "negative n", "nonunit j", "last j", "large b hit", "large b empty"}
    print(f"Mobius and period/gap identities OK on {len(cases)} full composite grids")
    print(f"(4), (5) and quadratic tail OK for {checks} cuts, with endpoint and b>X tests")
