# The finite energy argument at the critical width

This note pinpoints the Lean statements behind
[the full-denominator estimate, equations (2)–(5)](critical-width-v21.md#1-full-denominator-energy-on-arbitrary-sets-of-source-minors).
The hypotheses on the two geometric estimates are explicit below.
All theorem names are in `GrossCrossings.Directional.CriticalEnergy`.

## From the unit frequencies to ordered pairs

Fix any positive odd $D$. In the application, $S_D$ is the finite set
of labels $i=(a,b,u,x,y)$ in the chosen support with $ab-u^2=D$,
$Q_i=bx^2-2uxy+ay^2$, and $w_i$ includes the prescribed parity.
Distinct labels with equal $Q_i$ remain distinct in both sums. Put
$$
 A_D(j/D)=\frac1D\sum_{i\in S_D}w_i e_D(\overline 2 Q_i j),
 \qquad
 W_D=\sum_{j\in(\mathbb Z/D)^\times}D|A_D(j/D)|^2 .
$$
[CriticalEnergy.lean](../../lean/GrossCrossings/Directional/CriticalEnergy.lean)
proves equation (4) as `energy_eq` for arbitrary real weights, including
signed weights, and arbitrary integer values $Q_i$.
$$
 W_D=\sum_{k\mid D}\frac{\mu(k)}k Z_D(k),
 \qquad
 Z_D(k)=\sum_{\substack{i,t\in S_D\\Q_i\equiv Q_t\bmod D/k}}w_iw_t.
$$

Indeed, expand the square over ordered pairs. The existing
[unit character sum](../../lean/GrossCrossings/Directional/GapUnits.lean)
expands the coprimality indicator by Möbius inversion. For each $k\mid D$,
orthogonality on the multiples of $k$ gives $D/k$ if the phase difference
vanishes modulo $D/k$ and zero otherwise. By `phase_dvd_iff`, multiplication
by $\overline 2$ can be cancelled after reduction, since $2\overline2=1$
already holds modulo $D$. This works also when $k$ and $D/k$ share
prime factors. The outer factor $D$ and the two normalizations $1/D$
turn $D/k$ into $1/k$.

## Signed permutation graphs and the error bound

For nonnegative weights, let $G_D$ count the ordered pairs in the
union of the eight signed permutation graphs with weight $w_iw_t$.
[CriticalEnergyTransfer.lean](../../lean/GrossCrossings/Directional/CriticalEnergyTransfer.lean)
proves that the graphs preserve $Q$ and hence $0\le G_D\le Z_D(k)$.
[CriticalEnergyGraph.lean](../../lean/GrossCrossings/Directional/CriticalEnergyGraph.lean)
proves the finite part of (2) as `signed_graph_mass`.
$$
 \sum_{i\in S_D}w_i^2\le G_D\le8\sum_{i\in S_D}w_i^2.
$$
The identity graph gives the lower bound. The graph relation is
symmetric and has at most eight neighbors per label. Summing
$2w_iw_t\le w_i^2+w_t^2$ gives the upper bound, even when the support
is not invariant or some labels have nontrivial stabilizers.

By the [totient identity](../../lean/GrossCrossings/Directional/BlockUnitMobius.lean),
the constant comparison term is $\rho_D G_D$ with $\rho_D=\varphi(D)/D$.
The theorem `energy_error` bounds the absolute error by
$\sum_{k\mid D}(Z_D(k)-G_D)/k$.

More precisely, `full_transfer` applies to any finite set $\mathcal A$ of
positive odd moduli, any integer $K\ge1$ and any relation preserving $Q$.
For the signed graphs, the preservation hypothesis follows from
`form_eq_of_signedGraph`. Suppose that $M_D,\tau\ge0$ and
$$
 \sum_{\substack{D\in\mathcal A\\k\mid D}}(Z_D(k)-G_D)\le B
 \quad(1\le k\le K),\qquad
 \frac{Z_D(k)}k\le M_D(1/k+\tau)
 \quad(D\in\mathcal A,\ k\mid D,\ k>K).
$$
Then, writing $d(D)$ for the number of positive divisors,
$$
 \sum_{D\in\mathcal A}|W_D-\rho_D G_D|
 \le B\sum_{1\le k\le K}\frac1k+
       (1/K+\tau)\sum_{D\in\mathcal A}d(D)M_D.
$$
The same right side controls the absolute error on any subset of
$\mathcal A$ by nonnegativity of the summands.

For (3), take $K=\lfloor R^{1/16}\rfloor$ and $\tau=U/R$. The geometric
inputs in the critical-width note are $B\lesssim TU^2R^{-1/8}$ from (5)
and $M_D\lesssim m_D^2U^2$ from the individual collision bound.
Using $\sum_Dm_D^2\lesssim T$ and $d(D)=R^{o(1)}$ gives
$\sum_D|W_D-\rho_DG_D|\lesssim TU^2R^{-1/16}$ up to subpowers.

For the large divisors the [kernel estimate](../../lean/GrossCrossings/Directional/CriticalEnergyTailKernel.lean)
and the [two-block bound](../../lean/GrossCrossings/Directional/CriticalEnergyTailBlock.lean)
now give [concrete_transfer](../../lean/GrossCrossings/Directional/CriticalEnergyTail.lean).
For primitive blocks of the same odd determinant $D$, coefficients
bounded by $M$, sums and differences of half-width $U$, weights at
most $A$ and $2MU<D$, this uses
$$
 Z_D(k)/k\le1600\,d(D)\,m_D^2 U^2 A^2(1/k+UM/D).
$$
Here $U$ may be increased by a fixed box constant. The small-divisor
estimate (5), the asymptotic summation and the Riemann sum for
$\sum_iw_i^2$ remain paper inputs.
