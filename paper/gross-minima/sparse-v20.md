# Sparse pairs of different minors and the CRT obstruction

Use the notation of [the denominator reduction, §§4–6](diagonal-v20.md#4-an-exact-spacing-identity),
with $0<\beta=3\alpha<6/7$. Write
$$
 L=\min(Th,H^2)\asymp\min(R^{3-7\beta/2},R^{2-2\beta}).
$$
The two powers are positive. The estimates below concern the signed
sum $\mathcal C_I$ in (8) of that note, before the factor eight in (5).

## 1. A degree bound

Restrict (8) to a symmetric relation on distinct minors. Let $b_D$
be the number of allowed neighbours of $D$, and write $\mathcal C_I^*$
for the restricted sum. Then
$$
 \frac{|\mathcal C_I^*|}{(Th)^2}
 \lesssim \frac{\sum_D b_D m_D^2}{T^2h}
 \lesssim \frac{\max_D b_D}{L}.
 \tag{1}
$$
Indeed for a fixed frequency of $D$, each $D'$ can supply at most
one frequency within circular distance $1/(8N)$. Its entire grid has
spacing $1/D'$, and $N/D'\asymp H\to\infty$. Apply
$2|c_l c_{l'}|\le |c_l|^2+|c_{l'}|^2$ to the ordered pairs, then
use the per-minor energy bound (4) and $\sum_D m_D^2\lesssim T+H^4$.
The first bound in (1) also works when a few degrees are large.
The same proof permits any symmetric restriction directly on the
nearby labels, with maximum label degree in the last bound.

Two useful special cases are
$$
 \begin{array}{c|c}
 \text{restriction}& b_D\\ \hline
 0<|D-D'|\le X & O(X)\\
 \gcd(D,D')\ge G & \lesssim B/G .
 \end{array}
$$
For the second line, some divisor $g\mid D$ with $g\ge G$ must divide
the **nonzero** difference $D'-D=O(B)$. There are $O(B/g)$ choices
with no additive one, then $R^{o(1)}$ divisors to consider. Thus for
any sufficiently small fixed $\varepsilon>0$ the union of these
two ranges costs a power saving with
$$
 X=R^{-\varepsilon}L,\qquad
 G=R^\varepsilon B/L
 \asymp R^\varepsilon\max(R^{-1+5\beta/2},R^\beta).
$$
This removes those pairs in (9) as well, since $\sum_I N_I\ll P$.

## 2. The location condition

Put $q=-Q_C(v)/2$ and $q'=-Q_{C'}(v')/2$, integers by parity.
A common integer $n$ must be congruent to $q$ modulo $D$ and to $q'$
modulo $D'$. For $g=\gcd(D,D')$ the compatibility condition is
$g\mid q-q'$. Once this holds the Chinese remainder theorem gives one
residue modulo $M=DD'/g$. For distinct minors $g\ll B$, so
$$
 N/M\ll Rh^2=o(1)\qquad(\beta>1/2).
$$
Compatibility alone loses the position of that residue in the period.

For clarity, suppose $g=1$ and let $r$ be the common CRT residue.
For this calculation retain the full two frequency grids, subtracting
only their constant terms. Put $K=DD'/(8N)$ and
$$
 \mathcal F_K(x)=\sum_{|k|<K}(1-|k|/K)e(kx).
$$
For a fixed block pair its centred contribution to the left side of
(5), with the second factor conjugated, is exactly
$$
 \frac{8}{DD'}\sum_{v,v'} w(v)\overline{w(v')}
   \big[\mathcal F_K((n_0-r)/(DD'))-1\big],
 \tag{2}
$$
where $w$ is the prescribed parity weight times the smooth test.
Indeed $k=jD'-j'D$ parametrizes the residues modulo $DD'$ bijectively.
Use its least absolute representative. The phase in (5) including the
two coefficient phases is $e(k(n_0-r)/(DD'))$. A single zero frequency
paired with a nonzero one lies outside the support. Two zero frequencies
give the subtracted one. For the high-frequency sum (8), retain only
those nonzero $k$ whose two fractions have reduced denominators above
$Q$. Formula (2) describes the full centred grids, not a termwise
replacement for that restricted sum.

Even under uniform distribution of the CRT position,
$\int_0^1|\mathcal F_K(x)-1|\,dx\to2$. Indeed $\mathcal F_K$ is
nonnegative with integral one. For nonintegral $K>1$ it is a convex
combination of the adjacent integer Fejér kernels by interpolation in
$1/K$. It tends to zero off the integers, so the integral of
$\min(1,\mathcal F_K)$ tends to zero by dominated convergence.
Thus taking absolute values inside (2) cannot recover the main
coefficient even in the uniform model. A signed estimate for the
remaining close frequencies is still required.
