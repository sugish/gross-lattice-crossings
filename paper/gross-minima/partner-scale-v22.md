# The one-seventh threshold for sharp partner presence

This note records the Lean coverage of the
[sharp-window result](partner-threshold-v21.md). The limits below use
the analytic estimates as hypotheses. The finite counting statements,
the scale calculations and the passage to the probability limits have
proofs in Lean.

## Objects and scope

Fix $\beta=6/7$, $0<a<b$ and $0\le\eta\le6/7$. As $R\to\infty$ write
$$
h=R^{-6/7},\quad T=(Rh)^2R\sqrt h,\quad B=R^2h,\quad
X=R^{1+\eta},\quad \delta=X/R^2,\quad Q=X\delta T/B.
$$
Here $X$ is the nominal scale. The actual width parameter $x=x(R)$
in the gap test can be any positive function comparable with $X$.
Constants in the box and scale estimates may depend on the fixed data.
The finite set $S$ of denominators, block multiplicities $m_E\in\mathbb N$
and nonnegative weights $w_{D,j}$ may all vary with $R$. In the application
$w_{D,j}=D|A_D(j/D)|^2$ on units, with zero weight on nonunits. Put
$$
K_{D,j}=\sum_{\substack{E\in S\\(D,E)=1}}m_E
 \#\{n\in\mathbb Z:(n,E)=1,\ ax<Ej-Dn\le bx\},\qquad
P_R=\frac{\sum_{D\in S}\sum_{0\le j<D}w_{D,j}\mathbf1_{K_{D,j}>0}}
{\sum_{D\in S}\sum_{0\le j<D}w_{D,j}} .
$$
The two probability theorems give $P_R\to0$ for $\eta<1/7$ and
$P_R\to1$ for $\eta>1/7$. They apply to these source labels under the
inputs below. The analytic range comes from the application. Each Lean
implication only uses its stated side of $1/7$ and the supplied bounds.

## Scales and normalization

[PartnerScale](../../lean/GrossCrossings/Directional/PartnerScale.lean)
proves for every $R>0$
$$
 T=R^{6/7},\quad B=R^{8/7},\quad \delta T=R^{\eta-1/7},
 \quad Q=(\delta T)^2,\quad
 \mathcal E=(\delta T)^{-1/2}+Q^{-1/4}=2R^{-(\eta-1/7)/2}.
$$
Write $W_0=R^2hT$ and $V=XhT^2=(\delta T)W_0$. A subpower
factor $F$ means $F(R)/R^\epsilon\to0$ for every $\epsilon>0$.
Products of such factors and all fixed natural powers of $\log R$
are handled explicitly. Above the threshold $Q\to\infty$.
For the smooth absolute discrepancy $J$ and weighted smooth main term
$L$, [PartnerScaleLimit](../../lean/GrossCrossings/Directional/PartnerScaleLimit.lean)
proves `relative_zero` from the two inputs of
[the grid estimate (2)](short-partners-v21.md#1-statement)
$$
 0\le J\le FV\mathcal E,\qquad cV\le(\log R)^4L,\qquad c>0 .
$$
It suffices that the inequalities hold eventually when $Q\ge1$.
They imply eventual positivity of $L$ and $J/L\to0$.

## Below the threshold

[PartnerIncidence](../../lean/GrossCrossings/Directional/PartnerIncidence.lean)
defines $K$ using the exact integer interval with the indicated
open and closed endpoints. At fixed coprime $D,E$, equal integer gaps
force equal $j$ and equal $n$. Thus $\sum_{j<D}K_{D,j}\le bx\sum_E m_E$.
No uniqueness of the numerator for a given $j$ is needed.

[PartnerScaleK](../../lean/GrossCrossings/Directional/PartnerScaleK.lean),
`probability_K_zero`, takes the following eventual bounds with
positive constants $c,C$ and subpower factors $F,G$.
$$
 bx\le CX,\quad \sum m_E\le CT,\quad \sum m_E^2\le GT,\quad
 \sum_{j<D}w_{D,j}^2\le(FRh\,m_D^2)^2,\quad
 cW_0\le(\log R)^2\sum w .
$$
It also requires $ax,bx,F\ge0$ and nonnegative weights.
Cauchy on each grid bounds the occupied mass by
$CFG\,RhT\sqrt{XT}$. After division by the total mass the remaining
scale is $\sqrt{\delta T}$ times a subpower and two logarithms.

For the separate sharp relative discrepancy, put
$A_D^*=\sum_{(D,E)=1}m_E\varphi(E)/E$ and $L_D=(b-a)xA_D^*/D$.
[PartnerIncidenceMean](../../lean/GrossCrossings/Directional/PartnerIncidenceMean.lean)
proves the finite lower bound
$\sum w|K-L_D|/\sum wL_D\ge1$ if the denominator is positive
and $(b-a)x\sum m_E\le D/2$ for every row, with nonnegative width
and weights.
[PartnerScaleSharp](../../lean/GrossCrossings/Directional/PartnerScaleSharp.lean),
`relativeError_K_ge_one`, obtains this eventually from
$\delta T\to0$, $|D-R^2|\le C'B$, $0<(b-a)x\le CX$, $\sum m_E\le CT$
and nonnegative weights. Positivity only needs one positively weighted
source with a coprime positive denominator of positive multiplicity,
eventually at each scale.

## Above the threshold

Use one fixed test $\psi$ supported in $[l,u]\subset(a,b)$ with $l>0$.
For $I>0$ set
$$
 N_{D,j}=\sum_{(D,E)=1}m_E\sum_{\substack{n\in\mathbb Z\\(n,E)=1}}
 \psi\!\left(\frac{Ej/D-n}{x/R^2}\right),\qquad
 M_D=\frac{x}{R^2}I A_D^* .
$$
In the application $I=\int\psi$ and the test is smooth and nonnegative.
Lean treats $I$ as a supplied constant. The support implication alone
suffices for the deterministic comparison.
[PartnerScaleBox](../../lean/GrossCrossings/Directional/PartnerScaleBox.lean)
derives $aR^2<lD$ and $uD\le bR^2$ uniformly from $|D-R^2|\le C'B$.
[PartnerIncidenceSmooth](../../lean/GrossCrossings/Directional/PartnerIncidenceSmooth.lean)
then reduces the infinite sum to the exact finite numerator interval
and proves $K_{D,j}=0\Rightarrow N_{D,j}=0$.

[PartnerScaleSmooth](../../lean/GrossCrossings/Directional/PartnerScaleSmooth.lean),
`probability_K_one`, uses the box and support conditions, nonnegative
weights, a subpower $F$ and positive constants $c,d,k$ with
$$
 kX\le x,\qquad cT\le(\log R)^2 A_D^*\quad(D\in S),\qquad
 dW_0\le(\log R)^2\sum w,\qquad
 \sum w|N_{D,j}-M_D|\le FV\mathcal E .
$$
These four bounds are needed eventually when $Q\ge1$.
[PartnerScaleMean](../../lean/GrossCrossings/Directional/PartnerScaleMean.lean)
gives the uniform lower bound $kIc\,\delta T/(\log R)^2$ on $M_D$.
The weight of all missing partners times this bound is at most the
absolute discrepancy. Consequently $1-P_R\le
 F(\log R)^4\mathcal E/(kIcd)\to0$.
[PartnerScaleProbability](../../lean/GrossCrossings/Directional/PartnerScaleProbability.lean)
provides the common normalization and event estimates for both sides.

## Remaining inputs

The [multiplicity estimates](short-partners-v21.md#1-statement),
[grid discrepancy](short-partners-v21.md#2-frequencies-on-a-fixed-grid),
[per-grid moment and uniform unit-mass bound](short-partners-v21.md#4-restoring-the-source-energy)
and [source mass lower bound](absolute-v21.md#3-the-absolute-mass-of-the-coefficients)
are inputs to this chain. See the [Lean guide](formal-v22.md#2-the-partner-grid)
for the separately verified multiplicity and Fourier estimates.
The identification of these estimates
with the chosen rows, weights and test remains part of that application.
The dense probability proof needs only one interior test. The dense
sharp relative discrepancy uses a separate
[two-sided smoothing argument](window-v22.md). At $\eta=1/7$ the exact model gives $\delta T=Q=1$ and
$\mathcal E=2$. This calculation determines no critical probability.
See [critical width](critical-width-v21.md) for the distinct discrepancy
obstruction. No conclusion about signed two-coefficient correlations
or a distribution on primes follows from these presence limits.

The [totient estimate](../../lean/GrossCrossings/Directional/PartnerScaleUnit.lean)
and its [weighted version](../../lean/GrossCrossings/Directional/PartnerScaleUnitRows.lean)
also give a version with an ordinary count of coprime partners.
[PartnerScaleUnitLimit](../../lean/GrossCrossings/Directional/PartnerScaleUnitLimit.lean)
proves `probability_K_one_of_count` with any fixed logarithmic power
loss in that count, retaining the smooth discrepancy and weight inputs.
