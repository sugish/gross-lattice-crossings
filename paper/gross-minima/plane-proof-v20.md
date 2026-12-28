# The polynomial part of the three-minimum law

This note tracks the first term of [equation (1)](five-transitions-v19.md#2-inclusion-with-proper-planes).
Set $x=b^3$, with $b$ a **length**. Count unoriented short lines in a
unimodular three-lattice, write $N$ for their number and $\mathcal P$
for the planes spanned by pairs of distinct short lines. If $N_P$ counts
the short lines in $P$, put $E=\sum_{P\in\mathcal P}(N_P-1)$.

## Probability and hypotheses

On the Borel group $G=\mathrm{SL}_3(\mathbb R)$, let $D$ be any fundamental
domain for the right action of $\mathrm{SL}_3(\mathbb Z)$. In Lean the input
is `hD : IsFundamentalDomain (Γ 3).op D (surfaceSL 3)`. The sample lattice
is $g\mathbb Z^3$. The measure [`HaarLaw.probability D`](../../lean/GrossCrossings/Directional/HaarLaw.lean)
restricts `surfaceSL 3` to $D$ and divides by its mass
$\zeta(2)\zeta(3)$, as checked in [`HaarPair.inverse_mass`](../../lean/GrossCrossings/Directional/HaarPairUnfold.lean).
[`HaarPair.exists_frameMean` and `frameMean`](../../lean/GrossCrossings/Directional/HaarPairMean.lean)
give existence of such a domain and the following formula for any such $D$.
For each Borel test set $T$ of ordered pairs, the expected count of
signed, saturated pairs in $T$ is $\operatorname{vol}_6(T)/(\zeta(2)\zeta(3))$.
Here the two vectors must generate the entire lattice section of their
plane. Individual primitivity alone would change the count.

## Why the excess contributes $11x^2/(12\zeta(3))$

[`PlaneExcess.test`](../../lean/GrossCrossings/Directional/PlaneExcessTest.lean)
marks the first vector $v$ and tests its companion $w$ by
$$
  \|w\|<r=\|v\|\le b,\qquad 2|\langle v,w\rangle|\le r^2 .
$$
[`ExcessCount.count_ae`](../../lean/GrossCrossings/Directional/ExcessCount.lean)
gives exactly $4E$ saturated pairs almost surely. Each line other than the
shortest in its plane contributes two choices of sign for its generator
and two for the reduced companion. The primitive pair mean makes equal
lengths and shear endpoints null, so the closed strip in Lean and the
half-open strip in the paper agree for this mean.

For $0<r\le b$, the [companion section](../../lean/GrossCrossings/Directional/PlaneExcessSection.lean)
has volume $\int_{-r/2}^{r/2}\pi(r^2-t^2)\,dt=11\pi r^3/12$.
[Radial integration](../../lean/GrossCrossings/Directional/PlaneExcessVolume.lean)
against $4\pi r^2\,dr$ gives $11\pi^2 b^6/18$. Multiplying by the pair
intensity, using $\zeta(2)=\pi^2/6$ and [dividing by four](../../lean/GrossCrossings/Directional/PlaneExcessMean.lean)
gives the stated mean. [`PlaneExcess.mean`](../../lean/GrossCrossings/Directional/PlaneExcessLaw.lean)
proves integrability and this identity for every $b\ge0$.

## Exact scope

For every $b>0$, the [line mean](../../lean/GrossCrossings/Directional/PlaneExcessLines.lean)
divides the primitive column count by two. The [plane mean](../../lean/GrossCrossings/Directional/PlaneExcessBase.lean)
divides the reduced saturated pair count by four almost surely.
[`PlaneExcess.polynomial`](../../lean/GrossCrossings/Directional/PlaneExcessPolynomial.lean)
proves integrability and the first two entries of
$$
  \mathbb E(N-E,\#\mathcal P,0)
    =\frac{1}{\zeta(3)}(2\pi x/3-11x^2/12,\ x^2/2,\ 0).
$$
The subtraction is in $\mathbb R$. This expression counts incidences even
when the short lines span all three dimensions.

**Remaining step.** For $0<x<2$ the three event probabilities also require
$\sum_{S\in\{B,T,Q,D,K\}}v_S m_S(x)$, where $m_S$ is the expected number
of spanning subsets of type $S$. The [finite incidence calculation](../../lean/GrossCrossings/Directional/FiveIncidence.lean)
does not itself evaluate these Haar means. The identification with the
analytic integrals and the analytic remainders for all five corrections
remain outside this proof. See the [scope of the other checks](shape-guide-v19.md).
