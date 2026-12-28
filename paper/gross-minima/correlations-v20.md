# How close is the first cubic return to the exponent 2/7?

Let $h_p$ be the minimum of $3\log\lambda_3$ over the normalized
Gross lattices in characteristic $p$, using successive **lengths**.
The [unconditional bounds](shape-guide-v19.md) remain
$$
 p^{-2/7-\varepsilon}<h_p\le p^{-4/21+\varepsilon}
$$
for every fixed small $\varepsilon>0$ outside a density-zero set of
primes. **The exponent is open.** To obtain $h_p=p^{-2/7+o(1)}$
in density, the missing direction is an upper bound on $h_p$ for
exponents arbitrarily close to $2/7$ from below. A limit law at the
endpoint would be a separate result.

## What is settled in these notes?

Write $h=(\inf I)^{-\alpha}$, $R=(2\inf I)^{1/3}$, $\beta=3\alpha$,
$H=Rh$, $U=R\sqrt h$ and $T=H^2U$. The natural count has scale
$Th=2(\inf I)^{1-7\alpha/2}$. In a local box, the Fourier calculation
gives a diagonal energy $E_I$ and a signed contribution $\mathcal C_I$
from **different** leading minors $D=ab-u^2$.

| Result | Scope and proof |
| --- | --- |
| Coincidences within one minor | [Four-dimensional lattice argument](equal-minors-v20.md) and [explicit coefficient](coefficient-v20.md). For $1/2<\beta<1$, signed permutations give the entire leading term of $E_I$, including square factors, parity and nonsymmetric boxes. |
| All repeated fractions | [Denominator reduction](diagonal-v20.md). Below the threshold these and all equal-minor terms save a power. Large common factors and very small differences can also be [removed](sparse-v20.md). |
| Failure of a candidate bound | [Mixed moment](mixed-v20.md). A column permutation can count the same ternary matrix twice. The unweighted positive-part second moment fails even for [three distinct diagonal entries](three-diagonals-v20.md), whenever $4/15<\alpha<2/7$. |
| Exact scale $\alpha=2/7$ | $Th=2$ and $E_I/(Th)^2\to\mathcal K/2$. For small fixed bumps the variance after removing low denominators has a [positive lower bound](endpoint-v20.md) over **integers**. No prime variance or distribution follows. |
| Shared entries, unconditional | [Fourth moment in the off-diagonal entry](shared-v20.md). In the high-frequency sum the cost of pairs sharing one or more diagonal entries saves a power for $\alpha<1/5$. If both entries agree up to order this works for $\alpha<5/21$. |
| Conditional improvement | Assuming the odd squarefree case of [Baier's Hypothesis 1.1](https://arxiv.org/pdf/2609.21195#page=2), the [rough family](cross-v20.md) gives existence and the [extension to all primitive blocks](lifts-v20.md#3-conditional-consequence-for-primitive-blocks) gives the [Haar asymptotic (H1)](return-haar-v19.md) for each $\alpha<1/5$. |
| Different route | [Scalar translations](circle-v20.md) give explicit major boxes and remove the singular differences. The estimate for the remaining nonsingular differences is open. |

**The main question for review.** Can one prove the one-sided
[estimate (9)](diagonal-v20.md#6-what-remains) for the actual signed
coefficients, after [the sparse exclusions](sparse-v20.md)?
A sufficient, stronger bound is [the weighted second moment (2)](mixed-v20.md#1-an-estimate-that-would-suffice).
The weight accounts for a shared diagonal entry. Its necessity in
this approach does not prove its sufficiency. See also the
[reciprocity calculation](reciprocal-v20.md), [Sobolev obstructions](sobolev-v20.md)
and [literature and parameter checks](comparison-v20.md).

## Formal verification

The estimates with asymptotic error terms above are mathematical
arguments on paper. The Lean files prove finite identities, inequalities
and selected exact analytic results. In particular:

* [SignedDistinct](../../lean/GrossCrossings/Directional/SignedDistinct.lean)
  proves the finite one-sided reduction. Take a common grid of size
  $d$ for the fractions, injectively label its points $x_i$, absorb the
  center phases into the coefficients and use an arc of $M$ grid steps.
  The exact intersection weight is $(M-\operatorname{dist}(x_i,x_j))_+$.
  Distinct points of one minor are assumed at least $M$ steps apart.
  The interval of tested characters uses representatives $8|r|M\le d$.
  This is a discrete analogue of the sinc argument. Its proof does
  not assume the desired saving. The final bound takes an upper bound
  on the different-minor sum as an **input**.
  [SignedSparse](../../lean/GrossCrossings/Directional/SignedSparse.lean)
  bounds the cost of a symmetric weight by its largest row sum.
* [Prime-power labels](../../lean/GrossCrossings/Directional/MatchedRoots.lean),
  [block collisions](../../lean/GrossCrossings/Directional/DiagonalBlock.lean),
  [the two shortest directions](../../lean/GrossCrossings/Directional/ShortSliceTwin.lean)
  and [Gram rigidity](equal-minors-v20.md#5-formal-scope) support the
  diagonal proof. [Local arithmetic](cross-v20.md),
  [mixed inequalities and coloring](mixed-v20.md) are separate checks.
* Two analytic parts from the earlier work now have their own proof
  guides. [The local cofactor volume](integral-proof-v20.md) gives
  $128\sqrt2\pi/105$ and the normalization $64\sqrt2\pi/(105\zeta(3))$.
  [The plane-excess mean](plane-proof-v20.md) gives
  $11b^6/(12\zeta(3))$ from the Haar average for saturated pairs.
  Neither computes arithmetic cancellation between blocks.

From the repository root use the pinned Lean toolchain and mathlib.

~~~sh
cd lean
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true CheckCorrelations.lean
~~~

[CheckCorrelations.lean](../../lean/CheckCorrelations.lean) checks
every compiled theorem declaration in the 67 listed modules, including
generated ones. The original run found 729, with zero dependencies
outside the three standard axioms and no added axioms.

## Independent finite checks

Run each with Python 3 from the repository root, using only the standard
library. These tests are regression checks, not proofs of asymptotics.

~~~sh
python -I -B paper/gross-minima/check_matched_v20.py
python -I -B paper/gross-minima/check_twins_v20.py
python -I -B paper/gross-minima/check_cross_v20.py
python -I -B paper/gross-minima/check_lifts_v20.py
python -I -B paper/gross-minima/check_circle_v20.py
python -I -B paper/gross-minima/check_fourth_v20.py
~~~

| Script | Expected check |
| --- | --- |
| [Matched roots](check_matched_v20.py) | 27,081,806 residue pairs, 277,746 solutions and 5,352 subgroups. The cover can overlap. |
| [Complementary divisors](check_twins_v20.py) | 5,208 boxes, 1,278,296 pairs, 46,584 requiring noncoprime factors. |
| [Signed phases](check_cross_v20.py) | 120,408 terms including 30,048 wrapped lifts. |
| [Common factors](check_lifts_v20.py) | 9,600 lifts, 4,740 reduced-denominator checks and 39 coherent local cases. |
| [Scalar translations](check_circle_v20.py) | Moduli 1–9 and 102,789 same-trace pairs, including 27,453 singular differences. |
| [Quadratic fourth moment](check_fourth_v20.py) | 4,263 exact comparisons, including 1,225 with a proper common factor. |
