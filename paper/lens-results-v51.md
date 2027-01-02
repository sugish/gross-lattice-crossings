# Lens-space results and verification guide

For the full prime-power classification and the results on signed jumps, see
[the updated verification guide](lens-results-v58.md).

Write $T_p(m)$ for reduced topological complexity of the scalar quotient
$S^{2m+1}/C_p$ and $\Delta_p(m)=T_p(m)-T_p(m-1)$. The arguments below
distinguish a theorem on the spaces from results about obstructions.

## A theorem about actual motion planners

For every fixed odd prime $p$ and every $j\ge0$, put
$b=1+p^2j$ and $q=p^{(2p-1)b}$. Then
$$
\Delta_p(q)\ge 2(p-1)b+2.
$$
In particular, the increments are unbounded at arbitrarily large indices.
This assertion does not require strict increase. The earlier equal adjacent
values answer the first question in
[Minowa, Problem 7.2](https://arxiv.org/pdf/2612.15373v1#page=19) negatively.

The [geometric guide](lens-unbounded-v50.md) identifies the invariant and
traces the proof through the simultaneous representatives on the union of
faces. The [construction](../lean/GrossCrossings/Directional/LensPrimary46.lean)
proves the comparison needed by the earlier conditional criterion.
The [quantitative theorem](../lean/GrossCrossings/Directional/LensRay46Growth.lean)
uses signed integer subtraction. The limit is along this explicit subsequence.

## What can be detected at the preceding index?

* The [first computations](minowa-ideas-v45.md) and [digit argument](minowa-digits-v46.md)
  give two finite tests when $Q=p^A$ and $m=Q-1$. For odd $p$ and $A\ge7$
  the [uniform threshold theorem](../lean/GrossCrossings/Directional/LensArithmetic46.lean)
  determines their common first successful parameter, including equality.
  The special sequence in that file also covers smaller exponents.
* The [translation argument](lens-vandermonde-v51.md) directly identifies
  the test with nonmembership in the full localized relation module.
  It compares the existence of a detecting row. The values on each
  individual row need not agree.
* The [fluctuation theorem](lens-clt-v51.md) determines both the Gaussian
  law and the exceptional limiting ratios for the correction to this
  arithmetic threshold. No distribution of the TC jumps follows from it.
* The [Brown–Peterson argument](lens-direct-bp-v49.md) gives a paper proof
  relating detection to $T_p(m)\ge 2N+1$ for $N=2m-d$ in the stated range.
  The identification with cohomology and the transfer are outside the Lean
  results. The [algebraic power identity](../lean/GrossCrossings/Directional/LensPower49.lean)
  is formalized separately.

## A sharper test at the cube

For $p=5$ the first calculations gave the target dimension $441$ in
[the original question](minowa-next-v47.md). The
[relative Euler argument](lens-axial-v48.md) excludes the axial map into that
target and gives $T_5(124)\ge442$ and $\Delta_5(125)\le59$ on paper.
The proof that the coefficient equations contradict one another is formalized
[at five](../lean/GrossCrossings/Directional/LensSteenrod46.lean),
[for every odd prime at the cube](../lean/GrossCrossings/Directional/LensContradiction47.lean)
and [for the one-carry family](../lean/GrossCrossings/Directional/LensObstruction47.lean).
The passage from a hypothetical section to the integral lift and reduced-power
equations uses topology on paper. Solvability at a larger dimension does
not establish existence of a map.

## Reproduction

From the repository root, with Python assertions enabled, run

~~~sh
python3 paper/minowa-ideas-v45.py
python3 paper/minowa-digits-v46.py
~~~

Expected totals are 20 table entries, 525 valuations, 48 shifted tests,
334,000 block comparisons and 621 optimization comparisons. All eight
pairs of successive detection outcomes in the second script should be
false then true. The [direct note](lens-direct-bp-v49.md#7-consequences-and-checks)
includes another finite check of 39,375 cases.

For the formal results, use the pinned Lean version and dependencies.

~~~sh
cd lean
lake build
lake env lean -DwarningAsError=true Audit.lean
~~~

The four module audits cover
[arithmetic](../lean/GrossCrossings/Directional/LensAudit46.lean),
[the limit law and coefficient equations](../lean/GrossCrossings/Directional/LensAudit47.lean),
[geometry](../lean/GrossCrossings/Directional/LensAudit48.lean) and
[the direct comparison](../lean/GrossCrossings/Directional/LensAudit49.lean).
They reject new axioms and any theorem depending on an axiom outside
the three standard ones. Read the theorem statements to see which
hypotheses have been discharged.
