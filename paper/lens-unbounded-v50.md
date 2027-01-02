# Unbounded jumps in the topological complexity of lens spaces

## What to check

Fix **one odd prime** $p$. Write $T_p(m)=\mathrm{TC}(S^{2m+1}/C_p)$ for
the scalar action and the reduced convention. [Minowa, Problem 7.2, p. 19](https://arxiv.org/pdf/2612.15373v1#page=19)
asks about strict increase and then asks about bounded increments if
strict increase holds. Compare consecutive defined spaces, so $m\ge1$.

* Strict increase fails. [LensInterval33.adjacent_equal](../lean/GrossCrossings/Directional/LensInterval33.lean)
  gives $T_p(p-2)=T_p(p-1)=2p-1$ together with `plateau`.
* The increments themselves are unbounded. For every $L,M\in\mathbb N$,
  [LensPrimary46.unbounded](../lean/GrossCrossings/Directional/LensPrimary46.lean)
  gives **one** $a\ge1$ such that $p^a>L$ and
  $T_p(p^a)-T_p(p^a-1)>M$. Both thresholds may depend on $p$.

More precisely, take $j\ge0$, $b=1+p^2j$, $c=b(p-1)$ and
$q=p^{2c+b}$. Then

$$
 T_p(q)=4q+1,\qquad T_p(q-1)\le4q-2c-1,\qquad
 T_p(q)-T_p(q-1)\ge2c+2.
$$

For $p=3$, $j=0$ this gives $T_3(243)=973$ and $T_3(242)\le967$.
The [signed difference](../lean/GrossCrossings/Directional/LensRay46Growth.lean)
tends to infinity along these indices. This gives a lower bound on a
subsequence. It does not determine every jump.

## Identify the invariant before checking the proof

[Minowa, pp. 1–2](https://arxiv.org/pdf/2612.15373v1#page=1) counts
$n+1$ open domains for a complexity of $n$. In
[LensTC30](../lean/GrossCrossings/Directional/LensTC30.lean),
`planner_iff_exists_section` identifies a continuous planner on
$U\times[0,1]$ with a continuous local section of the endpoint map
in the compact-open topology. `tc_le_iff` gives precisely this open-cover
test. [LensSphere31.L](../lean/GrossCrossings/Directional/LensSphere31.lean)
takes the orbit quotient of the unit sphere in $\mathbb C^{m+1}$ by
scalar $p$th roots of unity when its second argument is $m+1$.
[LensProfile31.T](../lean/GrossCrossings/Directional/LensProfile31.lean)
applies `tc` directly to this quotient.
[LensCeiling32.finite](../lean/GrossCrossings/Directional/LensCeiling32.lean)
rules out infinity before conversion to natural numbers.

## Where the geometric hypothesis is discharged

Set $n=p^b$, $N=2q$, $m=2n+2c-1$ in the primary comparison. Here $m$
is the skeleton cutoff. The two-factor join model uses invariant maps
on the $2n$-skeleton relative to its $(2n-2)$-skeleton. The target sphere
lies in $\mathbb C^n\times\mathbb R$ with south as base point.

1. [`generic`](../lean/GrossCrossings/Directional/LensRay46Generic.lean)
   supplies lists $a_i,b_i$ with characters $u^{-1}$ and $v$ on the two factors.
   A common zero of $d$ selected entries costs dimension at least $2d$.
   The [product path](../lean/GrossCrossings/Directional/LensPrimary46Path.lean)
   starts at north. Its endpoint uses $(a_i b_i)_i$.
   [`BandChart.pole`](../lean/GrossCrossings/Directional/LensPrimary46Pole.lean)
   uses the same frame to produce the pole condition and the scalar map $Z$.
2. At each north point of $Z$ exactly one factor per coordinate vanishes.
   The [unique subset](../lean/GrossCrossings/Directional/LensPrimary46Select.lean)
   $I$ records the vanishing $a_i$. The term $F_I$ uses these $a_i$ and
   the remaining $b_i$. The [extreme terms](../lean/GrossCrossings/Directional/LensPrimary46Pure.lean)
   are the actual restricted pullbacks.
3. At the **same nearby point** $y$, off the north locus, the horizontal
   coordinates satisfy $Z_h(y)=r(y)M(y)(F_I)_h(y)$, $r(y)>0$.
   Write $M(y)=A(y)D(y)G(y)^{-1}$. The [linear map](../lean/GrossCrossings/Directional/LensRay46Scalar.lean)
   first undoes the selected frame $G$. The weighted permutation $D$
   multiplies by the complementary nonzero factors and restores the
   order. The product frame $A$ acts last. A
   [common path of coefficients](../lean/GrossCrossings/Directional/LensRay46.lean)
   handles the positive radial factors. [`sum_germs`](../lean/GrossCrossings/Directional/LensPrimary46Separate.lean)
   separates all supports while preserving each germ at north, so the
   local comparisons identify $[Z]=\sum_I[F_I]$.
4. [`match_lists`](../lean/GrossCrossings/Directional/LensPrimary46Match.lean)
   pairs only the symmetric difference. Restoring any slots retains
   injectivity within each list. One-slot relative homotopies in a
   [common frame](../lean/GrossCrossings/Directional/LensPrimary46Phases.lean)
   give the same class for every subset of the same intermediate size.
   A slot fixed by the second action gives
   [`mixed_layer`](../lean/GrossCrossings/Directional/LensPrimary46Piece.lean)
   via transfer, killing that class by $p$. Since $p\mid\binom nr$
   for $0<r<n$, [`split`](../lean/GrossCrossings/Directional/LensPrimary46Split.lean)
   leaves precisely $[F_{\mathrm{all}}]+[F_\varnothing]$.
5. [`comparisons` and `onFaces`](../lean/GrossCrossings/Directional/LensPrimary46.lean)
   apply this identity to the [band frame](../lean/GrossCrossings/Directional/LensJoinBand41.lean)
   and supply the missing [comparison](../lean/GrossCrossings/Directional/LensCriterion45.lean).
   [`OnFaces`](../lean/GrossCrossings/Directional/LensRestriction38.lean)
   uses a single section space on the entire union of faces. The resulting
   [predecessor estimate](../lean/GrossCrossings/Directional/LensCofinal42.lean)
   combines with [`at_powers`](../lean/GrossCrossings/Directional/LensPowers32.lean)
   to give the displayed jump. No `OnFaces`, `Layers` or external
   cohomological estimate is an input to `LensPrimary46.unbounded`.

## Replay

From `lean/` in one checkout, use [the pinned Lean toolchain](../lean/lean-toolchain)
and [mathlib revision](../lean/lakefile.toml).

```sh
lake build GrossCrossings.Directional.LensInterval33 GrossCrossings.Directional.LensRay46Growth
lake env lean -DwarningAsError=true GrossCrossings/Directional/LensPrimary46.lean
lake env lean -DwarningAsError=true GrossCrossings/Directional/LensRay46Growth.lean
```

The second command prints the axioms of `comparison`, `comparisons`,
`onFaces` and `unbounded`. Expect only `propext`, `Classical.choice`
and `Quot.sound`. Inspect the theorem types as well. An axiom list alone
cannot distinguish a conditional implication from a proved hypothesis.
