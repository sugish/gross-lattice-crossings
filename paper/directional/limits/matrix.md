# What Lean proves about the directional maximum

Let $M$ range over even symmetric positive definite integral matrices of size
three and determinant $2p$. Count primitive integer vectors for
$G=\operatorname{adj}M$, counting both signs. Write $B_M(p)$ for the least
nonnegative bound through which **every ordered pair** is either integrally
isometric or has a strict excess for its left member. This is
[`matrixMaximum`](../../../lean/GrossCrossings/Directional/MatrixSpectrum.lean).
It uses the infimum in the natural numbers. The proofs below establish
nonemptiness of the set of bounds for all primes $p\ge138240$.

## Two unconditional conclusions in the matrix model

**The upper endpoint.** For primes $p\ge138240$ the
[sharp theorem](../../../lean/GrossCrossings/Directional/MatrixSharp.lean) gives

$$
23B_M(p)\le 8p+121,\qquad
B_M(p)=\left\lfloor\frac{8p+121}{23}\right\rfloor
\quad\Longleftrightarrow\quad p\bmod23\in\{5,22\}.
$$

[`matrix_top_iff` and `matrix_eleven`](../../../lean/GrossCrossings/Directional/MatrixTop.lean)
give the full correction above the line. The ratio reaches or exceeds
$8/23$ precisely when $(p/23)=-1$ in Legendre notation. Then
$23B_M(p)-8p=t^2$. Each column occurs for infinitely many primes.

| $t$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $p\bmod23$ | 20 | 11 | 19 | 21 | 17 | 7 | 14 | 15 | 10 | 22 | 5 |

The last two corrections, 100 and 121, give equality after rounding.
`matrix_limsup` gives $\limsup B_M(p)/p=8/23$ and
`matrix_correction` gives $\limsup(23B_M(p)-8p)=121$.
The finite computation below $4096$ and the paper's smaller starting
threshold are [separate checks](../CHECKS.md).

**The upper part of the cluster set.** For every prime $D>300$ with
$D\equiv23\bmod24$, [`matrix_progression`](../../../lean/GrossCrossings/Directional/MatrixSpectrum.lean)
proves

$$
6DB_M(p)=(D+25)p+150
$$

on the [specified progression](README.md) for $p\ge10D^3$.
The [explicit pair](../../../lean/GrossCrossings/Directional/AxisCounts.lean)
already forces $p<6B_M(p)$ there. This is enough to run the
[upper estimate](../../../lean/GrossCrossings/Directional/InfiniteDirect.lean)
on each progression. Thus `matrix_axis_cluster` produces every value
$1/6+25/(6D)$ without an eventual lower estimate at other primes.

`matrix_upper_spectrum` puts $1/6$ in the cluster set, gives
$\liminf B_M(p)/p\le1/6$, and proves the part **strictly above**
$1/6$ is countably infinite, finite above each fixed larger cutoff,
and has $1/6$ as its only accumulation point. The full list of which
slopes occur and their prime densities remains a
[paper calculation](../spectrum/README.md).

## The lower endpoint

[`matrix_sixth_unconditional` and
`matrix_liminf`](../../../lean/GrossCrossings/Directional/MatrixLower.lean)
give $p\le 6B_M(p)$ for every prime $p\ge1\,468\,408$ and
$\liminf B_M(p)/p=1/6$. In fact equality in the integer bound
would make $p$ even. The proof of `matrix_spectrum_unconditional`
identifies the unique accumulation point of the **whole** cluster set.
[`gross_liminf`](../../../lean/GrossCrossings/Directional/GrossLimits.lean)
proves the same limit using intrinsic primitive shells of quaternion
subrings. See [the two directions of the comparison](#gross-shells-in-hamilton-quaternions).

## How the geometric hypotheses disappear

1. [`WeakCovers`](../../../lean/GrossCrossings/Directional/IsometricCounts.lean)
   asks for an integral congruence of the adjugates or a strict
   excess within the cutoff. Taking determinants gives a unimodular
   change of basis. [`Related`](../../../lean/GrossCrossings/Directional/Related.lean)
   tracks such changes through [centering](../../../lean/GrossCrossings/Directional/RelatedReduction.lean).
2. [`weakCovers_half`](../../../lean/GrossCrossings/Directional/WeakHalf.lean)
   uses a strict comparison interval ending at $\lfloor p/2\rfloor+1$.
   In the absence of an earlier excess, [the coarse estimate](../../../lean/GrossCrossings/Directional/CoarseRelated.lean)
   would force twice that endpoint to be at most $p$ unless the matrices
   are related. This step does not assume that a crossing exists.
3. If the least cutoff is positive, its predecessor fails.
   [`matrix_realizes`](../../../lean/GrossCrossings/Directional/MatrixSpectrum.lean)
   takes a pair witnessing that failure. Coverage at the cutoff forces
   strict excess exactly there. The zero case already satisfies the upper
   bound. [Saturation and basis extension](../../../lean/GrossCrossings/Directional/SaturatedExtension.lean)
   and [three-norm rigidity](../../../lean/GrossCrossings/Directional/Rigidity.lean)
   supply the geometric inputs for this pair.
4. [The sharp upper estimate](../../../lean/GrossCrossings/Directional/SharpUpper.lean)
   handles the remaining short axes, including
   [11](../../../lean/GrossCrossings/Directional/SharpAxis11.lean),
   [20](../../../lean/GrossCrossings/Directional/SharpAxis20.lean) and
   [32](../../../lean/GrossCrossings/Directional/SharpAxis32.lean).
   At norm 15 the [small-axis argument](../../../lean/GrossCrossings/Directional/SmallAxisRelatedBridge.lean)
   requires $k=2$. The [test at $p=101$](../../../lean/GrossCrossings/Directional/SmallAxisCounterexample.lean)
   has $k=1$ and first excesses at 27 and 28. This is an instance
   of the earlier family for $p\equiv11\bmod15$.
5. At or above $8/23$ only the block with $d=23,k=2$ survives.
   [Explicit matrices](../../../lean/GrossCrossings/Directional/AxisTwentyThree.lean)
   give the reverse inequality. The [centered root](../../../lean/GrossCrossings/Directional/SharpResidue.lean)
   is unique in $[1,11]$, so the two bounds coincide.

## An effective alternative at 31

Only one binary form in the right residue class is needed. The argument
does not estimate a class number or the size of a prime in a progression.

1. **Positive sign.** Suppose $(-6p/31)=1$. For $p>3$,
   [`reduced23_exists`](../../../lean/GrossCrossings/Directional/PlaneFormClass.lean)
   constructs a reduced $H=[a,2b,c]$ with $ac-b^2=24p$ representing
   $23\bmod24$. Dirichlet and reciprocity give a prime $q\equiv-1\bmod216$
   with $(-6p/q)=1$. Start with $[q,2b,(b^2+24p)/q]$ for a root
   $b^2\equiv-24p\bmod q$ and reduce, carrying along the represented
   residue. If $a\ge192$ this already gives `PlaneSupply`.
2. Otherwise $1\le a\le191$. The polynomial $az^2+2bz+c$ has a simple
   root modulo 31, including when $31\mid a$, in which case $31\nmid b$.
   [Lift it](../../../lean/GrossCrossings/Directional/PlaneLift31.lean)
   to a root $z$ modulo $31^2$ and put
   $H'=[961a,2(b+az),(az^2+2bz+c)/961]$.
   Its determinant is still $24p$ and
   $H'(x-zy,961y)=961H(x,y)$. The required residue survives since
   $961\equiv1\bmod24$.
3. [Reduce again](../../../lean/GrossCrossings/Directional/PlaneLift31Small.lean).
   At the start $A=961a\ge192$ and $192A\le24p$ by the stated threshold
   $8\cdot961\cdot191$. After centering the middle coefficient to $2j$,
   the last coefficient $e$ satisfies $Ae=24p+j^2$, so $e\ge192$.
   If $e<A$, swap and repeat with $e$ in place of $A$. This proves
   `PlaneSupply` on this branch. Two [inequivalent completions](../../../lean/GrossCrossings/Directional/GlueExistence.lean)
   agree below $p/6$.
4. **Negative sign.** Now $(-p/4\bmod31)$ is a nonzero square.
   [Choose](../../../lean/GrossCrossings/Directional/AxisThirtyOneRoot.lean)
   $1\le t\le15$ and $c$ with $p=31c-4t^2$.
   The [axis-31 pair](../../../lean/GrossCrossings/Directional/AxisThirtyOne.lean)
   uses the two binary blocks $[2,1,4]$ and $[1,1,8]$. The common
   minimum is 31. The first strict excess in the specified direction
   is two at $(8p+t^2)/31>p/6$. This branch needs no plane of
   determinant $24p$.

Every prime in range is covered. Combining this lower bound with the
progressions above proves the limit. The full Lean theorem makes no
hypothesis about eventual `PlaneSupply`.

## Other routes to the lower bound

[`matrix_spectrum`](../../../lean/GrossCrossings/Directional/MatrixSpectrum.lean)
proves the full limit statement given eventual `PlaneSupply`. Only the
lower inequality needs this input. The [paper proof](README.md#2-a-supply-of-binary-planes-for-every-sufficiently-large-prime)
uses class number growth and genus theory. The corresponding Lean
entry point `matrix_spectrum_of_class_count` takes a lower bound
$h\ge15488$ and at least $h/8$ distinct reduced triples in the required
fibre, eventually on the primes.

A second route makes the input at a single $p$ concrete. If
$D\ge192$, $D\equiv23\bmod24$, $D^2\le24p$ and $D\mid b^2+24p$,
center $b$ modulo $D$ and set $c=(b^2+24p)/D$. The resulting reduced
matrix has determinant $24p$ and represents 23 modulo 24.
[`PlaneLocal`](../../../lean/GrossCrossings/Directional/PlaneLocal.lean)
also supplies infinitely many such primes $p$ in every reduced progression.

For $p>3$, [one coset](../../../lean/GrossCrossings/Directional/PlaneCoset.lean)
of index 144 modulo $216p$ imposes $q\equiv-1\bmod216$ and
$(-q/p)=-1$. Any prime $q$ in it with $q^2\le24p$ works as $D$.
By reciprocity $(-6p/q)=1$, so twice a root of $-6p$ gives the required
root of $-24p$. [`PlaneBridge`](../../../lean/GrossCrossings/Directional/PlaneBridge.lean)
and [`PlaneLog`](../../../lean/GrossCrossings/Directional/PlaneLog.lean)
show that the least-prime bound of
[Lamzouri, Li and Soundararajan, Theorem 1.4](https://arxiv.org/pdf/1309.3595#page=3)
suffices when $24p\ge10^{18}$.

The cited paper assumes GRH for that bound. The local development takes
the [least-prime statement](https://github.com/senamakel/lls-grh/blob/649ccd812871bba1c41e7a9783ac267d4bdce574/LLS/Statement.lean#L57-L62)
as a hypothesis of `matrix_sixth_of_coset` and `matrix_spectrum_of_coset`.
The [external proof under GRH](https://github.com/senamakel/lls-grh/blob/649ccd812871bba1c41e7a9783ac267d4bdce574/LLS/Thm14/Main.lean#L85-L87)
uses a different Lean version and was not imported or audited here.
The class-number route on paper is unconditional.

## Gross shells in Hamilton quaternions

Take every subring $S$ of $\mathbb H$ admitting a
[`TraceBasis p S`](../../../lean/GrossCrossings/OrderSubring.lean).
This is a rank-four integral basis starting with 1 whose integral
trace pairing $\operatorname{Tr}(a\bar b)$ has determinant $p^2$.
[`grossMaximum`](../../../lean/GrossCrossings/Directional/GrossLatticeBridge.lean)
uses the least cutoff for every ordered pair of these subrings with
nonisometric Gross images. Each shell counts elements of the additive
image of $a\mapsto 2a-\operatorname{Tr}(a)$ with the given squared norm,
primitive **in that image**. Opposite signs count separately.

* From a basis, [`polar_exists`](../../../lean/GrossCrossings/Directional/GrossBridge.lean)
  gives an admissible matrix. The coordinate chart preserves addition,
  divisibility and squared norms. `reps_eq_count` compares the two
  counts at each integer. `isometric_iff` checks both directions of
  integral equivalence.
* Conversely [`realize`](../../../lean/GrossCrossings/Directional/OrderRealization.lean)
  constructs a basis for **every** admissible matrix. For $G=\operatorname{adj}M$
  construct an [oriented pure triple](../../../lean/GrossCrossings/Directional/QuaternionTriple.lean)
  with Gram matrix $G$. For a cyclic triple of indices take
  $B_i=(M_{jk}+u_i)/2$. Lean verifies the [16 products](../../../lean/GrossCrossings/Directional/OrderProducts.lean),
  [integral closure under multiplication](../../../lean/GrossCrossings/Directional/OrderClosure.lean),
  [trace determinant and projected Gram matrix](../../../lean/GrossCrossings/Directional/OrderTrace.lean)
  and the [actual subring basis](../../../lean/GrossCrossings/Directional/GrossSubring.lean).

Thus [`gross_eq_matrix`](../../../lean/GrossCrossings/Directional/GrossLimits.lean)
holds for every positive index, even a composite one. `gross_sixth`,
`gross_liminf` and `gross_spectrum_unconditional` apply to the prime
sequence. The [finite shell and attainment theorems](../../../lean/GrossCrossings/Directional/GrossShell.lean)
include finiteness of every primitive shell and existence of a pair
achieving the maximum for primes $p\ge1\,468\,408$.

## Nonconjugate orders

The [type version](../../../lean/GrossCrossings/Directional/GrossTypeMaximum.lean)
quantifies directly over nonconjugate Hamilton subrings with the indicated
basis. `type_iff_matrix` works at **each cutoff**. For these conjugacy
classes `type_liminf` and `type_limsup` give $1/6$ and $8/23$
without hypotheses. `type_attained` supplies the ordered pair for all
primes $p\ge1\,468\,408$.

* [`conjugate_iff`](../../../lean/GrossCrossings/Directional/GrossConjugacy.lean)
  proves that two such subrings are conjugate precisely when their
  Gross images are isometric. It compares [two pure generators](../../../lean/GrossCrossings/Directional/PairConjugacy.lean),
  accounts for a simultaneous sign on the third, then uses
  [trace parity](../../../lean/GrossCrossings/Directional/GrossTraceLift.lean)
  to recover the integral scalar part.
* [`maximal_in_rational_span`](../../../lean/GrossCrossings/Directional/OrderMaximal.lean)
  rules out every proper finitely generated overorder in the rational
  span at a prime index parameter. Indeed a rank-four overorder
  [has integral trace](../../../lean/GrossCrossings/Directional/OrderTraceIntegral.lean).
  The [index formula](../../../lean/GrossCrossings/Directional/OrderInclusion.lean)
  would force its trace determinant to be 1. A [basis starting at 1](../../../lean/GrossCrossings/Directional/OrderUnitBasis.lean)
  then contradicts the [reduced inequalities](../../../lean/GrossCrossings/Directional/OrderNonunit.lean)
  $3k^2\le d$ and $3d^2\le16k$ with $k>0$.

The [rational span](../../../lean/GrossCrossings/Directional/GrossRationalRank.lean)
$\mathbb Q[S]$ has dimension four with the original basis.
[`maximal_in_adjoin`](../../../lean/GrossCrossings/Directional/OrderRational.lean)
states maximality inside this algebra. If $T$ already lies in
$\mathbb Q[S]$, then $\mathbb Q[T]=\mathbb Q[S]$. In that case
`adjoin_isometric_iff` gives the equivalence with conjugation by a
**rational** unit. The [conjugator argument](../../../lean/GrossCrossings/Directional/GrossRationalConjugacy.lean)
works in any common finite-dimensional rational subalgebra.

The [all-maximal-orders proof](ramified.md) now gives the lower limit
inside one rational algebra of certified ramification per large prime.
Equality at **every cutoff** with a separately prescribed copy of
$B_{p,\infty}$ still uses the [quaternionic dictionary](README.md#1-matrices-short-norms-and-a-common-plane)
on paper. See the [classification roadmap](tau-ceti.md).

## Scope and replay

[Build and check the axioms](CHECKS.md#lean) in the pinned project.
A successful audit checks the declarations with their stated hypotheses.
