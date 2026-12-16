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

## What remains for the lower limit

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

## Scope and replay

The passage between even polar matrices and conjugacy classes of
maximal orders, including the recovery of an order from its Gross
lattice, is [on paper](README.md#1-matrices-short-norms-and-a-common-plane).
This is where the identification $B_M(p)=B(p)$ is made.
[Build and check the axioms](CHECKS.md#lean) in the pinned project.
A successful audit checks the declarations with their stated hypotheses.
