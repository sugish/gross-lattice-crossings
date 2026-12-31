# Recurring exact jumps and the geometry of the unboundedness proof

Write $S(q)$ for the unit sphere of $\mathbb C^q$ and
$T_p(m)=\mathrm{TC}(S(m+1)/C_p)$ with the reduced convention. A
planner with $k+1$ domains gives an upper bound of $k$. Throughout
the first two sections $p$ is a fixed odd prime. All Lean references
are in `GrossCrossings.Directional`.

**Formal status.** The recurring equalities and the constant jump
bound below have complete Lean proofs. Unbounded jumps are proved
in a [paper argument](lens-cellular-v36.md) and reduced in Lean to
an explicit remaining construction, `LensRestriction38.OnFaces`.
The latter is a hypothesis in the theorem type. A clean axiom audit
does not discharge it.

**Update.** The [finite-join proof guide](lens-geometry-v42.md) gives
the later reduction, its precise remaining hypothesis, and the code
for the permutation homotopies and the extension step. The status
below records the earlier v38 checkpoint.

## An exact recurring profile

Suppose $t\ge0$ and $p\nmid\binom{2t}{t}$. Then for **every**
$0\le j<p$,
$$
 T_p(pt+j)=4pt+\min(4j+1,2p-1).
$$

For example, the calculation at $p=3$, $t=3$ and the next index reads

| $m$ | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|
| $T_3(m)$ | 37 | 41 | 41 | 49 |

[The four values](LensBlockExample.lean) are also checked together in Lean.
[The block theorem](../lean/GrossCrossings/Directional/LensPlateau37.lean)
gives the first three entries. The last also uses the digit test for
$t+1$. More generally, take $a\ge1$, $t=p^a$ and $m=p(t+1)$.
Both $t$ and $t+1$ double without a carry in base $p$. Thus

$$
 T_p(m-2)=T_p(m-1),\qquad
 T_p(m-1)+2p+2=T_p(m)=4m+1.
$$

[The exact jump and infinitude](../lean/GrossCrossings/Directional/LensExact37.lean)
include a finite value on the right, since the Lean definition also
allows infinite complexity. There are infinitely many zero jumps and
infinitely many jumps of size exactly $2p+2$ for the same fixed prime.

**Proof of the profile.** Set $u=pt+\min(j,(p-1)/2)$. Doubling $u$
has no carry, so the binomial lower bound with both exponents $u$ gives
$T_p(pt+j)\ge4u+1$. For $2j<p$ the general upper bound matches.
These inputs are [Farber–Grant, Corollary 10 and Theorems 11–12](https://arxiv.org/pdf/0706.2497#page=7)
after subtracting one, with [a Lean lower bound](../lean/GrossCrossings/Directional/LensLower32.lean)
and [the digit argument](../lean/GrossCrossings/Directional/LensDigits37.lean).
This use of the lower bound needs no monotonicity of $T_p$.

The matching **upper** bound late in the block is the extra step.
The [frame in dimension $p$](../lean/GrossCrossings/Directional/LensRectFrame36.lean)
gives a nonzero vector $B(x,y)$ on pairs of unit $p$-blocks, transforming
by $u^{-1}v$ under the two scalar actions. Extend by multiplying its value
on normalized inputs by the product of the two norms and put zero on
either axis. The extension is continuous. Pad both inputs with zeros to
$t+1$ blocks. For each $\ell=0,\ldots,2t$ use the sum of $B(x_i,y_j)$
over $i+j=\ell$. At the sum of the two first nonzero indices only
one term survives. Normalizing gives a difference map into $S(p(2t+1))$.
For $t>0$ this complex dimension exceeds $pt+j+1$, so the
[planner construction](../lean/GrossCrossings/Directional/LensDiffPlan31.lean)
gives $T_p(pt+j)\le 4pt+2p-1$. For $t=0$ the
[first block proof](../lean/GrossCrossings/Directional/LensInterval33.lean)
also covers the endpoint of equal dimensions. This proves the formula.

The same [block convolution](../lean/GrossCrossings/Directional/LensRepeat36.lean)
gives $T_p(p^a-1)+2p+2\le T_p(p^a)$ for **every** $a\ge1$.
The block starting at $p^a-p$ need not satisfy the digit hypothesis.
For example, the unconditional bound on the jump into $243$ for $p=3$
is $8$ by this construction. The stronger $12$ in the
[earlier comparison](lens-literature-v31.md) comes from a paper
estimate. A fixed positive lower bound alone cannot prove unboundedness.

## An explicit zero set

In the [finite cellular approach](lens-cellular-v36.md), use
$C=b(p-1)$, $P=p^b$, $q=p^{2C+b}$, $Q=p^{2C}$, $t=2Q-1$,
$w=2C-2$, $R=P-C$ and $K=2q-C=tP+R$.
Here $R$ is the **complex** residual rank. The paper uses $r=2R$
for the real rank. The cofinal choice $b=1+p^2j$ makes
[the required small frame](../lean/GrossCrossings/Directional/LensSkeleton36.lean)
available for every $j\ge0$. On this sequence $q\ge C+2$.

For $x,y\in S(q)$ multiply the two polynomials having coefficients
$\overline{x_i}$ and $y_i$, respectively. Let $v(x,y)$ be their first
$R$ product coefficients, starting with the constant term. This vector
transforms by the difference character. If $i,j$ are the first nonzero
indices then the coefficient at $i+j$ is
$\overline{x_i}y_j\ne0$ and all earlier coefficients vanish.
Let $F_i$ be the face with its initial $i$ coordinates zero. Thus

$$
 Z_R=v^{-1}(0)=\bigcup_{i=0}^{R} F_i\times F_{R-i}.
$$

For the reverse inclusion criterion when the two initial runs have
lengths $i',j'$ with $i'+j'\ge R$, choose $i=\max(0,R-j')$.
Each $F_i$ is equivariantly homeomorphic to $S(q-i)$.
Every product in the union has real dimension
$4q-2-2R=2tP+w$. These identities are checked in
[the coefficient calculation](../lean/GrossCrossings/Directional/LensResidualVector38.lean),
[the face homeomorphisms](../lean/GrossCrossings/Directional/LensFace38.lean),
[the zero set](../lean/GrossCrossings/Directional/LensZero38.lean) and
[the arithmetic dimension bounds](../lean/GrossCrossings/Directional/LensSliceDims38.lean).
In the [polygon join structure](lens-local-v37.md#1-cutting-an-ordered-simplex)
these faces are subjoins, so their products descend to subcomplexes.
Consequently $Z_R/C_p^2$ lies in the $2tP+w$ skeleton used for the product.
This last containment uses a compatible cell structure. Abstract dimension
alone would not imply it, and the CW identification is still on paper.

**Why only this region matters.** In the actual space of equivariant
sections over $Z_R$ with values in the unit sphere in
$\mathbb C^{tP}\oplus\mathbb R$, consider the north and south poles.
An equality of their [path components](../lean/GrossCrossings/Directional/LensPoleClass38.lean)
gives a single continuous homotopy $(V,H)$ on the union. Separate paths
on its faces would need compatibility on all intersections.

Extend $V,H$ to the whole product times the interval by Tietze, and
project to the prescribed character and to invariants by averaging.
Correct the height at the two endpoints by subtracting the affine
interpolation of its endpoint errors. This preserves its values on
$Z_R$. Adjoin $v$ to the extended $V$. The resulting vector is nonzero
when the corrected height is zero, since $v$ protects the complement and
the original unit-sphere identity protects $Z_R$.

The [residual extension](../lean/GrossCrossings/Directional/LensResidual37.lean)
and [equivariant perturbation](../lean/GrossCrossings/Directional/LensMove37.lean)
now give a difference map into $S(K)$ for $q+2\le K$. See the
[two-time calculation](lens-local-v37.md#3-avoiding-two-zeros-with-five-extra-real-variables).
In particular [the full pole condition](../lean/GrossCrossings/Directional/LensBridge37.lean)
is equivalent in this range to an actual nowhere-zero section. Using
$Z_R$ avoids the second cellular diagonal in Lemma 7 of the paper.
The diagonal used to define the product in Lemma 5 is still required.

## What the cellular reduction still needs

The [entry point](../lean/GrossCrossings/Directional/LensRestriction38.lean)
is `LensRestriction38.unbounded`. For each bound $M$ and cutoff $N$,
it concludes that some $p^a>N$ satisfies
$T_p(p^a-1)+M<T_p(p^a)$ **assuming** `OnFaces p`.
The small frame is passed to that hypothesis by the theorem itself.

To realize the hypothesis, the intended construction is to evaluate
Lemma 5 of [the cellular proof](lens-cellular-v36.md) directly on
$Z_R/C_p^2$ by restricting the diagonal and the homotopies used there.
The target monoid in `Calculation` must be identified by a bijection
with the actual components over $Z_R$. Its identity must correspond to
the south pole. Evaluating on $t$ copies of the Euler representative
must give the north pole. The required algebraic data are listed in
[`LensCellular37.Terms`](../lean/GrossCrossings/Directional/LensCellular37.lean).
No such family is constructed in the current formalization.

| Step | Checked in Lean | Remaining geometric input |
|---|---|---|
| Frames | [Equivariant frames on a band](../lean/GrossCrossings/Directional/LensBand37.lean) and [radial deformation](../lean/GrossCrossings/Directional/LensCompact37.lean) | Realize the polygon coordinates on the sphere and use these frames to identify scalar and bundle representatives at infinity. |
| Addition and primary image | [The mixed powers cancel](../lean/GrossCrossings/Directional/LensPrimary37.lean) in the even cohomology ring under the stated identities. | Build relative Borsuk addition and the degree map, and identify the three primary images by the Euler calculation. |
| Raising the filtration | [Finite-group annihilation](../lean/GrossCrossings/Directional/LensCyclic36.lean) and [iteration on representatives](../lean/GrossCrossings/Directional/LensRaise37.lean). | Use relative maps fixed successively on higher skeleta of one factor. Construct the obstruction map and prove its kernel lifts. |
| Diagonal and products | [Ordered cut counts](../lean/GrossCrossings/Directional/LensSlices37.lean), [slot bounds](../lean/GrossCrossings/Directional/LensWeight37.lean) and [support accounting](../lean/GrossCrossings/Directional/LensSupport38.lean). | Construct and glue the continuous product, justify symmetry and additivity, and supply simultaneous representatives for the dimension test. |
| Final assembly | [Multinomial cancellation](../lean/GrossCrossings/Directional/LensFold37.lean), [dimension costs](../lean/GrossCrossings/Directional/LensCost37.lean), the face reduction and the planner bound. | Show that the actual product on the face union has the two prescribed pole values. |

Two details matter in the missing construction.

1. The common scalar group uses homotopies relative to the
   $(2P-2)$-skeleton. Representatives can be taken constant at infinity
   on the $(2P-1)$-skeleton. Fixing this larger skeleton in **every**
   homotopy would prevent the coboundary adjustment in Lemma 3.
   The groups `Steps.B i` keep the extra relative data until the
   obstruction is evaluated. For $k=2P+i$ in the range used, one can
   compare the single-factor cohomology with that of $C_p$ using the
   sphere cover, since $0<k<2q-1$ and cells through $k+1$ are retained.
2. A term with $j$ error factors already consumes $j$ extra dimensions.
   It needs divisibility by $p^{w+1-j}$ in the remaining binomial, not
   a uniform $p^{w+1}$. The [carry test and counterexample](../lean/GrossCrossings/Directional/LensCut37.lean)
   use $p=3$, $w=10$, $Q=3^{12}$, $k=Q-1$, $\ell=Q-9$, $j=9$.
   Here $v_3\binom{k+\ell}{k}=10$, strictly below $11$.
   The proof uses the weaker, sufficient exponent. This diagnostic
   concerns the remaining binomial, not a failure of the jump bound.

## Independent arithmetic check

From the repository root run `node paper/check-lens-blocks-v38.mjs`.
The [script](check-lens-blocks-v38.mjs) forms central binomial coefficients
by exact integer recurrence, tests divisibility and compares the resulting
lower bound to the minimum of the general and block upper bounds.
It checks 270,848 indices for the 24 odd primes up to 97 and
$0\le t<256$. Of 6,144 blocks, 2,862 have matching bounds on every
entry (142,478 entries). The other indices remain undecided by this
pair of bounds. There are 2,662 exact exits between sampled blocks
and another 11 from the final blocks to the first index just outside
the sample. This checks the arithmetic and indexing only.

## Replay

Use the toolchain pinned by the repository. In Bash from the repository
root, run the following commands. The cache step is optional if Mathlib
is already built.

```bash
cd lean
mapfile -t modules < <(awk '$1 == "import" && $2 ~ /^Mathlib\./ {print $2}' GrossCrossings/Directional/Lens*.lean | sort -u)
lake exe cache get "${modules[@]}"
lake build GrossCrossings.Directional.LensAudit36 GrossCrossings.Directional.LensAudit37 GrossCrossings.Directional.LensAudit38
for v in 36 37 38
do
  lake env lean -DwarningAsError=true "GrossCrossings/Directional/LensAudit$v.lean" || exit 1
done
lake env lean -DwarningAsError=true ../paper/LensBlockExample.lean
lake env leanchecker -v GrossCrossings.Directional
```

The [36](../lean/GrossCrossings/Directional/LensAudit36.lean),
[37](../lean/GrossCrossings/Directional/LensAudit37.lean) and
[38](../lean/GrossCrossings/Directional/LensAudit38.lean) audits inspect
19, 34 and 7 proof modules. They reject new axioms and check every
theorem declaration against `propext`, `Classical.choice` and `Quot.sound`.
The counts include generated declarations. Read the theorem signatures
for hypotheses. The separate kernel replay checks compiled modules in
the namespace on the active search path.

## Research directions

- The first formal target is the relative wedge construction on the
  face union. Its two hard requirements are compatibility on intersections
  and one spare dimension for the homotopy interchanging adjacent factors.
- The [prime-power reduction](lens-sylow-v37.md) and its
  [sequential version](lens-sylow-sequential-v37.md) give paper arguments
  reducing scalar lens spaces at composite orders to their prime-power
  parts. Their target for Sylow descent is a join of finite sets.
  The [diagonal-cover comparison](lens-diagonal-v38.md) treats the
  two-point boundary and gives a special case of Minowa's Problem 7.5.
  The [one-carry calculation](lens-one-carry-v38.md) isolates the
  remaining BP detection question for a family of higher inputs.
- For Milnor stages, [the subgroup argument](minowa-73-v36.md) gives a
  paper answer to Problem 7.3. The [BP strategy for Problem 7.6](lens-bp-roadmap-v36.md)
  is a separate proposal with a detection argument still to review.
  The logarithmic error sought there would not bound individual increments.
