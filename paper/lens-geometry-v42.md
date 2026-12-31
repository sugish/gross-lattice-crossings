# Which part of the unbounded jump argument is formal?

Write $T_p(m)=\mathrm{TC}(S^{2m+1}/C_p)$ in the reduced convention.
The [recurring profile](lens-geometry-v38.md) proves in Lean that for
each fixed odd prime there are infinitely many jumps of size **exactly**
$2p+2$. The proposed **unbounded** jumps at the same prime have a
[paper argument](lens-join-v41.md). Their Lean proof is conditional.
The condition is the existence of compatible representatives on a pair
of finite joins. No hypothesis about primes in arithmetic progressions
or analytic number theory enters this problem.

## The shortest formal target

Fix an odd prime $p$ and an integer $b\ge1$. Put
$$
 c=b(p-1),\qquad P=p^b,\qquad q=p^{2c+b},\qquad n=2P,\qquad
 w=2c-2,\qquad m=n+w+1 .
$$
Let $J=C_p^{*2q}$. The single predicate
[`Ready p b`](../lean/GrossCrossings/Directional/LensCofinal42.lean)
asks for a [`Family`](../lean/GrossCrossings/Directional/LensJoinRealize41.lean)
on $J^2$ with complex rank $P$. With this input, Lean proves
$$
 T_p(q-1)\le 2(2q-c)-1,\qquad T_p(q)=4q+1,\qquad
 T_p(q)-T_p(q-1)\ge 2b(p-1)+2 .
$$
The middle equality is [independent of the input](../lean/GrossCrossings/Directional/LensPowers32.lean).
Both values are finite. `LensCofinal42.unbounded_nat` only requires
$\forall J_0\ \exists b>J_0,\ \mathrm{Ready}(p,b)$. The construction
proposed on paper uses $b=1+p^2j$. Proving the implication for arbitrary
$b$ does **not** supply frames or families for arbitrary $b$.

The stronger goal [`OnFaces`](../lean/GrossCrossings/Directional/LensRestriction38.lean)
concerns every index $j$ of that particular progression. The formal
implications are
$$
 \mathrm{Families}(p)\Longrightarrow\mathrm{Charts}(p)
 \Longrightarrow\mathrm{OnFaces}(p)\Longrightarrow
 \text{unbounded jumps at }p .
$$
[`families_iff`](../lean/GrossCrossings/Directional/LensJoinAudit41.lean)
removes the frame premise from the statement of `Families` by supplying
the [existing block frame](../lean/GrossCrossings/Directional/LensSkeleton36.lean).
See [`realize` and `onFaces`](../lean/GrossCrossings/Directional/LensJoinRealize41.lean)
and [the passage from charts to the face calculation](../lean/GrossCrossings/Directional/LensRealize40.lean).
The weaker cofinal condition suffices for the jump theorem alone.

## What the new constructions prove

| Step | Lean coverage |
|---|---|
| Addition on the large target | [Borsuk addition](../lean/GrossCrossings/Directional/LensBorsuk39.lean) on the actual components of equivariant sections over a closed invariant subset of $S(q)^2$, in the rank range used here. |
| Products from local representatives | [Local smash](../lean/GrossCrossings/Directional/LensLocalSmash40.lean), [independence of choices](../lean/GrossCrossings/Directional/LensAgreement40.lean), [support and poles](../lean/GrossCrossings/Directional/LensFaceProduct40.lean). These take local data as inputs. |
| From the sphere to the join | [Two-color weights](../lean/GrossCrossings/Directional/LensSpherical41.lean). Odd order excludes simultaneous ties for nonzero coordinates. Vanishing coordinates drop their two colors. |
| All face products at once | [Equal cuts](../lean/GrossCrossings/Directional/LensDiagonal41.lean) and [the face budget](../lean/GrossCrossings/Directional/LensFaceBudget41.lean) give both strict one-sided bounds and the total dimension bound on the prescribed union. |
| Symmetry | [Adjacent exchanges](../lean/GrossCrossings/Directional/LensAdjacentDim41.lean), [all permutations](../lean/GrossCrossings/Directional/LensRouteAll41.lean), [two clocks](../lean/GrossCrossings/Directional/LensTwoRoute41.lean) and [permutation cylinders](../lean/GrossCrossings/Directional/LensFaceRoutes41.lean) spend at most one extra dimension in total. [`swaps`](../lean/GrossCrossings/Directional/LensJoinSwap41.lean) applies them to any one model. |
| Frames | [A complex linear frame on the high band](../lean/GrossCrossings/Directional/LensJoinBand41.lean), [norm-preserving radial charts](../lean/GrossCrossings/Directional/LensRadialFrame42.lean) and [transport across the lower skeleton](../lean/GrossCrossings/Directional/LensFramed42.lean). The same transformation works for all individual representatives, preserving the exact set where each is south. |
| A global path from north | [`pole`](../lean/GrossCrossings/Directional/LensJoinPole41.lean) works for every positive cyclic order and rank. Its endpoint is south on an open neighborhood of the skeleton of height at most $2P-1$. The more flexible `compactify` accepts a specified equivariant vector nonzero on that skeleton. |
| Extending a prescribed homotopy | [Invariant extension](../lean/GrossCrossings/Directional/LensHomotopy42.lean), [one factor](../lean/GrossCrossings/Directional/LensFactorRaise42.lean), and [two factors](../lean/GrossCrossings/Directional/LensJoinRaise42.lean). The last result is an equivalence, relative to the lower skeleton. |

In the frame step, a linear isomorphism $T$ gives
$R_T(v)=\|v\|Tv/\|Tv\|$ away from zero, extended by zero. Its inverse
is $R_{T^{-1}}$. This map need not be linear. In the
[local comparison](lens-primary-v40.md), use the matrix $M(x)$ of the
original complex linear comparison. With radial frames the two
expressions $Z(x)$ and $M(x)f_I(x)$ are on the same positive ray
where they are nonzero. First interpolate along this ray, then use
the matrix homotopy. Boundary nonvanishing during interpolation is
uniform by compactness. This comparison is a paper argument.

For the extension step, the target is an ordinary sphere with **trivial**
group action. Extend the initial map and the prescribed homotopy as
vectors by Tietze extension and finite averaging. Project the zero set
along the compact time interval. Choose an invariant clock equal to
zero on that projection and one on the specified closed subspace.
Evaluate at the rescaled time and normalize. Hence, at $s=2P-2$,
$r=2P$, `raise_iff` reduces the search for a representative south
through height $r$ to a nullhomotopy on that sublevel relative to
height $s$. This proves the extension part even when the initial
extension as vectors has zeros.

## What still requires proof in Lean

The [model](../lean/GrossCrossings/Directional/LensJoinModel41.lean)
uses integral labels $(a,b',e)$ for $aX+b'Y+eE$. The label of the
distinguished section is $(1,1,1)$. One coherent family must satisfy
all the following requirements.

1. Produce the [relative paths and wedge representatives](../lean/GrossCrossings/Directional/LensJoinPaths41.lean)
   for equal labels and for addition, with control at the two lower
   thresholds. The large-target addition theorem alone does not supply
   this small-rank input. See the [reflection argument](lens-reflection-v40.md).
2. Prove the [single-factor transfer](lens-transfer-v40.md) at every
   required height. In particular $kp^i X$ needs support of first
   dimension at least $2P+i$, for all integers $k$ and $0\le i\le w+1$.
   A prescribed relative nullhomotopy can now be extended. Its existence
   from orbit separation still needs a proof.
3. Establish the [primary comparison](lens-primary-v40.md) for the
   **same** section used for [the path from north](../lean/GrossCrossings/Directional/LensJoinNorth41.lean).
   This includes finite general position, the comparison near the zeros
   and cancellation of the mixed terms. A path from north with the
   correct endpoint support alone does not identify its additive label.
   [`Available.extra`](../lean/GrossCrossings/Directional/LensJoinSupport41.lean)
   shows why the exact layer of height $2P$ is decisive.

The ring of residues in [the formal calculation](../lean/GrossCrossings/Directional/LensFormal40.lean)
keeps track of divisibility. It supplies no geometric support witnesses.
A standard-axiom audit checks a theorem **with its hypotheses**.

## Parallel questions

* [First shifts and their mean](lens-shift-v42.md) gives a formal
  arithmetic classification, including the exact tail counts. The
  [Sylow formula for sequential complexity](lens-sylow-sequential-v37.md)
  is a paper argument. [`sylow_max`](../lean/GrossCrossings/Directional/LensSylow39.lean)
  assumes the coefficient bound, the comparison with the cover, and
  detection on the primary parts.
* [Milnor stages](lens-minowa-v39.md) gives a paper argument for the
  inverse counting limit $1/r$ and a uniform bound. The
  [formal implication](../lean/GrossCrossings/Directional/LensBPTest42.lean)
  assumes the BP detection inequality (3) and dimension bounds.
  The inverse counting argument uses no monotonicity.

## Reproduction

In Bash at the root of this branch, with the toolchain and Mathlib
dependencies available, run

```bash
node paper/check-lens-sylow-v39.mjs 4096
node paper/check-lens-tails-v42.mjs
node paper/check-lens-minowa-v39.mjs
cd lean
for v in 39 40 41 42
do
  lake build "GrossCrossings.Directional.LensAudit$v" || exit 1
  lake env lean -DwarningAsError=true "GrossCrossings/Directional/LensAudit$v.lean" || exit 1
done
lake env leanchecker -v GrossCrossings.Directional
```

The scripts independently exercise arithmetic. They do not measure
topological complexity. The four audits check respectively 263, 543,
461 and 109 theorem declarations in 22, 41, 38 and 23 modules,
including generated declarations. They allow only `propext`,
`Classical.choice` and `Quot.sound`. The kernel replay covers compiled
modules on the active search path. Its count also includes earlier work.
