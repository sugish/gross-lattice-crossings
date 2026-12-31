# What the lens-space proofs check

Read the [main note](lens-jumps-v31.md) for the mathematical argument and
[the prime-power extension](lens-prime-power-v31.md) for powers of one prime.
For arbitrary odd orders see [the mixed-base proof](lens-odd-v31.md).
The [literature guide](lens-literature-v31.md) separates the earlier bounds
from the arguments about their consecutive differences.
In every formula $T_N(m)$ means reduced topological complexity of the
scalar quotient of the unit sphere in $\mathbb C^{m+1}$ by the $N$th roots
of unity. In Lean this is `LensProfile31.T N m`. See the
[orbit space](../lean/GrossCrossings/Directional/LensSphere31.lean),
[definition of TC and path-space comparison](../lean/GrossCrossings/Directional/LensTC30.lean)
and [index convention](../lean/GrossCrossings/Directional/LensProfile31.lean).
The namespace prefix is `GrossCrossings.Directional`. The assumption
`[NeZero p]` is supplied by primality.

## Main statements

For the next stages see [recurring exact values and the geometric reduction](lens-geometry-v38.md).
These include an unconditional block formula and a separate conditional
unboundedness theorem. The new verification commands are in
[the extended replay](lens-geometry-v38.md#replay).

Here $p$ is an odd prime, $e\ge1$ and $a\ge0$.

| Statement | Lean endpoint | Inputs beyond the stated integers |
|---|---|---|
| $T_p(m)=\min(4m+1,2p-1)$ for $0\le m<p$ | [`first_block`](../lean/GrossCrossings/Directional/LensInterval33.lean) | None |
| $T_p(p-2)=T_p(p-1)$ and $T_p(p)=T_p(p-1)+2p+2$ | [`adjacent_equal`, `not_strict`, `next_jump`](../lean/GrossCrossings/Directional/LensInterval33.lean) | None |
| $T_p(m)=4m+1$ if $p\nmid\binom{2m}{m}$ | [`exact_of_binomial`](../lean/GrossCrossings/Directional/LensPowers32.lean) | None |
| $T_{p^e}(p^a)=4p^a+1$ | [`at_power`](../lean/GrossCrossings/Directional/LensOrder33.lean) | None |
| $T_p(p^a)-T_p(p^a-1)\ge 2(p-1)\lfloor a/2\rfloor+4$ for $a\ge1$ | [`gap`, `unbounded`](../lean/GrossCrossings/Directional/LensPowers32.lean) | [`LensData31.Layers p`](../lean/GrossCrossings/Directional/LensData31.lean) |
| Arbitrarily late, arbitrarily large jumps, without using transfer | [`LensSparse33.unbounded`](../lean/GrossCrossings/Directional/LensSparse33.lean) | `LensSparse33.Layers p` |
| Arbitrarily late, arbitrarily large jumps at order $p^e$ | [`LensFixed33.unbounded`](../lean/GrossCrossings/Directional/LensFixed33.lean) | `LensFixed33.Layers p e u` with $p^u\ge e$ |
| Unbounded jumps at every odd order $N>1$ | [`LensMixed34.unbounded`](../lean/GrossCrossings/Directional/LensMixed34.lean) | `LensMixed34.Models N` |
| Jump at least $2C+2$ from an early high digit and enough late carries at each smaller prime | [`LensWindow35.gap`](../lean/GrossCrossings/Directional/LensWindow35.lean) | `Geometry`, the digit windows, divisibility and a carry-free prime |

The last five rows are **conditional implications in Lean**. The
geometric inputs are argued on paper. They are parameters of the
theorems and remain visible even if `#print axioms` reports only standard
axioms. The joint prime statement is [`flat_and_unbounded`](../lean/GrossCrossings/Directional/LensInterval33.lean).
Finiteness of the value before a jump is checked when passing to the
strict inequality in the extended natural numbers. For every cutoff $N$
and threshold $M$ the prime conclusion supplies $p^a>N$ and
$T(p^a-1)+M<T(p^a)$.

## How the formal proof works

### A direct lower bound

[Farber–Grant, Theorem 11](https://arxiv.org/pdf/0706.2497#page=7)
uses two parameters. We prove the equal-parameter case directly. For
odd order $N$ and $k\le m$, if $N\nmid\binom{2k}{k}$, the quotient
requires at least $4k+2$ open planning domains.

Pull the paths upstairs and [label](../lean/GrossCrossings/Directional/LensLabels32.lean)
their endpoints by residues. Restrict to the two smaller spheres in
$\mathbb C^{k+1}$. The first generator shifts a label by $1$, the second
by $-1$. A putative cover by $4k+1$ domains gives invariant colors and a
uniform scale on which like colors have equal labels. On a nonempty list
let $\ell$ take the label at the first occurrence of the least color.

Write $\delta$ for the alternating deletion coboundary, and
$c(x,y)=[\bar y<\bar x]$ for least nonnegative representatives.
For an invariant cocycle $b$ put
$$
U(s)=\ell(s)b(s),\qquad
W(s)=\delta\big(t\mapsto c(\ell(s),\ell(t))b(t)\big)(s),\qquad
O(b)=\delta U,\quad E(b)=\delta W .
$$
Here $E$ is a cochain operation, unrelated to the Euler error term.
For either signed generator the orbit sum of $c(x,y)$ equals $y-x$
modulo $N$. A simultaneous shift changes $c$ by a difference of two
one-variable functions. Consequently $O,E$ preserve invariance and
the orbit sums of $U,W$ are $0,O(b)$, respectively. The first equality
uses oddness. See [the carry](../lean/GrossCrossings/Directional/LensCarry32.lean)
and [the cochains](../lean/GrossCrossings/Directional/LensFlag32.lean).

On small lists, $O$ and $E$ raise the minimum possible number of
colors by one and two. In the borderline case all contributing faces
retain the same color set, hence the same selected label, and the
cocycle identity applies. Thus [`vanish`](../lean/GrossCrossings/Directional/LensVanish32.lean)
kills $O(E^{2k}(1))$ on every small list of length $4k+2$.

The [product of sphere carriers](../lean/GrossCrossings/Directional/LensRectangle32.lean)
gives a rectangle of chains at the prescribed scale. In each factor the
boundary alternates between a generator difference and an orbit sum.
On even bidegrees the evaluation satisfies
$A_{i,j}=A_{i-1,j}-A_{i,j-1}$, with $A_{0,0}=1$ and missing terms zero.
The final horizontal odd step leaves the value unchanged. The
[evaluation](../lean/GrossCrossings/Directional/LensEvaluation32.lean)
on the top chain of bidegree $(2k+1,2k)$ is therefore
$(-1)^k\binom{2k}{k}$. Multiplication by the sign is invertible even
for composite $N$. This contradicts vanishing. See
[`farber_grant_cyclic`](../lean/GrossCrossings/Directional/LensLower32.lean).

### A frame without topological K-theory

For a list of weights $a$ write $M(a)=\sum_i X^{a_i}$. A polynomial
is [realized](../lean/GrossCrossings/Directional/LensRep33.lean)
if it is $M(b)-M(a)$ for two lists with a continuously varying linear
isomorphism on the sphere intertwining the two scalar actions.
Direct sum, inverse and simultaneous weight shift make such polynomials
[an ideal](../lean/GrossCrossings/Directional/LensIdealRel33.lean).

The period gives $X^p-1$. To realize $(X-1)^p$ start with one coordinate
on the source and none on the target. For each sphere coordinate $z$,
replace a pair of opposite maps $U,V$ by
$$
\begin{pmatrix}U&\bar z I\\ zI&-V\end{pmatrix},\qquad
\begin{pmatrix}V&\bar z I\\ zI&-U\end{pmatrix}.
$$
Each [step](../lean/GrossCrossings/Directional/LensClifford33.lean)
adds $|z|^2$ to the scalar composite and multiplies the difference
by $1-X$. The [final composite](../lean/GrossCrossings/Directional/LensKoszul33.lean)
is the identity. An [integral polynomial identity](../lean/GrossCrossings/Directional/LensIdeal33.lean)
then realizes $p(X-1)$. Reindex by [matching weight multiplicities](../lean/GrossCrossings/Directional/LensMark33.lean).
A common sum of characters remains on both sides.

[Embed](../lean/GrossCrossings/Directional/LensSplit33.lean) each common
character of weight $r$ by $v\mapsto(\bar x_j^r v)_j$ into trivial
coordinates. Extend by the identity on the [complement](../lean/GrossCrossings/Directional/LensComplement33.lean).
To remove one extra coordinate, normalize the inverse image of the last
standard vector, align it by an invariant family of linear isomorphisms
and [drop the final row and column](../lean/GrossCrossings/Directional/LensCancel32.lean).
Iteration produces a genuine rank-$p$ frame. This proves the existence
used in the first block directly. The stable orientation of arbitrary
blocks over classifying spaces in the jump argument is a separate step.

### From sphere maps to planners

When the target sphere has larger complex dimension, the antidiagonal
map is invariant. [Contract it](../lean/GrossCrossings/Directional/LensNull31.lean)
by smooth approximation, finite averaging and avoidance of a direction.
Transport along a subdivision by rank-one maps. The resulting adjusted
tag has prescribed antipodal value and still transforms by the difference
character. The [two charts per coordinate](../lean/GrossCrossings/Directional/LensPlan31.lean)
select compatible lifts. Normalized line segments project to planners.
See [`from_difference_odd`](../lean/GrossCrossings/Directional/LensDiffPlan31.lean).

For the universal ceiling, evaluate two polynomials of degree at most
$m$ at $2m+1$ distinct arguments. At some argument both values are
nonzero. The conjugate of the first value times the second gives each
coordinate of a [difference tag](../lean/GrossCrossings/Directional/LensSampleMap31.lean).
The [circle](../lean/GrossCrossings/Directional/LensCircle31.lean)
has its own rank-one frame. In the first block the frame itself gives
the prescribed antipodal value, including when dimensions agree.

## Boundary of the jump and rectangle formalizations

* The [linear filtration](../lean/GrossCrossings/Directional/LensWeak31.lean)
  and [transfer calculation](../lean/GrossCrossings/Directional/LensVanish31.lean)
  prove the indicated Euler powers vanish in a ring with the displayed
  filtration data. The [prime-power variant](../lean/GrossCrossings/Directional/LensVanishPower33.lean)
  groups carries into blocks of $e$. To obtain a closed Lean theorem one
  must construct the rings, filtration, pure classes and error control
  from geometry, and prove `section_of_vanishing` for those classes.
  This includes stable detection and passage to an actual sphere section.
  The route in [`LensSparse33`](../lean/GrossCrossings/Directional/LensSparse33.lean)
  avoids transfer altogether and needs only one layer for each positive
  block index.
* The [peak estimate](../lean/GrossCrossings/Directional/LensPeak31.lean)
  is proved for sequences satisfying the stated comparisons. The application
  of monotonicity and Minowa's shifted estimate to actual TC is on paper.
  [Repeated truncation](lens-iteration-v31.md) and the
  [logarithmic loss](lens-log-v31.md) have formal arithmetic components
  including [`step`](../lean/GrossCrossings/Directional/LensStep31.lean)
  and [`tree`](../lean/GrossCrossings/Directional/LensTree31.lean).
  The coherent orientations and transfer lifts are proved on paper.
* For [rectangles](lens-rectangle-v31.md) the
  [denominator maximum](../lean/GrossCrossings/Directional/LensSeriesMax31.lean),
  [coefficient comparison](../lean/GrossCrossings/Directional/LensRect31.lean)
  and [endpoint arithmetic](../lean/GrossCrossings/Directional/LensClass31.lean)
  are formal. The supplied comparison assumes the order identification
  and a unit. The general equivariant Thom and Adams argument, the
  identification of the order with that of the actual line and the
  general bundle construction remain on paper.

## Odd orders with several prime factors

[The multiple lemma](../lean/GrossCrossings/Directional/LensMultiple34.lean)
constructs a multiple of any prescribed positive integer with no carry
on doubling in one odd prime base. [Block vanishing](../lean/GrossCrossings/Directional/LensMulti34.lean)
and [descent](../lean/GrossCrossings/Directional/LensCovers34.lean) combine
in `LensMixed34.unbounded`. The model still requires filtered
cohomology and the geometric passage through local Euler classes,
transfer and a section. In the quantitative version the
[early remainder](../lean/GrossCrossings/Directional/LensRemainder35.lean),
[late carries](../lean/GrossCrossings/Directional/LensHigh35.lean) and
[Euler power](../lean/GrossCrossings/Directional/LensLate35.lean) are
assembled in `LensWindow35.gap`. The entropy count producing the windows
and the comparison via diagonal TC are proved on paper only.

## Replay

Run in Bash in a fresh checkout with the pinned Lean toolchain.

```bash
cd lean
mapfile -t modules < <(awk '$1 == "import" && $2 ~ /^Mathlib\./ {print $2}' GrossCrossings/Directional/Lens*.lean | sort -u)
lake exe cache get "${modules[@]}"
lake build GrossCrossings.Directional.LensAudit31 GrossCrossings.Directional.LensAudit32 GrossCrossings.Directional.LensAudit33 GrossCrossings.Directional.LensAudit34 GrossCrossings.Directional.LensAudit35
for v in 31 32 33 34 35
do
  lake env lean -DwarningAsError=true "GrossCrossings/Directional/LensAudit$v.lean" || exit 1
done
lake env lean -DwarningAsError=true ../paper/LensExample15.lean
```

The standalone [order-15 example](LensExample15.lean) is the final command.
It is outside the audited module count. See [the worked case](lens-odd-v31.md#3-blocks-with-a-remainder)
for its hypotheses.

The audits [31](../lean/GrossCrossings/Directional/LensAudit31.lean),
[32](../lean/GrossCrossings/Directional/LensAudit32.lean),
[33](../lean/GrossCrossings/Directional/LensAudit33.lean),
[34](../lean/GrossCrossings/Directional/LensAudit34.lean) and
[35](../lean/GrossCrossings/Directional/LensAudit35.lean)
inspect 51, 27, 19, 6 and 6 proof modules respectively. They reject any new
axiom declaration and any theorem with transitive axiom dependencies
outside `propext`, `Classical.choice` and `Quot.sound`. The counters
include generated declarations. They do not count distinct mathematical
results. The standard repository build also imports the subsequent audits.
For the local kernel replay use `lake env leanchecker -v GrossCrossings.Directional`
after building the five audits. The original replay used the toolchain's
`leanchecker` on the compiled modules with their import path set explicitly.
