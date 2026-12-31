# Pulling finite join data back to the residual faces

**Paper construction for review, v41.** We give the geometric data in
[`LensRealize40.Charts`](../lean/GrossCrossings/Directional/LensRealize40.lean)
for odd primes. This is a mathematical verification of the hypotheses
in that file. It does not supply a Lean term proving them. We use the
[transfer](lens-transfer-v40.md), [primary comparison](lens-primary-v40.md)
and [ordered cuts and local frames](lens-local-v37.md) on a join of
finite sets. The sphere enters through a single equivariant map to
that join.

## 1. Parameters and the domain

Let $G=C_p\subset S^1$ for an odd prime $p$, and let $S(h)$ denote
the unit sphere in $\mathbb C^h$. For any $j\ge0$ take
$$
\begin{gathered}
 b=1+p^2j,\qquad C=b(p-1),\qquad P=p^b,\qquad
 d=2C,\quad Q=p^d,\quad q=PQ,\quad t=2Q-1,\\
 R=P-C,\qquad n=2P,\qquad w=2C-2,\qquad m=n+w+1 .
\end{gathered}
$$
Assume the supplied scalar frame on $S(C+1)$, a continuous family
$\rho(z)\in GL_P(\mathbb C)$ with $\rho(uz)=u\rho(z)$ for $u\in G$.
Here $C+1$ is [`size p j`](../lean/GrossCrossings/Directional/LensSkeleton36.lean).
We may orthonormalize its columns continuously since Gram–Schmidt
commutes with simultaneous unit scalar multiplication. The
[formal band theorem](../lean/GrossCrossings/Directional/LensJoinBand41.lean)
provides a complex linear frame. Gram–Schmidt here is a paper argument.
The [formal radial construction](../lean/GrossCrossings/Directional/LensRadialFrame42.lean)
gives an alternative norm-preserving homeomorphism of each fiber.
The [proof guide](lens-geometry-v42.md) explains the extra positive-ray
interpolation for the local comparison when using that alternative.

We have $C\ge2$, $P\ge1+C$ by the binomial theorem, $1\le R<P<q$,
$n\ge6$, $m\le2n-3<2q$ and $w\le d$. Also
$$
 Qn=2q,\qquad tP=2q-P>q,\qquad
 tn+w=4q-2-2R,\qquad tP+R=2q-C\ge q+2 .
$$
The last inequality follows from $q\ge2P\ge2C+2$.
Write $F_i\subset S(q)$ for the face on which the first $i$ complex
coordinates vanish. The common domain is
$$
 Z_R=\bigcup_{i=0}^R F_i\times F_{R-i}\subset S(q)^2 .
$$
This is a closed $G^2$-invariant set. It is the zero set of the first
$R$ convolution coefficients of $\bar x$ and $y$, since the first
nonzero coefficient occurs at the sum of the first nonzero indices,
starting at zero. See [the residual region](../lean/GrossCrossings/Directional/LensZero38.lean).

## 2. Two colors per coordinate

Let $J=G^{*2q}$ with $2q$ ordered colors $(i,\mathrm{Re})$ and
$(i,\mathrm{Im})$, one pair for each coordinate. A point of $J$ is a
nonnegative array of total mass one indexed by colors and $a\in G$,
with at most one positive entry in each color. The action multiplies
labels $a$ on the left. For $z\in\mathbb C$, $a\in G$, and
$\epsilon=\mathrm{Re}$ or $\mathrm{Im}$ put
$$
 D_{\epsilon,a}(z)=
 \left[\epsilon(a^{-1}z)-
   \max_{b\in G,\ b\ne a}\epsilon(b^{-1}z)\right]_+ .
$$
The functions are continuous. In each color only a strict winner has
positive weight. All weights vanish at zero. If $z\ne0$ and neither
color has a strict winner, take distinct tying labels $a,b$ for the
real part and $c,e$ for the imaginary part. Since $\bar a=a^{-1}$,
the two equalities imply respectively
$$
 z/\bar z=ab,\qquad z/\bar z=-ce .
$$
For example the first equality follows by cancelling $b-a$ from
$(a^{-1}-b^{-1})z+(a-b)\bar z=0$. The imaginary equation has the
opposite sign on its conjugate term. The two identities would give
$-1\in G$, impossible for odd $p$.

For $x\in S(q)$ divide all $D_{\epsilon,a}(x_i)$ by their common
total sum over $i,\epsilon,a$. This sum is positive and invariant,
and $D_{\epsilon,ua}(uz)=D_{\epsilon,a}(z)$. Hence we obtain a
continuous equivariant map $\eta:S(q)\to J$. The first $2i$ colors
are absent on $F_i$, so the smallest face supporting $\eta(x)$ for
$x\in F_i$ has dimension at most $2(q-i)-1$. In particular
$$
 (\eta\times\eta)(Z_R)\subset (J\times J)^{(tn+w)}
$$
for the product cell structure. This follows from the support bound
on each face product, without an assumption about the behavior of
skeleta under arbitrary continuous maps.

## 3. Scalar representatives on the quotient

Put $L=J/G$ and $X=L\times L$. Here $L$ denotes the finite join
quotient. Each simplex has at most one vertex of any color.
A nonidentity translate has disjoint vertex set, and distinct
vertices in a simplex belong to distinct orbits. Thus the orbit
cells have embedded closed disks. Give $X$ the product structure.
For $B=L,X$ write
$$
 Y_B=B^{(m)},\qquad A_B=B^{(n-2)},\qquad
 \mathcal A_B=[Y_B/A_B,S^n]_* .
$$
The basepoint of $S^n$ is south, the point at infinity of
$\mathbb C^P$. North corresponds to zero. We use ordinary Borsuk
addition, natural for maps of pairs. The dimension bound
$m\le2n-2$ permits the relative wedge description and its homotopy
uniqueness by [v36, Lemma 2](lens-cellular-v36.md) or
[the transfer note, §4](lens-transfer-v40.md). In particular
representatives fixed at south on any specified subcomplex can be
added with that same constraint. Inverses are given by postcomposition
with a pointed reflection.

Here are the geometric inputs on this quotient.

1. **Frames.** Use the characters $u^{-1}$, $v$ on the two copies
   and $\chi(u,v)=u^{-1}v$ on the product. On the lifted barycentric
   subdivision of $Y_B$, give every face barycenter of rank
   $n-1,\ldots,m$ a phase in $G$, choosing values on orbit
   representatives and extending by the character. Put each phase
   in complex coordinate $\lfloor(\mathrm{rank}-(n-1))/2\rfloor$
   starting at zero, set the lower ranks to zero and interpolate.
   The $m-n+2=2C+1$ ranks fit in $C+1$ coordinates. Over
   $Y_B\setminus A_B$ a chain has a positive contribution, and at
   most two contributions to any one coordinate. Odd order excludes
   cancellation. Normalize and compose with $\rho$. This gives
   unitary frames for the $P$ copies of the respective lines. Fix
   these frames once.
2. **Transfer.** For either single-factor class with a representative
   south on $L^{(n-1)}$, its $p^s$ multiple has a representative
   south on $L^{(n+s-1)}$ for $0\le s\le w+1$.
   The proof of [the transfer note](lens-transfer-v40.md) applies
   with a color in place of a polygon. In each step $n\le k\le m-1$
   every face in the lifted $k$-skeleton uses at most $k+1<2q$
   colors. Move its barycenter to the preferred vertex of an
   unused color, in decreasing order of face size. During the move
   for $H_i$ in a chain $H_1\subsetneq\cdots\subsetneq H_l$, the
   support has at most $|H_i|+l-i+1\le |H_l|+1$ vertices, all
   compatible. Contraction within the preferred simplex has the
   same bound. Thus the contraction raises dimension by at most one,
   enough to keep $A_L$ at south under the original map. The two
   lifted faces used for the perturbation are disjoint under a
   nonidentity translation, and $k+2\le m+1<2n$. The separated
   orbit fold and homotopy extension therefore give each step.
3. **Primary comparison.** Write $X_1,X_2\in\mathcal A_X$ for
   the two projected classes and $Z_0$ for the product-character
   class from [the primary note](lens-primary-v40.md). In its
   construction use independent values on vertex orbits of $J$,
   one orbit per color. The distinct colors in each face give the
   same general position conditions. The zero sets for the
   coordinate products split on $X^{(n)}$ into disjoint isolated
   sets indexed by subsets of the $P$ entries. The comparison of
   frames on each small ball is complex linear and the exchange of
   entries avoids finitely many points on $A_X$ as there. The
   one-factor transfer for a mixed subset still has disjoint
   first-coordinate translates and parameter dimension at most
   $n+3<2n$. Thus all mixed contributions cancel in groups with
   multiplicities $\binom Ps$ for $0<s<P$. In particular
   $E_0=Z_0-X_1-X_2$ has a representative south on $X^{(n)}$.
   The chosen representative of $Z_0$ comes from a compactified
   section on all of $X$ homotopic to the zero section. These
   arguments use no identification of the cover $J$ with a sphere.

Use the additive label map
$$
 \alpha:\mathbb Z^3\longrightarrow\mathcal A_X,\qquad
 (a,b',c)\longmapsto a X_1+b' X_2+c E_0 .
$$
Every label admits a representative south on $X^{(n-1)}$ by
relative addition. For these choices $(1,1,1)$ maps to $Z_0$.
The labels need not classify homotopy classes.

## 4. Cuts and dimension bounds

For a point of $J$, lay the positive vertex masses consecutively
on $[0,1]$ in color order. In each of the $t$ consecutive equal
subintervals take $t$ times the intersection length with each
vertex interval. This gives $t$ points of $J$. The formula is
continuous on each closed simplex, agrees when a mass vanishes
and is equivariant since the ordering uses only colors. Apply the
cut to both factors and pair corresponding outputs. Denote the
resulting equivariant maps on $J^2$ by $D_i:J^2\to J^2$,
$1\le i\le t$. Use the same maps on the entire residual set by
precomposition,
$$
 y_i(z)=D_i((\eta\times\eta)(z)),\qquad z\in Z_R .
$$
Let $(l_i(z),r_i(z))$ be the two supporting face dimensions of
$y_i(z)$, and put $\delta_i=l_i+r_i$. Their sublevels are closed
because the skeleta are finite unions of closed cells. Dimensions
are invariant under $G^2$.

With $h$ positive masses the cuts give at most $h+t-1$ positive
pieces. Subtracting one per output bounds the sum of supporting
dimensions by $h-1$. Thus for $z\in F_a\times F_{R-a}$,
$$
 \sum_i l_i\le2(q-a)-1<Qn,\qquad
 \sum_i r_i\le2(q-R+a)-1<Qn,\qquad
 \sum_i\delta_i\le tn+w .
$$
These supply both the `small` and `budget` fields. No continuous
choice of $a$ is needed.

There is also an equivariant homotopy of the outputs to any permuted
list, with dimension sum at most $tn+w+1$. For an exchange of adjacent
intervals, divide their combined interval into successive lengths
$\theta,1/t,1/t-\theta$ with $\theta$ decreasing from $1/t$ to zero.
Give the outer pieces to the first output and the middle piece to
the second. There is at most one extra cut. Apply this operation to
the first coordinates and then to the second, so the extra cost is
paid only once at a time. This is the exchange of
[v37, §1](lens-local-v37.md) in color order.

To specify the order of composition, let $\pi(i)$ be the interval
position currently assigned to slot $i$, initially $i$. For an
adjacent transposition $\iota=(a\quad a+1)$ of positions, move slots
$\pi^{-1}(a)$ and $\pi^{-1}(a+1)$ by the preceding formula, in that
order as the first and second outputs. After both coordinates have
moved, the assignment is $\iota\circ\pi$. Thus a factorization
$\sigma=\iota_h\circ\cdots\circ\iota_1$ gives a path, in chronological
order $\iota_1,\ldots,\iota_h$, from $y_i$ to $y_{\sigma(i)}$ in
slot $i$. The scalar representative attached to that slot stays fixed.
Sublevels remain closed on the whole cylinder since the concatenated
output maps are continuous there.

## 5. Verification of the chart

We spell out the input to
[`LensRecipes40.Chart`](../lean/GrossCrossings/Directional/LensRecipes40.lean)
and [`LensRealize40.Local`](../lean/GrossCrossings/Directional/LensRealize40.lean).
The rank per slot is $P$, the dimension threshold is $n$ and
the cutoff is $m=n+w+1$. For slot $i$ and label $v\in\mathbb Z^3$,
take any representative $f$ of $\alpha(v)$ on $Y_X$, south on
$X^{(n-1)}$. Write it in round coordinates $(f_h,f_z)$.
On $\delta_i\le m$ evaluate $f$ at the orbit of $y_i(z)$ and use
the **same product-character frame** $U$ for every label:
$$
 \big(U(y_i(z))f_h([y_i(z)]),\, f_z([y_i(z)])\big)
 \quad\text{if }\delta_i\ge n-1 .
$$
Use south on $\delta_i\le n-2$ and, as an arbitrary convention,
outside the cutoff. Let `rep` consist of all maps obtained this way.
Values on the sublevel are continuous, including at the lower
skeleton, because unitarity preserves the norm of the horizontal
part tending to zero there. They are sphere-valued, south for
$\delta_i<n$, and transform on the horizontal part by $\chi$.
The frame is evaluated on the actual lifted join point, so no choice
of lifts or path transport on the sphere is involved.

* **Paths.** Two such representatives of one label have scalar
  maps homotopic relative to $A_X$. Evaluating the homotopy by the
  same rule on $\delta_i\le m$ gives
  [`Moves`](../lean/GrossCrossings/Directional/LensOneSlot40.lean).
  During the path south is required for $\delta_i<n-1$. This is
  exactly the fixed skeleton $A_X$. With one such moving slot the
  other thresholds remain $n$, so the dimension bound $tn+w$
  allows cutoff $m$ in every slot.
* **Wedges.** Compress the two scalar maps into the wedge relative
  to $X^{(n-1)}$ and take their fold for the sum. Evaluation preserves
  south. At least one value is south at each point of the sublevel.
  In round coordinates the fold of the two evaluated values $u,v$
  is then literally $u+v+(0,1)$.
* **Swaps.** For labels $v_i$ choose one scalar representative $a_i$
  per occurrence. Write $\mathrm{Ev}$ for the framed evaluation above.
  For a permutation $\sigma$ take $f_i=\mathrm{Ev}(a_{\sigma(i)},y_i)$
  and $g_i=\mathrm{Ev}(a_i,y_i)$. Start at $f_i$ and move the outputs
  by §4, retaining $a_{\sigma(i)}$ in slot $i$.
  This gives the [local cylinder witness](../lean/GrossCrossings/Directional/LensLocalSym40.lean)
  with all thresholds $n$. Indeed $\sum_i\delta_i+n\le tn+m$
  on the cylinder. At the terminal end the dimension is
  $\delta_{\sigma(i)}$ and the value on that sublevel is
  $\mathrm{Ev}(a_{\sigma(i)},y_{\sigma(i)})=g_{\sigma(i)}$.
  This is precisely the action on blocks in
  [`perm_flat`](../lean/GrossCrossings/Directional/LensFlatten40.lean).
  If any slot exceeds the cutoff, the product is south on both
  sides of the endpoint comparison.
* **North.** Use the distinguished $Z_0$ representative for every
  copy of $(1,1,1)$. The explicit extension below supplies
  [`ExtendsNorth`](../lean/GrossCrossings/Directional/LensFaceProduct40.lean).

### The extension from north

Let $c:J^2\to\mathbb C^P$ be the lifted vector of coordinate products
from the primary comparison. It transforms by $\chi$ and is nonzero
over $X^{(n-1)}$. Choose the regularizing function
$h:X\to[0,\infty)$ used for $Z_0$ to be continuous, zero on a
neighborhood of $X^{(n-1)}$, and positive at every orbit of a zero
of $c$. For example set
$$
 h(x)=\max\{0,\operatorname{dist}(x,X^{(n-1)})-\varepsilon\}
$$
in a compatible metric, with $\varepsilon>0$ sufficiently small.
Such a choice exists by compactness and disjointness of the two
closed sets. Put $D_\tau(y)=1-\tau+\tau h([y])$ for $0\le\tau\le1$.
In the compactified fiber the path is $\tau c(y)/D_\tau(y)$.
Substituting this vector into the round coordinate formula
$v\mapsto (2v,1-\|v\|^2)/(1+\|v\|^2)$ and clearing denominators gives
$$
 H_\tau(y)=
 \frac{\big(2D_\tau(y)\tau c(y),\,
       D_\tau(y)^2-\tau^2\|c(y)\|^2\big)}
      {D_\tau(y)^2+\tau^2\|c(y)\|^2}.
$$
The denominator is positive since $D_\tau(y)=0$ forces $\tau=1$
and $c(y)\ne0$. The formula then gives south, so it also covers the
point at infinity. This is a continuous equivariant unit homotopy
on all of $J^2$ starting at north.

The [formal construction](../lean/GrossCrossings/Directional/LensJoinPole41.lean)
also permits $h=\max(0,\varepsilon-\|c\|)$ for $\varepsilon$ smaller
than the minimum norm on the lower skeleton. For the comparison one must
use the same product vector and cutoff throughout. The existence of
some path from north with the stated support alone does not determine
its label in the primary comparison.

For each slot put $s_i(z)=H_1(y_i(z))$ on all of $Z_R$. The path
$H_\tau\circ y_i$ shows that $s_i$ represents north. Where
$n-1\le\delta_i\le m$, framed evaluation cancels the inverse frame
used to define the scalar representative of $Z_0$, recovering $s_i$
exactly. For $\delta_i\le n-2$ both maps are south. This proves
agreement on the required sublevel for one common tuple of
representatives. No agreement is required for $\delta_i>m$. In that
case $\sum_i\delta_i\le tn+w$ forces a different slot below $n$,
so the global and local products are both south.

### Support demands

Finally a demand $(a,b',c)$ means that a nonsouth value in a slot
of dimension at most $m$ requires $l_i\ge a$, $r_i\ge b'$ and
$\delta_i\ge c$. The following choices give the three remaining
fields of `Local`.

* **Left.** For $0\le s\le w+1$ and $k\in\mathbb Z$ use the
  single-factor transfer and relative addition on that factor.
  The label $(kp^s,0,0)$ admits demand $(n+s,0,n+s)$.
  At the last step $n+s=m$, so being south through $m-1$ suffices.
* **Right.** Pullback from the second factor gives $(0,n,n)$
  for $(0,1,0)$.
* **Extra.** If $p$ divides both $a$ and $b'$, use one transfer
  step on each factor and the primary comparison for $E_0$.
  All three summands of $\alpha(a,b',c)$ then have representatives
  south on $X^{(n)}$. Relative addition gives demand $(0,0,n+1)$
  for every such label, including negative coefficients.

This constructs all the geometric data of `Charts p` on paper.
The chart takes values on the original $Z_R$ throughout. All uses
of the map to the finite join are by evaluation of maps or homotopies
on its image. Neither injectivity, surjectivity nor an inverse is
needed. In particular the constructions agree on all intersections
of the residual faces. The subsequent cancellation and passage from
the pole equality to a difference map use the existing
[formal implication](../lean/GrossCrossings/Directional/LensRealize40.lean)
and the [residual construction](lens-geometry-v38.md). The passage
from one family of representatives on the join pair to
the whole chart is now [formalized](../lean/GrossCrossings/Directional/LensJoinRealize41.lean).
Producing that family with its simultaneous support, addition and
relative homotopy requirements is still open in Lean. The
[proof guide](lens-geometry-v42.md) distinguishes these inputs from
the constructed maps.
