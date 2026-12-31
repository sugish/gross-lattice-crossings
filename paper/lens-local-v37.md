# Finite diagonals, local frames and a perturbation for difference maps

**Provisional companion to [the cellular argument](lens-cellular-v36.md).**
These constructions give concrete versions of three steps of that proof.
The statements about cells, bundles and their assembly below are paper
arguments. Section 4 records the scope of the Lean work.

Use the notation of v36. Thus $p$ is an odd prime, $C\ge2$,
$b=\lceil C/(p-1)\rceil$, $a\ge b+2C-2$, $P=p^b$, $q=p^a$,
$K=2q-C$, $t=2q/P-1$, $n=2P$, $w=2C-2$ and $m=n+w+1$.
Write $S(j)$ for the unit sphere of $\mathbb C^j$. On
$\widetilde X=S(q)^2$ the group $G=C_p^2$ acts coordinatewise.
Put $X=\widetilde X/G$ and $\chi(u,v)=u^{-1}v$.
The line $\xi$ is the quotient by $(x,z)\sim(gx,\chi(g)z)$.

## 1. Cutting an ordered simplex

Realize $S(q)$ as the join of $q$ copies of the boundary of a regular
$3p$-gon. The total barycentric mass $a_i$ in copy $i$ gives the modulus
$\sqrt{a_i}$ of the corresponding complex coordinate. For $a_i>0$,
radially project that polygon point to the unit circle for its phase.
This continuous bijection from a compact space to the sphere is a
homeomorphism. The generator of $C_p$ rotates each polygon by three
vertices. A closed face is disjoint from every nonidentity translate,
since each occupied polygon contributes at most one edge and the
rotations move it off itself. Hence the orbit cells on the quotient
have embedded closed characteristic disks. Use their product cells
on $X$. Within any face order the vertices by copy number and then by
vertex number modulo three. Adjacent vertices have distinct colors.
These orders agree on subfaces and are preserved by the action.

On an ordered simplex lay out its barycentric coefficients consecutively
as intervals in $[0,1]$. For each of the $t$ equal subintervals take
$t$ times its intersection lengths with the vertex intervals. These
numbers sum to one and define an output point of the same simplex.
The formulas are continuous and agree on faces, since a zero coefficient
has zero length. This gives an equivariant map to the $t$-fold product,
equivariantly homotopic to the diagonal by straight interpolation inside
each face.

If the input has $h$ positive coefficients, the $t-1$ cuts produce at
most $h+t-1$ positive pieces. Subtracting one per output gives a sum of
face dimensions at most $h-1$. To exchange two adjacent outputs, split
their combined interval into successive lengths
$$
 \alpha,\quad 1/t,\quad 1/t-\alpha,\qquad 1/t\ge\alpha\ge0.
$$
Assign the outer two pieces to the first output and the middle piece
to the second. This adds at most one cut, so the dimension sum rises
by at most one above the original input dimension.

Use this diagonal separately on the two factors of $\widetilde X$
and pair corresponding outputs. For an adjacent exchange first move
the first coordinates, then the second. Only one factor incurs an
extra cut at a time. Concatenation treats any permutation. Thus inputs
of dimension at most $tn+w$ give dimension sums at most $tn+w$ on
the diagonal and $tn+w+1$ during a permutation. On the diagonal the
sum in either coordinate alone is at most $2q-1$.

Every output map $f_i:\widetilde X\to\widetilde X$ is $G$-equivariant,
also during an exchange. The correspondence $[x,z]\mapsto[f_i(x),z]$
identifies each bundle associated to a fixed representation with its
pullback along the descended map. This identification is continuous in
the homotopy parameter. Hence one may form the smash product of the
lifted sections directly. At a permuted endpoint the block permutation
acts on the multiplicity space by a unitary matrix joined to the identity
in $U(t)$. These formulas supply the diagonals and identifications in
Lemmas 5 and 7 of v36, using two outputs for Lemma 7.

## 2. Local frames from pairs of ranks

Write $x,y$ for the two vertex probability vectors. For nonempty
faces $A,B$ put $d(A,B)=|A|+|B|-2$ and
$$
 w_{AB}=\left[
 \min\big(\{x_i:i\in A\}\cup\{y_j:j\in B\}\big)
 -
 \max\big(\{x_i:i\notin A\}\cup\{y_j:j\notin B\}\cup\{0\}\big)
 \right]_+ .
$$
Here $[s]_+=\max(s,0)$. A positive weight means that $A,B$ are the
two strict upper level sets for a common threshold between the displayed
extrema. Thus all positive pairs form a chain under inclusion in both
coordinates, with distinct ranks. The support pair always has positive
weight and has maximum rank.

Choose $\gamma_{AB}\in C_p$ on orbit representatives and extend by
$\gamma_{g(A,B)}=\chi(g)\gamma_{AB}$. Freeness on face pairs makes
this well defined. For ranks $l\le d(A,B)\le h$ add
$w_{AB}\gamma_{AB}$ to coordinate $\lfloor(d(A,B)-l)/2\rfloor$,
starting with coordinate zero. This continuous vector transforms by
$\chi$. Each coordinate receives at most two positive contributions,
which cannot cancel because $C_p$ contains no antipodal pair. The vector
is nonzero whenever the support rank lies in $[l,h]$.

For $[l,h]=[n-1,m]$ there are $m-n+2=2C+1$ ranks, so normalization
gives a map to $S(C+1)$ over the preimage of
$X^{(m)}\setminus X^{(n-2)}$. Pull back a frame of $P\lambda$ on
$S(C+1)/C_p$ from Lemma 1 of v36. This uses the full $2C+1$
dimension allowed in that lemma. Explicitly, on the cover such a
frame is a matrix $U$ satisfying $U(\omega z)=\omega U(z)$, and the
matrix evaluated at the normalized vector gives the frame of $P\xi$.
Use unitary frames, for instance by Gram–Schmidt. The same proof with
one probability vector and rank $|A|-1$ treats either single-factor
character.

One may also take $[l,h]=[0,n-1]$ to produce a vector $v$ of length
$P$ nonzero on the $(n-1)$-skeleton. Let $c$ be the sum of the weights
of ranks at least $n$. It vanishes exactly on that skeleton.
For small $\delta>0$, $v$ is still nonzero wherever $c\le\delta$,
by compactness. In the one-point compactification use
$$
 \frac{s v}{1-s+s[c-\delta]_+},\qquad 0\le s\le1,
$$
with infinity at a zero denominator. The numerator and denominator
never vanish together. This gives a continuous equivariant homotopy
from zero to a section infinite near the skeleton, as in Lemma 4.

## 3. Avoiding two zeros with five extra real variables

Suppose $4q+5<4K$, which holds here since $q-C\ge2$. Pull the
homotopy of Lemma 7 back to the cover and use the round sphere model.
Write its components as
$$
 (h,H):\widetilde X\times[0,1]\to\mathbb C^K\times\mathbb R,
 \qquad \|h\|^2+H^2=1,\qquad H(x,0)=1,\quad H(x,1)=-1 .
$$
Here $h$ transforms by $\chi$ and $H$ is invariant. We retain $H$
throughout. We only need to keep the perturbed vector nonzero where
$H=0$.

Extend $h$ coordinatewise by Tietze to
$\mathbb C^q\times\mathbb C^q\times\mathbb R$ and approximate there
by a real $C^1$ map within $1/2$. Average its translates with factors
$\chi(g)^{-1}$ over $G$. The result $f$ is equivariant and still within
$1/2$ on the original domain, so is nonzero on the compact set
$Z=\{H=0\}$. The approximation used here is the normed-space form of
[smooth approximation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Geometry/Manifold/SmoothApprox.html#Continuous.exists_contDiff_approx).

For each coordinate pair take the smooth tag
$z(x)=\overline{x_{1,i}}x_{2,j}$. Given the current ambient $C^1$ map
$f$, change it to
$$
 f'(x,s)=f(x,s)+z(x)(A+sB),\qquad A,B\in\mathbb C^K.
$$
The pairs keeping $f'$ nonzero on $Z$ form an open neighborhood of
$(0,0)$, since projection from a product with compact $Z$ is closed.
If $z(x)\ne0$ and $f'(x,s)=f'(x,u)=0$ with $s\ne u$, solving gives
$$
 (A,B)=c\,r\big(u f(x,s)-s f(x,u),\ f(x,u)-f(x,s)\big),
 \qquad c=z(x)^{-1},\quad r=(s-u)^{-1}.
$$
Allow $c\in\mathbb C$ and $r\in\mathbb R$ to vary independently. The
right side is now everywhere $C^1$ on the ambient space of variables
$(x,s,u,c,r)$ of real dimension $4q+5$. Its image in dimension $4K$
has dense complement by the Hausdorff dimension bound for $C^1$ maps.
Choose a pair in this complement and the open neighborhood above.

After each step two distinct zeros over the same input imply that
**all** tags already processed vanish there. Indeed a nonzero new tag
would give the forbidden parameter pair. Where the new tag vanishes,
the entire old path is unchanged, so the preceding implication still
holds. Thus no separate separation estimate on earlier charts is
needed. After all $q^2$ steps a double zero is impossible because the
two unit vectors each have a nonzero coordinate.

For comparison, multiplying the displayed pair in parentheses by
$\overline{z(x)}$ instead and allowing a real scalar multiple also
covers all forbidden pairs. This costs only $4q+3$ dimensions.
The independent inverse variables above avoid any division in the
ambient map.

Finally project the two closed sets $\{f=0,\ \pm H\ge0\}$ to
$\widetilde X$, writing $F_+,F_-$ for the images. They are compact,
invariant and disjoint by the double-zero exclusion and protection
of $Z$. Choose a continuous time function into $[0,1]$ equal to one
on $F_+$ and zero on $F_-$ by Urysohn's lemma and average it over $G$.
On $F_+$ time one has negative height and hence cannot give a zero.
On $F_-$ time zero has positive height and works for the same reason.
Both times are legitimate even though the vector perturbation need
not preserve the endpoint values. Outside the union every time works.
Evaluating the final $f$ at this invariant time and normalizing gives
the required difference map to $S(K)$.

## 4. Formalization boundary

The relevant Lean modules in the directional development are
`LensSkeleton36` and `LensWeight37` for skeleton and dimension bounds,
and `LensThreshold37` and `LensLocal37` for the local tag argument.
For the perturbation the corresponding pieces are
`LensSmooth37.approx`, `LensTilt37`, `LensDouble37.dense`,
`LensProtect37.isOpen_good`, `LensSigned37.difference`, `LensCover37`
and `LensMove37.difference`. The simpler dimension argument is related
to `LensAvoid31.exists_unit_avoiding_smul`.
The [formalization guide](lens-geometry-v38.md) records the precise inputs
and the variant of the residual step using coordinate faces.

The join realization, topology of the quotient cells, bundle and frame
identifications, cellular product, and comparison with the ordinary Euler
class must still be connected formally. In particular the input to
Section 3 is a genuine equivariant homotopy. The perturbation alone does
not produce that input from a numerical coefficient calculation.
