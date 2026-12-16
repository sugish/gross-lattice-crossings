# A lower limit and infinitely many cluster values for the first excess

**Research notes, 16 December 2026.** These notes extend the [directional bound](../directional.pdf).
The proofs use binary quadratic forms, class number growth and prime progressions.
The [Lean reduction](../../../lean/GrossCrossings/Directional/Limits.lean)
has three explicit inputs. Sections 1–4 below explain them.
The arguments here have been checked internally, with assistance from OpenAI Codex.
They have not been externally refereed.

**Further results.** The [spectrum notes](../spectrum/) classify all
cluster values and their weights. The [counting refinement](../spectrum/correction.md)
gives an exact correction to the pair count for every prime above 953.

For a Gross lattice $X$ write $r_X^*(n)$ for the number of primitive vectors
of squared norm $n$, counting both signs. For distinct maximal-order types in
the rational quaternion algebra ramified at $p$ and infinity, put

$$
h^+(X,Y)=\min\{n\ge1:r_X^*(n)>r_Y^*(n)\},\qquad B(p)=\max_{X,Y}h^+(X,Y).
$$

The maximum is over **ordered** pairs and is zero for a single type. The
[previous result](../directional.tex) gives $\limsup B(p)/p=8/23$.
The present question concerns the other end of the range.

**Theorem.** Over the primes,

$$
\liminf_{p\to\infty} B(p)/p=\frac16 .
$$

For each prime $D>300$ congruent to $23$ modulo $24$, the number

$$
L_D=\frac16+\frac{25}{6D}
$$

is a cluster value of $B(p)/p$. In particular the set of cluster values is
infinite, and $1/6$ is itself a limit of distinct cluster values.

**Exact progression formula.** Fix such a $D$. Suppose $p$ is prime,
$p\ge10D^3$, and

$$
p\equiv1\pmod8,\qquad p\equiv-6\pmod D,\qquad
p\equiv1\pmod q\quad(3\le q\le 2D,\ q\text{ prime},\ q\ne D).
$$

Then

$$
\boxed{6D B(p)=(D+25)p+150.}
$$

For instance $D=311$ gives $B(p)=(56p+25)/311$ and limit $56/311$.
The [integer checks](CHECKS.md) include a 261-digit prime in this progression.
They certify a pair attaining the formula. The upper bound for **all** pairs
comes from the proof in Section 4.

## 1. Matrices, short norms and a common plane

Throughout the proofs take $p>3$. We recall the coordinate facts used in [Sections 2–4 of the directional
draft](../directional.tex) and [the short-axis calculation](../short.tex).
In an integral basis the Gram matrix of a Gross lattice has the form
$G=\operatorname{adj}M$ with $M$ positive definite, symmetric, even integral
(even diagonal) and $\det M=2p$. Conversely every such matrix gives a Gross
lattice. The even Clifford order has reduced discriminant $p$. Its definite
algebra must ramify at a finite place, which can only be $p$, so the order is
maximal. See [Voight, Chapter 22, especially (22.3.18) and Lemma 22.3.19](https://jvoight.github.io/quat-book-v1.0.5.pdf#page=372)
and the discriminant criterion in Chapter 15. A basis change of the Gross
lattice acts by inverse congruence on $M=2pG^{-1}$.

Two isometric Gross lattices give conjugate orders. After an overall
negation an isometry preserves the orientation of the pure quaternion
space. It therefore preserves the product, whose scalar and alternating
parts are fixed by the inner product and volume. Extend by fixing 1 and
use Skolem–Noether. To recover the order, a vector $v$ of the Gross lattice
lifts to $(v+\epsilon)/2$ with $\epsilon=0$ or $1$ given by the parity of
its norm, and two lifts differ by an integer. See the proof of Lemma 2.3
in the directional draft. This correspondence and the definition of $B$
give the Lean input **Covers**. Primitive counts are unchanged under a
unimodular basis change. The finiteness of first excesses is already known
from [Fung–Kane](https://arxiv.org/abs/1511.02082) and the directional bound.

Three useful consequences are as follows.

1. A pair of norms $d,g$ with pairing $t$ has $4p\mid dg-t^2$.
   This follows by taking the cross product in the adjugate form.
   If $dg<p^2$, the absolute pairing is the same for every realization.
   Indeed two possible values $a,b$ lie in $[0,p)$, have the same parity
   and have equal squares modulo $4p$. If distinct, the two positive integers
   $|a-b|/2,(a+b)/2$ are smaller than $p$ but their product is divisible by
   $p$. In particular there is at most one sign pair of vectors of a given
   norm $0<n<p$, by comparing with a repeated vector.
2. If all three norms of a basis of $X$ are below $p$ and occur in $Y$,
   the two types coincide. All absolute pairings match by part 1. Both
   triple determinants are multiples of $4p^2$, including a possible zero.
   Changing the sign of the product of the three off-diagonal entries
   changes the determinant by four times that product. When nonzero this
   is nonzero modulo $p$, so the signs can be matched by sign changes of
   the vectors. With a zero entry one matches the signs along a forest.
   The matching determinant $4p^2$ forces a basis in $Y$ too.
3. A saturated plane is one whose basis extends to a lattice basis.
   If the same binary Gram matrix occurs on saturated planes of two
   different types then its determinant is at least $24p$ for odd $p$.

Here is an integer proof of part 3. In the two extended bases write

$$
M=\begin{pmatrix}C&q\\q^t&2k\end{pmatrix},\qquad
H=(\operatorname{adj}M)_{\{1,2\},\{1,2\}},\qquad
\operatorname{adj}H=2kC-qq^t,\qquad \det H=4kp.
$$

Thus the same $H$ fixes $k$. The two columns $q=(x,y)^t$ and
$q'=(z,w)^t$ have matching coordinate squares modulo $4k$ and matching
products modulo $2k$. For $k=1,2,3,4,5$ this forces $q'\equiv\pm q\bmod 2k$
with a common sign, subject to the following proviso at 4. At least one
of $x,y$ is odd there, since otherwise $4\mid\det M$. These small
congruences can be checked on residues modulo $2k$, since changing a
representative preserves its square modulo $4k$. See the kernel-checked
cases [1–3](../../../lean/GrossCrossings/Directional/PlaneSign.lean) and
[4–5](../../../lean/GrossCrossings/Directional/ExtendedSign.lean).
If $q'=s q+2k v$ with $s=\pm1$, conjugating the form by the integral
basis matrix with block rows $(sI,0)$ and $(v^t,1)$ matches $q'$ and
the last entry. The identity for $\operatorname{adj}H$ then fixes the
entire remaining block. This gives an isometry, proving the claimed
bound. [Lean proof](../../../lean/GrossCrossings/Directional/PlaneBound.lean)

## 2. A supply of binary planes for every sufficiently large prime

Let $h(-96p)$ denote the number of proper classes of primitive positive
binary forms of discriminant $-96p$, with $p>3$. Write the form as
$H=[a,2b,c]$, so $ac-b^2=24p$. Every class has a primitively represented
integer coprime to 24. Indeed choose a vector with unit value modulo 2
and one modulo 3, combine by CRT, then divide out the coordinate gcd.
This uses primitivity of the polynomial. After placing that vector first
in an oriented basis write the matrix as $\left(\begin{smallmatrix}n&r\\r&s\end{smallmatrix}\right)$.
For any other unit value $m=H(x,y)$,

$$
nm=(nx+ry)^2+24p\,y^2\equiv1\pmod{24}.
$$

Since every unit modulo 24 squares to 1, all these values have the same
residue $\chi(H)$. This is invariant even under improper equivalence.
It is multiplicative on the proper form class group. Take concordant
representatives with relatively prime leading coefficients, both prime to
24. Their composite has the product as leading coefficient.
See [Charlton, Lemma 7.6 and Theorem 7.8](https://www.math.uni-hamburg.de/personen/charlton/teaching/primes_17/primes.pdf#page=57).

In fact $\chi$ maps onto the eight units. For any prescribed unit residue
choose a prime $\ell$ in that class with $(-24p/\ell)=1$ and $\ell\nmid 6p$.
The prescribed residue fixes $(-24/\ell)$ and the reciprocity sign for
$(p/\ell)$. Prescribe the required sign of $(\ell/p)$ by choosing a nonzero
residue modulo $p$, then use CRT and Dirichlet. A solution $r^2\equiv-24p\bmod\ell$
gives the primitive form $[\ell,2r,(24p+r^2)/\ell]$.

Exactly $h(-96p)/8$ proper classes thus have $\chi=23$. This number tends
to infinity. The discriminant is of conductor two over $-24p$. One can use
[Heilbronn's theorem](https://doi.org/10.1093/qmath/os-5.1.150)
and the order class number formula $h(-96p)=2h(-24p)$, or the bound
for all discriminants in [Herrero, Menares and Rivera-Letelier, §2.3, (2.8)](https://arxiv.org/pdf/2002.03232#page=11).
This use of class number growth gives no explicit starting prime.

Take reduced representatives $2|b|\le a\le c$. For each fixed cutoff
the number with $a$ below it is uniformly bounded, since $(a,b)$ then
ranges over a fixed finite set and determines $c$. Thus for all sufficiently
large $p$ we may take $a\ge192$ with $\chi=23$. This proves **PlaneSupply**.

For such a form $3ac\le96p$, hence $6c\le p$ with strict inequality
since $p>3$ is prime. Reduction is strict and $b\ne0$. Otherwise one
of $ac=24p$, $a(4c-a)=96p$, $(a-b)(a+b)=24p$ would express a multiple of
$p$ as a product of two positive integers smaller than $p$. Therefore the
only shortest vectors are $\pm e_1$ in the reduced basis. An integral
automorphism has first column $\pm e_1$ and second column $(u,\pm1)^t$.
The pairing and $0<2|b|<a$ force $u=0$ and equal signs.
Thus $O(H)=\{\pm I\}$. Both reduced basis vectors have norm below $p/6$.
[Lean proof of these reduction facts](../../../lean/GrossCrossings/Directional/BinaryRigid.lean)

## 3. Two completions and a uniform lower bound

Return to a basis with $n\equiv23\bmod24$, so $s\equiv-r^2\bmod24$.
Write $n=24N-1$ and $s=24S-r^2$. For $j=1,5$ put
$q_j=j(r,1)^t$ and set

$$
M_j=\begin{pmatrix}
(\operatorname{adj}H+q_j q_j^t)/12&q_j\\
q_j^t&12
\end{pmatrix}.
$$

The diagonal entries are even because $j^2\equiv1\bmod24$.
The off-diagonal entries are integral. The Schur complement is
$\operatorname{adj}H/12$, so $M_j$ is positive definite with determinant
$2p$. Its adjugate has the following norm on $(v,z)\in\mathbb Z^2\times\mathbb Z$,

$$
Q_j(v,z)=H(v-zq_j/12)+\frac p6 z^2.
$$

Hence all shells below $p/6$ are identical, including primitivity.
Their vectors generate the whole common plane since both reduced basis
vectors occur there. Any isometry between the two lattices must preserve
the plane and act on it by $\pm I$. It induces another sign on the
rank-one quotient. Comparison of the cross terms in the displayed norm
then gives $q_5\equiv\pm q_1\bmod12$, impossible in the second coordinate.
The lattices are inequivalent. Both first excesses are at least $p/6$,
and so is $B(p)$ for every sufficiently large prime.
[Construction from a reduced form in Lean](../../../lean/GrossCrossings/Directional/GlueExistence.lean)

In fact the least norm off the plane is at least $p/6+a/144$.
For $|z|=1$ the integer vector $12v-zq_j$ is nonzero, and $|z|\ge2$
gives the stronger bound $2p/3$. The main result needs only $p/6$.
The [additional results](counting.md) give a square-root improvement
and count the pairs that agree below $p/6$.

## 4. Bounding all pairs on a progression

Fix $D,p$ as in the exact progression formula. Take any ordered pair
$X,Y$ and put $h=h^+(X,Y)$. Let $d$ be the minimum of $X$.

**Isolating the shortest axis.** If $0<d<2D$, $d\ne D$, then
$(-d/p)=1$. Indeed $-1,2$ are squares modulo $p$. Every odd prime
dividing $d$ is at most $2D$ and different from $D$, so is a square
by reciprocity and the imposed congruences. But a nonzero pure quaternion
of norm $d$ squares to $-d$. A square root of $-d$ modulo $p$ lifts
to $\mathbb Q_p$ since $p>2D$ is odd. Factoring the resulting equation
in the division algebra at $p$ would force this quaternion to be a scalar,
contrary to its zero trace. Consequently
$d=D$ or $d\ge2D$.
[Local obstruction and sieve in Lean](../../../lean/GrossCrossings/Directional/LocalSieve.lean)

**Two lifts.** Put a shortest vector last in a basis of $X$.
It is primitive. Reduce the leading binary block of $M$ by a change of the
first two coordinates, using the inverse congruence action. In the resulting
basis write

$$
M=\begin{pmatrix}2k&W&v\\ W&2b&u\\v&u&2c\end{pmatrix},
\qquad |W|\le k\le b,\qquad d=4kb-W^2.
$$

Here $k\ge1$, $3k^2\le d$, and $dc=p+ku^2-Wuv+bv^2$.
Expanding the adjugate gives

$$
dQ(x,y,z)=4p(bx^2-Wxy+ky^2)
  +\big(dz+(Wu-2bv)x+(Wv-2ku)y\big)^2.
$$

Center the two lifts $(0,1,z_1),(1,0,z_2)$ independently along the last
axis. These and the axis form a basis. Their norms $g,l$ satisfy

$$
dg=4pk+t^2,\qquad dl=4pb+s^2,\qquad 0\le 2t\le d,\quad 2|s|\le d,
$$

where $t$ is the absolute value of the first centered pairing. We need
$d\le g$, which gives $3d^2\le16pk$ and hence $27d^3\le256p^2$.
Since $p\ge10D^3$, it follows that $Dd\le p$.
[Lean bounds](../../../lean/GrossCrossings/Directional/AxisBound.lean)

**The alternatives for the first excess.** Since $d>300$ and
$3k^2\le d$, we have $24k\le d$ (separate $k\le7$ and $k\ge8$).
Thus $g\le p/6+d/4$. In particular $d,g,d+g<p$.
When $k\ge6$ the bound

$$
l\le p/k+pW^2/(kd)+d/4\le 4p/(3k)+d/4
$$

also puts $l$ below $p$. We claim that at least one of the following holds,

$$
h\le d,\quad h\le g,\quad
(k=4\ \text{and}\ h\le d+g-2t),\quad
(k\ge6\ \text{and}\ h\le l).
$$

If the first two fail, $Y$ has primitive representatives of both $d$ and
$g$. Change a sign in $X$ to make the pairing $t$ nonnegative.
By Section 1 the signs in $Y$ can then be chosen to give the same pairing.
Their plane determinant is $4kp$. If $k\ge6$, the three basis norms of
$X$ are below $p$, so $Y$ cannot also represent $l$ by Section 1.
Otherwise the plane in $Y$ must be unsaturated by the $24p$ bound,
since the plane in $X$ is part of a basis. The index $m>1$ in its
saturation satisfies $m^2\mid k$, because the saturated determinant is
a multiple of $4p$. Thus $k=4,m=2$. The nontrivial coset in the saturation
is represented by a half-integral combination of the two vectors. Neither
vector is divisible by 2, so both numerators are odd. Both the half-sum
and half-difference lie in $Y$. The difference of
the two vectors is primitive in $X$ and divisible by 2 in $Y$. Its norm
$d+g-2t$ is below $p$, and Section 1 excludes any competing primitive
representation in $Y$. This proves the alternatives. Together with the
local condition and the two lifts this supplies **ExtremalData** for
a maximizing pair. For general large primes the same division algebra
argument gives $(-d/p)\ne1$ whenever $d<p$. For $d\ge300$ the bound
$27d^3\le256p^2$ gives $5d<p$ for $p\ge1200$, sufficient for all the
norm tests above. For $d<300$ the Lean input requires no lift data.
Section 3 supplies distinct types at every sufficiently large prime.

**The upper bound.** The first three alternatives give $h\le p/6+d$.
In the third one use $g=16p/d+t^2/d$ and $t^2/d\le 2t$. If $k\ge7$
then $1/k+k/d\le1/6$. For $k=7$ use $d\ge300$, and for $k\ge8$
use $d\ge3k^2$. This again gives $h\le p/6+d$.
All these cases give $6Dh\le(D+6)p$.

For $k=6$ the remaining alternative gives

$$
h\le l=p/6+pW^2/(6d)+s^2/d.
$$

If $d\ge2D$, then $W^2\le36$ and $Dd\le p$ give
$6Dh\le (D+18+3/2)p$. If $d=D$, then $W^2\equiv1\bmod24$, so
$|W|=1$ or $5$. Now $s^2\equiv-4pb\equiv24b\equiv W^2\bmod D$.
Primality of $D$ and centering give $|s|=|W|$. Therefore

$$
6Dl=(D+W^2)p+6W^2\le(D+25)p+150.
$$

This proves the desired upper bound in every case.
[Lean proof given the lift data and the alternatives](../../../lean/GrossCrossings/Directional/ExactAxis.lean)

## 5. Attainment and the limits

Take $c=(p+6)/D$, $b_w=(D+w^2)/24$ for $w=1,5$ and

$$
M_w=\begin{pmatrix}12&w&0\\ w&2b_w&1\\0&1&2c\end{pmatrix}.
$$

These are positive definite even matrices with leading principal minors
$12,D,2p$. Their adjugate norms satisfy

$$
D Q_w=4p F_w+(Dz+wx-12y)^2,\qquad
24F_w=D x^2+(12y-wx)^2.
$$

The plane $x=0$ is common, including its primitivity test. Outside it
$F_w\ge b_w$, with equality just at $(x,y)=(\pm1,0)$.
Indeed $|x|\ge2$ already gives a larger value, and for $|x|=1$ the
closest multiple of 12 to $wx$ is uniquely zero. The cheapest lift
then has $z=0$. The next layer costs at least $4p/D$ more in its
first term, exceeding $w^2/D$. Thus the first norm outside the plane is

$$
n_w=4b_wc-1=\frac{(D+w^2)p+6w^2}{6D}.
$$

At $n_5$ the form with $w=1$ has no vector outside the common plane.
Indeed $F_1=b_1$ would require $t^2=4p+25$. Then $t$ is odd, and the
positive integers $(|t|-5)/2$ and $(|t|+5)/2$ have product $p$. Their
difference would be $p-1>5$, a contradiction. The value $F_1=b_1+1$ is
impossible off the plane. For $|x|=1,y\ne0$ the increment is at least
5 and $|x|\ge2$ costs still more. Larger layers cost too much.
Therefore the first excess of the $w=5$ type over the $w=1$ type is at
$n_5$ and equals two. In the reverse direction it is at $n_1$.
In particular the two types really are distinct. This proves attainment.
[Lean computation of the first positive difference](../../../lean/GrossCrossings/Directional/AxisCounts.lean)

There are infinitely many admissible $D$ by Dirichlet's theorem.
For each fixed $D$, CRT gives a reduced arithmetic progression of primes
$p$ with the stated congruences, again infinite by Dirichlet. On that
progression $B(p)/p=L_D+25/(Dp)$. The $L_D$ are distinct and decrease
to $1/6$. Taking successively larger $D$ and primes on the corresponding
progressions gives a subsequence tending to $1/6$. Section 3 proves
the matching lower bound for every sufficiently large prime. This proves
the theorem. [Lean limit argument](../../../lean/GrossCrossings/Directional/LimitPoints.lean)

## Scope of verification

For the lower limit, start with the [theorem on all maximal orders](ramified.md).
For the full spectrum in the trace-basis model, see the [matrix verification guide](matrix.md).
`matrixMaximum` is defined from the ordered pairs. The formalization
constructs the centered maximizer when the cutoff is positive, derives
the half-prime bound and discharges the remaining geometric hypotheses.
The [effective argument at 31](matrix.md#an-effective-alternative-at-31)
also proves the bound $p<6B_M(p)$ for all primes from $1\,468\,408$
onward without class counts. [GrossLimits](../../../lean/GrossCrossings/Directional/GrossLimits.lean)
transfers the full limit and cluster-set statement to intrinsic shell counts
of quaternion subrings with integral trace basis. The earlier reductions
below give an alternative route.

[shape_of_centered_geometry](../../../lean/GrossCrossings/Directional/GeometryShape.lean)
combines the reductions. It assumes the class supply below,
`WeakCovers`, a centered maximum, $2B(p)\le p$, extension of saturated
pairs and three-norm rigidity, all eventually on the primes. From these
it proves the lower limit, countable infinity of the cluster set and
its unique accumulation point, as well as the slope restriction.
The [rigidity theorem](../../../lean/GrossCrossings/Directional/Rigidity.lean)
and [basis extension](../../../lean/GrossCrossings/Directional/SaturatedExtension.lean)
now discharge `ShortBasisRigidity` and `SaturatedExtension`.
Here is what goes into that implication.

* [IsometricCounts](../../../lean/GrossCrossings/Directional/IsometricCounts.lean)
  proves count invariance under unimodular isometries.
  [PlanePigeonhole](../../../lean/GrossCrossings/Directional/PlanePigeonhole.lean)
  supplies the large-minimum choice given a reduced genus set with
  cardinality at least $h/8$ and $h\ge15488$. The class-number
  estimate and the genus count are paper inputs.
* [AxisWitnessBridge](../../../lean/GrossCrossings/Directional/AxisWitnessBridge.lean)
  starts with admissible matrices, short basis data, the bound $2H\le p$
  and the comparison of primitive counts below $H$. It uses saturation
  and basis extension data and three-norm rigidity. It derives the
  alternatives, including the index-two case at $k=4$.
  [OffPlane](../../../lean/GrossCrossings/Directional/OffPlane.lean)
  uses the strict excess at $H$ and shared-plane data for the exit bounds.
* [AxisObstruction](../../../lean/GrossCrossings/Directional/AxisObstruction.lean)
  derives $(-d/p)=-1$ for $0<d=4kb-W^2<p$ from the admissible polar
  matrix itself. This part no longer needs a local quaternionic input.


The three inputs in [Limits.lean](../../../lean/GrossCrossings/Directional/Limits.lean)
are satisfied by the arguments above. The formal implication
**limits_of_geometry** uses their eventual versions. The finite-threshold
theorem **progression_value** takes the two geometric inputs at the given
prime. On the progression the explicit pair itself guarantees a maximizing
direction exists. The bound $10D^3$ there is independent of any ineffective
starting prime in Section 2.

The [verification guide](CHECKS.md) distinguishes the mathematical arguments,
the Lean declarations and the independent integer tests. The counting and
equidistribution refinements in [counting.md](counting.md) are on paper.
