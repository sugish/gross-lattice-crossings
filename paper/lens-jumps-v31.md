# Flat intervals and unbounded jumps in the topological complexity of lens spaces

**Research note, 31 December 2026.** The first block and the exact values at
powers are proved in Lean. The unbounded-jump proof has a
partial Lean formalization. See [what Lean checks](#formal-status) before
using the code as evidence for a statement. The results concern scalar
actions and reduced topological complexity.

Let $p$ be an odd prime, $L_m=S^{2m+1}/C_p$, $T_p(m)=\mathrm{TC}(L_m)$.
A value $k$ means that $k+1$ open sets with continuous motion planners are
necessary and sufficient. Define $\Delta_p(m)=T_p(m)-T_p(m-1)$ for $m\ge1$.

**Theorem.** For each fixed odd prime $p$,

1. $T_p(m)=\min(4m+1,2p-1)$ for $0\le m<p$. In particular the last
   $(p+1)/2$ indices in this block all have value $2p-1$.
2. For every $a\ge1$,
   $$\Delta_p(p^a)\ \ge\ 2(p-1)\lfloor a/2\rfloor+4.$$
3. Both $\Delta_p(p^a)$ and $\max_{1\le m\le p^a}\Delta_p(m)$ have order
   $\Theta_p(a)$ as $a\to\infty$.

Thus a zero increment and arbitrarily large positive increments occur
for the **same** prime. The first interval includes the
[formally proved case $p=3$](minowa-72-v30.md).
A [later exact profile](lens-geometry-v38.md#an-exact-recurring-profile)
proves that infinitely many zero increments occur for each fixed odd
prime. It also gives infinitely many jumps of size exactly $2p+2$.
The first jump after the interval is exactly $2p+2$. For example, at
$p=5$ the values from $m=0$ through $m=5$ are $1,5,9,9,9,21$.
See [the complete Lean proof of the first block and its exit](../lean/GrossCrossings/Directional/LensInterval33.lean).

The questions are motivated by [Minowa, Problem 7.2](https://arxiv.org/pdf/2612.15373#page=19).
The boundedness question there is phrased conditionally. We study the
increments in their own right. The new upper estimate needed here is for
the space **just before** $p^a$. The value at $p^a$ was already known.
There is a [stronger estimate using repeated truncation](lens-iteration-v31.md)
with a [further logarithmic loss estimate](lens-log-v31.md),
and a [classification of maps into a sphere of the larger input dimension](lens-rectangle-v31.md).
The order calculation in that classification also gives
[unbounded jumps for every fixed odd prime-power order](lens-prime-power-v31.md).
Using different digit conditions on different covers gives a
[logarithmic maximum for every fixed odd order](lens-odd-v31.md).
See the [literature and comparison notes](lens-literature-v31.md).

## 1. From a map to planners

Write $S(n)$ for the unit sphere in $\mathbb C^n$. A continuous difference map
$D:S(n)\times S(n)\to S(K)$ satisfies $D(ax,by)=a^{-1}bD(x,y)$ for
$a,b\in C_p$. We allow nonzero vectors instead of unit vectors by radial
normalization. The following construction also applies when $K=n$ if
the value at $(x,-x)$ is the fixed vector $\omega e_1$, with
$1\ne\omega\in C_p$.

For $K>n$, $x\mapsto D(x,-x)$ descends to $L_{n-1}$ and is homotopic to
$\omega e_1$ since $\dim L_{n-1}<2K-1$. This uses cellular approximation,
for example [Hatcher, Theorem 4.8](https://pi.math.cornell.edu/~hatcher/AT/ATch4.pdf#page=13).
Subdivide the homotopy uniformly into steps of distance less than 1.
For each successive pair of unit vectors $u,v$, the linear map
$z\mapsto z+\langle u,z\rangle(v-u)$ carries $u$ to $v$ and is invertible
because its difference from the identity has norm less than 1. Here the
inner product is linear in $z$. The product of these maps depends
continuously on $[x]$. Apply it to $D(x,y)$ so the new map has the specified
antipodal value. Equivariance and nonvanishing persist.

Use two open subsets of $\mathbb C^\times$. The first selects the point
of strictly largest real part in a rotation orbit, where unique. The second
applies that test to $iz$ and excludes $z^p=1$. A tie forces $z^p$ real
by conjugation. Since $p$ is odd, rotation by $i$ resolves the tie.
The orbit of 1 meets the first set in 1. Neither set contains $\omega$.
For each of the $K$ coordinates and each test take the image in the product
quotient of the open set where that coordinate passes. The quotient is
open. The $2K$ images cover since some coordinate is nonzero and the
second lift can be rotated. Two eligible lifts of the same pair differ
by a simultaneous rotation. Antipodes are excluded. Normalize the straight
segment and project. This gives a continuous planner since an open
surjection stays a quotient map on taking its product with the interval.
Thus $T_p(n-1)\le 2K-1$.

For $K>n$ this bound also follows from
[García-Calcines–Vandembroucq, Theorem 3(b)](https://arxiv.org/pdf/1106.4943#page=6).
The induced map on the first axis is a $(2n-1)$-equivalence for $n\ge2$,
the diagonal lifts to $S(K)$, and the category of the target is $2K-1$.
The explicit construction keeps the endpoint $K=n$ separate.

## 2. A first interval of equality

Let $\lambda$ be the character line over $L_{p-1}$. Put $x=[\lambda]-1$.
In complex $K$-theory, $x^p=0$ by skeletal filtration and $(1+x)^p=1$.
Expanding gives
$$p x\left(1+\sum_{i=2}^{p-1}\frac{\binom pi}{p}x^{i-1}\right)=-x^p.$$
The parenthesis is a unit. Hence $p\lambda$ (direct sum) is stably
trivial. It is trivial because its complex rank is $p$ over a
$(2p-1)$-complex. To cancel one trivial line in a stable trivialization
of a rank $r$ bundle, its last unit column lands in $S^{2r+1}$, hence
is nullhomotopic when $2r+1$ exceeds the base dimension. Pulling back
the orthogonal complement cancels that line. Repeat.

Choose the character convention giving a frame $F(ax)=aF(x)$, dualizing
if necessary. Use $D(x,y)=F(x)^{-1}F(-y)\omega e_1$. It has the antipodal
value required in section 1. On smaller spheres use zero padding for selecting
lifts and take segments in the source. This gives $T_p(m)\le 2p-1$
for all $m\le p-1$.

[Farber–Grant, Theorem 11](https://arxiv.org/pdf/0706.2497#page=7) at
$k=\ell=(p-1)/2$ gives the matching lower bound when $m\ge (p-1)/2$,
since $p\nmid\binom{p-1}{(p-1)/2}$. Their results count domains, so we
subtract one. Their [Theorem 13](https://arxiv.org/pdf/0706.2497#page=8)
gives $T_p(p^a)=4p^a+1$ for every $a\ge0$. For $2m<p$, take both indices
equal to $m$ in Theorem 11. The central binomial is a unit modulo $p$
since $(2m)!$ is. Their Corollary 10 gives the matching upper bound
$4m+1$. Hence the formula also covers the first half of the block.
The [formal proof](lens-checks-v31.md) constructs the frame by finite
linear algebra, proves the needed lower bound by a cochain calculation
and gives a planner using polynomial evaluations.

## 3. A stable Euler obstruction with a finite cutoff

Set $q=p^a$, $a\ge1$, $X=L_{q-1}$ and $B=X^2$.
On $BC_p^2$ (the classifying space of $C_p\times C_p$) let
$\xi=\lambda_1^\vee\otimes\lambda_2$ be the difference character.
Use the same notation on $B$. A nonzero section of $K\xi$ is a
difference map, up to conjugating all coordinates if one uses the dual
convention. Choose $1\le C<q$, and put

$$K=2q-C,\qquad d=2K,\qquad w=\dim B-d=2C-2,\qquad R=\tau_{\le w}\mathbb S.$$

We use the connective Postnikov truncation of the sphere as a commutative
ring spectrum. For truncations and products see [Higher Algebra,
Proposition 7.1.3.15](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=1218).
For a real bundle $V$ let $e_R(V)$ be the map from the constant $R$-line
to $S^V\wedge R$ induced by the zero section, in local systems of
$R$-modules. The one-point compactification is fiberwise. Direct sum
corresponds to smash product, so Euler classes multiply with their twists.
An $R$-orientation of a rank $b$ bundle identifies its target with
$\Sigma^b R$. See [Ando et al., sections 2–3](https://arxiv.org/pdf/1403.4325#page=12).

**Detection.** Vanishing of $e_R(K\xi)$ suffices. By duality of the
fiberwise sphere and the Thom colimit description it is the image of
the stable Euler class under
$$[B^{-K\xi},\mathbb S]\longrightarrow [B^{-K\xi},R].$$
This map is an isomorphism. Choosing a complementary bundle presents the
source Thom spectrum as a desuspended Thom space, with cells in degrees
$i-d$ for the $i$-cells of $B$. Its top degree is $w$, so maps to
$\tau_{\ge w+1}\mathbb S$ and to its suspension vanish. The stable
Euler class here is the stable zero section: after adding a complement
$W$ it is the map of Thom spaces of $W\to W\oplus K\xi$, followed by
projection off the base and desuspension. Equivalently it compares zero
and infinity in the fiberwise suspension of the unit sphere bundle.
Identify the poles of this suspension with zero and infinity. The unit
sphere bundle projection $S(K\xi)\to B$ is $(d-1)$-connected. Since
$d-w=4(q-C)+2\ge6$, $\dim B=d+w\le2d-3$. Apply
[Klein–Williams, Corollary 3.4](https://arxiv.org/pdf/math/0512479#page=10)
with $r=d-2$ to get a section.

**Orientation of a block.** Suppose $P=p^b$ and $C\le1+b(p-1)$.
On the $(w+1)$-skeleton of $BC_p$ we have $x^C=0$ since $x$ has
skeletal filtration at least two. The expansion in section 2 gives
$px\in(x^p)$, hence $p^b x\in(x^{1+b(p-1)})=0$. This trivializes
$P\lambda$ stably on that skeleton. The classifying map of the
rank-adjusted $R$-line is null there, and the nullhomotopy extends to
all of $BC_p$ because $BGL_1(R)$ is a $(w+1)$-type.
See [Mathew–Stojanoska, Example 2.2.2](https://arxiv.org/pdf/1409.7702#page=7)
and [Ando et al., Theorem 2.24](https://arxiv.org/pdf/1403.4325#page=13).
Choose the sign giving the complex orientation after passage to ordinary
integral cohomology and pull it back along all three characters.

**Filtration.** Write
$$F^iR^b(W)=\operatorname{im}\big((\tau_{\ge i}R)^b(W)\to R^b(W)\big).$$
Then $F^0=R^*$, $F^{w+1}=0$ and $F^iF^j\subset F^{i+j}$ by connectivity
of smash products. Each quotient in filtration degree $i$ is a natural
subquotient of $H^{b+i}(W;\pi_i R)$ by the exact sequence of two consecutive
covers. This finite filtration works on the infinite classifying space
without a convergence assumption. The same statements for twisted targets
use the corresponding local coefficients.

## 4. Why the jumps are unbounded, without transfer

Let $b\le a$, $Q=p^{a-b}$ and $P=p^b$. Assume $C\le 1+b(p-1)$ so that
the block orientations in section 3 exist. In the even part on $BC_p^2$ set
$$X_1=e_R(P\lambda_1^\vee),\quad X_2=e_R(P\lambda_2),\quad
Z=e_R(P\xi),\quad E=Z-X_1-X_2.$$
In ordinary cohomology the two first Chern classes are killed by $p$.
All interior binomial coefficients of row $P$ are divisible by $p$,
so $E\in F^1$. On restriction to $B$ one has $X_i^Q=0$ by connectivity
and the dimension $2q-1$ of the corresponding factor.

Suppose additionally that $w\le a-b$. Then $w+1\le Q$.
In the expansion of $Z^{2Q-1}$ only terms $X_1^k X_2^\ell E^j$ with
$1\le j\le w$, $k,\ell<Q$ can survive. In particular $k,\ell\ge1$.
Write $k=Q-u,\ell=Q-v$ with $u+v=j+1$. At every cut $p^i>j$ with
$i\le a-b$ the two residues sum to $2p^i-(j+1)\ge p^i$. By Kummer,
$$p^s\mid\binom{k+\ell}{k},\qquad s=a-b-\lfloor\log_p j\rfloor.$$
This coefficient divides the multinomial coefficient. On $BC_p$,
in a **positive** cohomological degree, multiplication by $p$ raises
filtration by at least one since the positive ordinary cohomology groups
with trivial coefficients are killed by $p$ (the cyclic resolution).
Apply this to $X_1$ before pullback. Each term lands in
$F^{s+j}\subset F^{w+1}$ since $j\ge1+\lfloor\log_p j\rfloor$.
Thus $Z^{2Q-1}=0$ on $B$. Now
$$K=P(2Q-1)+(P-C).$$
Multiply by the possibly unoriented Euler class of $(P-C)\xi$ and use section 3.
Section 1 gives $T_p(q-1)\le4q-2C-1$ and hence $\Delta_p(q)\ge2C+2$.

For example take $b=\lfloor a/(2p-1)\rfloor$, $C=1+b(p-1)$.
Then $w+b=(2p-1)b\le a$ and $C<q$. This already proves unboundedness
for every fixed odd prime. The next argument improves the constant.

## 5. Transfer and the stated lower bound

Put $h=2(p-1)$. On $BC_p$ let $T$ be the transfer of 1 for the universal
$p$-sheeted cover, and set $t=p-T$. It is invariant under automorphisms
and lies in $F^1$ by restriction to a point. For any class $z$ of positive
degree, $Tz=0$ by the projection formula, since the cover is contractible
and $R$ connective. Thus $pz=tz$. See
[Bakuradze–Priddy, section 2](https://arxiv.org/pdf/math/0307182#page=3).

**Claim.** $t^s\in F^{sh-1}$ for $s\ge1$.
In positive degree $i$ the automorphism $g\mapsto g^v$ acts on ordinary
cyclic group cohomology with trivial coefficients by $v^{\lceil i/2\rceil}$.
Indeed, in the periodic resolution with odd differential $g-1$ and even
differential the norm, a semilinear lift in degrees $2r,2r+1$ has respective
multipliers $v^r,v^r(1+g+\cdots+g^{v-1})$. The two chain identities follow
from the geometric sum and permutation of the norm. Thus the invariant
part of any natural subquotient vanishes unless $i\equiv0,-1\bmod h$,
by taking $v$ primitive modulo $p$. This first raises $t$ to $F^{h-1}$.
Multiplying by $t$ in the induction gives $F^{sh-2}$, and invariance
raises it one step further.

Here $E\in F^2$ because the next obstruction belongs to a subquotient of
$H^{2P+1}(BC_p^2;\pi_1R)$ and $\pi_1 R$ is zero or of order two. Take
$b=\lfloor a/2\rfloor$ and $C=1+b(p-1)$. We have $C\le P\le Q$ and $C<q$.
Now $j\ge C$ vanishes. For $1\le j<C$ use the same carry estimate
and replace $p^s X_1$ by $t^s X_1$. With $r=\lfloor\log_p j\rfloor$,
the filtration is at least
$$sh-1+2j=(a-b)h-1+2(j-(p-1)r)\ge bh+1=w+1,$$
because $j\ge p^r\ge1+(p-1)r$. This proves the same vanishing
as in section 4. Only its last multiplication by the residual Euler class
and the dimension calculation are needed now. The restriction $w\le a-b$
is no longer imposed.

## 6. The scale is optimal up to constants

For $1\le m\le p^a$ put $D=(p^2+p+1)a+4p+2$.
If $m-D\ge p^3$, apply [Minowa, Corollary 5.4](https://arxiv.org/pdf/2612.15373#page=15)
to $m-D$. The resulting comparison index is at most $m-1$.
By monotonicity (also [García-Calcines–Vandembroucq, Example 5](https://arxiv.org/pdf/1106.4943#page=7))
we have $T_p(m-1)>4(m-D)+1$. The general bound $T_p(m)\le4m+1$
is [Farber–Grant, Corollary 10](https://arxiv.org/pdf/0706.2497#page=6)
in the reduced convention. For $m<p^3+D$ use that bound alone.
Consequently all increments in the range are at most $4(p^3+D)+1$.
Together with section 4 alone this proves claim 3. Taking consecutive powers as cutoffs
also gives a maximum of order $\log M$ up to an arbitrary index $M$.

## Formal status

For the later [finite cellular route](lens-cellular-v36.md), see the
[geometric reduction and its remaining hypothesis](lens-geometry-v38.md).
In particular the [coordinate-face theorem](../lean/GrossCrossings/Directional/LensRestriction38.lean)
still requires the actual cellular product.

The [Lean guide](lens-checks-v31.md)
identifies each checked implication and each remaining topological input.
In particular, no assumption about a stable Euler model is built into
the definition of topological complexity. This note does not claim
bibliographic priority or a sharp leading constant.
