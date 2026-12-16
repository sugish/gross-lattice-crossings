# A change of exponent inside the unequal-minimum tail

For $c>0$ write $N_p(c)$ for the number of **ordered** pairs of
distinct types with unequal minima and $h_X>c p^{3/4}$. Write $h_F$
for the class number at the fundamental discriminant $D$ of
$\mathbb Q(\sqrt{-p})$. Recall

$$
 c_0=\frac4{\sqrt6},\qquad M=\frac4{\sqrt3},\qquad
 C=\sqrt{\frac{64}{13\sqrt3}}.
$$

**Theorem.** For each fixed $c>0$, along the primes,

$$
 \begin{aligned}
 N_p(c)&=p^{3/4+o(1)} && (0<c<c_0),\\
 N_p(c)&\asymp_c h_F\,p^{1/8}/\log p && (c_0\le c<C),\\
 N_p(c)&=0 && (C\le c,\ \text{all sufficiently large }p).
 \end{aligned}
 \tag{1}
$$

The middle line means two bounds up to positive constants depending
only on $c$. Its exponent is $5/8$, even **at** $c_0$. The first line
is a logarithmic exponent.

The [upper endpoint](unequal-sharp.md) and [its construction](unequal-bdh.md)
give the last two lines except for the upper estimate at $c_0$.
For $c<c_0$, the [tail bound (8)](unequal-delay.md) gives the upper
exponent. Indeed any pair counted here has $d_Y<d_X<h_X$ for large
$p$, since both minima are $O(p^{2/3})$. The new ingredient in the
lower bound is a nearly **square** plane in $Y$ with a squarefree
longer basis norm $d$. In $X$ we prescribe the same norm as an axis
and use a nearly **hexagonal projection** perpendicular to it.

## 1. Squarefree longer norms in the right lattice

**Lemma.** For any fixed $\eta>0$ and all large primes $p$,
$\gg_\eta h_F$ distinct types $Y$ have a saturated plane with matrix

$$
 J=\begin{pmatrix}e&u\\u&d\end{pmatrix},
 \qquad ed-u^2=4p,\qquad
 0<2|u|<e<d<(2+\eta)\sqrt p ,
$$

where $d$ is squarefree and $d\equiv3\bmod4$. Here $e=d_Y$.

We give the local argument because ordinary equidistribution of
unmarked shapes alone would not justify the squarefree condition.
Use the adelic packet and the negative determinant character component
of [the plane lemma, §1](hexagon.md#1-the-component-of-the-cm-packet),
at discriminant $-16p$. In particular, the component has mass one
half and odd represented values on it are three modulo four.
Choose a fixed small open patch of positive hyperbolic mass with
boundary of measure zero, **inside** the standard fundamental domain
near the square shape. The reduced basis, with matrix $J$ as above,
is unique up to simultaneous negation with the orientation fixed.
The requested inequalities hold by taking the patch on the side
$e<d$ away from $u=0$, with closure sufficiently close to
$e=d=2\sqrt p$, $u=0$.

First impose oddness and exclude squares of odd primes $\ell\le B$
for a fixed integer $B$. In the notation of that packet choose the
oriented reduced basis $\gamma$ of $I$ over this patch. The finite
component after rational translation is represented locally by
$A_\ell=\gamma^{-1}t_\ell\in\mathrm{GL}_2(\mathbb Z_\ell)$, where
$t_\ell$ acts by multiplication. At the second basis vector
$v=(0,1)^t$ the integer $d$ equals

$$
 \frac{N(t_\ell)}{N(I)}\,Q_p(A_\ell^{-1}v),
 \qquad Q_p(x,y)=x^2+4p y^2.
$$

The factor is a local unit. Thus divisibility by a fixed prime power
is read from the finite coordinate, independently of local scalar
units and of the simultaneous sign of the reduced basis.

By [Einsiedler, Lindenstrauss, Michel and Venkatesh, Theorem 4.6](https://annals.math.princeton.edu/wp-content/uploads/annals-v173-n2-p05-p.pdf#page=19),
each limiting probability in the restricted packet is invariant also
under the image of $\prod_\ell\mathrm{SL}_2(\mathbb Z_\ell)$, which
preserves the character. Its real projection is Haar as in the plane
lemma. Right translation by the compact group preserves the reduced
real frame and replaces $A_\ell^{-1}v$ by a uniformly rotated
primitive column. Modulo $\ell^a$ these columns are uniform among
all primitive columns, since any one extends to a determinant-one
basis over $\mathbb Z_\ell$. Different primes are independent in
this compact average. For $B$ fixed the local tests take only finitely
many forms as $p$ varies. Formally one passes to a subsequence fixing
$p\bmod\prod_{2<\ell\le B}\ell^2$, then to a limiting probability.
The tests are locally constant over the patch, whose boundary has
zero limiting mass.

At two the probability of an odd value is $2/3$. At each odd
$\ell\le B$ and $p>B$, among the $\ell^4-\ell^2$ primitive columns
modulo $\ell^2$ at most $2\varphi(\ell^2)$ give zero. Indeed $y$
must be a unit and $(x/y)^2\equiv-4p\bmod\ell^2$ has at most two
roots. The product of the retained proportions is bounded below by

$$
 \frac23\prod_{\ell>2}\left(1-\frac2{\ell(\ell+1)}\right)>0
$$

over primes. Hence at least a fixed positive multiple of $h_F$
depending only on $\eta$ survives every fixed cutoff $B$, once $p$
is sufficiently large depending on $B,\eta$. Here
$h(-16p)\asymp h_F$ by the order class number formula.
We keep $B$ fixed until after taking this bound.

## 2. Removing large square factors

Put $\chi=\chi_D$ and
$b(n)=\sum_{v\mid n,\ v\ {\rm odd}}\chi(v)$. This multiplicative
function is nonnegative. For odd $d<p$ it bounds the number of
roots of $u^2\equiv-4p\bmod d$, by checking each prime power.
Since $2|u|<d$, each root gives at most one $u$ and determines $e$.
The number of offending planes is therefore bounded by the sum of
$b(d)$ over the offending $d$.

We use the estimate, uniformly for $T\gg p^{15/32}$,

$$
 \sum_{n\le T}b(n)\ll T L(1,\chi).
 \tag{2}
$$

Here and below the constant in a lower cutoff on $T$ is fixed.
For details, [Burgess with $r=2$, Zhao, Theorem 1](https://people.kth.se/~kurlberg/expsum/burgess.pdf#page=1)
bounds the sum of $\chi(v)$ over any interval of length $U\ge1$
restricted to odd $v$ by $O_\epsilon(U^{1/2}p^{3/16+\epsilon})$.
Split into the two odd classes modulo four. On each progression
quadratic reciprocity leaves a constant sign times a translated
Legendre symbol modulo $p$, so the prime modulus result suffices.
In the sum over $mv\le T$ cut at $v\le Z=p^{7/16}$. Summing $m$
first for this part and using partial summation on the tail gives

$$
 T(1-\chi(2)/2)L(1,\chi)+O_\epsilon(Z+Tp^{3/16+\epsilon}Z^{-1/2}).
$$

For $v>Z$ sum the character first for each $m\le T/Z$, at total
cost $O_\epsilon(Tp^{3/16+\epsilon}Z^{-1/2})$. This proves (2) by
Siegel's lower bound $L(1,\chi)\gg_\epsilon p^{-\epsilon}$.

For $B<\ell\le p^{1/64}$ put $T=(2+\eta)\sqrt p/\ell^2$.
Using $b(\ell^2 n)\le3b(n)$ and (2), the total loss is

$$
 \ll_\eta \sqrt p L(1,\chi)\sum_{\ell>B}\ell^{-2}
 \ll_\eta h_F/B.
$$

For larger $\ell$ use $b(d)\le\tau(d)=p^{o(1)}$ and count multiples,
giving $O(p^{1/2-1/64+o(1)})=o(h_F)$. Now choose $B$ sufficiently
large in terms of the fixed patch. This proves the required positive
proportion. Forgetting orientation loses at most a factor two. The
plane has a saturated completion in $Y$ by the
[completion formula](fixed-planes.md#1-completion-labels) at index
one, putting the odd vector first. Vectors of norm below $p$ generate
precisely this plane, so distinct planes give distinct types. This
finishes the lemma.

## 3. The two sides of the threshold

**Below $c_0$.** Fix $0<c<c_0$. Take $\eta$ small enough and
a fixed open patch strictly inside the modular domain near the
hexagonal corner, so that throughout it

$$
 \frac{2}{\sqrt{2+\eta}\,\Im z}>c.
$$

Take the $Y$ and $d$ from the lemma. We have $(-d/p)=-1$ since
$d\equiv3\bmod4$ gives $(-d/p)=(p/d)$ and
$4p\equiv-u^2\bmod d$ with $(u,d)=1$. Thus $-d$ is a fundamental
discriminant with $p$ inert. Use the
[specified-axis construction](unequal-delay.md#2-a-specified-axis-and-its-projected-binary-form)
at this $d$, using the new patch instead of the two rectangles there.
The class-group fiber and the completion argument use only
squarefreeness, inertness, $d\equiv3\bmod4$ and $d<p$. The coset
has index at most $2^{\omega(d)}=d^{o(1)}$, so
[Harcos and Michel, Theorem 2](https://users.renyi.hu/~gharcos/rankinselberg.pdf#page=3)
applies uniformly as $d\to\infty$. With the same multiplicity
argument there are $\gg_c h(-d)$ different types $X$. Indeed the
$2^{\omega(d)}$ completions of each class absorb the coset index
and each resulting type is counted at most four times. The patch
can be taken with $0<|\Re z|<1/2$ and $|z|>1$ to ensure the only
integral automorphisms of the projected form are $\pm I$.

By the projection formula (7) of that construction the shortest
nonzero projected squared norm is

$$
 \frac{2p}{\sqrt d\,\Im z}> c p^{3/4}.
$$

Thus the only primitive vectors of $X$ up to this threshold are
the two on the prescribed axis. The plane in $Y$ gives a primitive
representation of $d$, and $d_Y<d$. This proves the lower exponent
in (1), since $d\asymp\sqrt p$ and Siegel's bound gives
$h(-d)\ge p^{1/4-o(1)}$ uniformly.

**At $c_0$.** The lower estimate follows by using any fixed larger
threshold below $C$. To prove the upper estimate, use the notation
$d=d_X$, $e=d_Y$, $h=h_X$, $g$ the centered lift in (4) of
[the upper endpoint proof](unequal-sharp.md). Take $h>c_0p^{3/4}$.
At this threshold one still has $d>2\sqrt p$, but $g<h$ must be
checked separately.

If $h\le g$, then

$$
 c_0 p^{3/4}<\frac{4p}{\sqrt{3d}}+\frac d4 .
$$

First $d=O(p^{2/3})$ gives $d\ll\sqrt p$. Substitution then gives
$d=2\sqrt p+O(p^{1/4})$, by inverting the displayed inequality.
The two vectors in $Y$ of norms $e,d$ span a plane of determinant
$4p$, since $ed\le d^2<8p$. This plane is saturated, since the
determinant of its saturation is still a positive multiple of $4p$.

We record the multiplicity estimate for such a $Y$. For fixed
$d\asymp\sqrt p$, its two vectors have pairing $t$ with
$|t|<d$ and $t^2\equiv-4p\bmod d$. The root count is $p^{o(1)}$,
including at two since $(4p,d)\le4$. Each choice determines $e$
and the plane, with at most one saturated completion at index one.
Hence there are $p^{o(1)}$ possibilities for $Y$ per $d$.
By [the primitive multiplicity bound (4)](unequal-delay.md)
there are at most $h(-d)\le p^{1/4+o(1)}$ choices of $X$.
The total from $h\le g$ is at most $p^{1/2+o(1)}$.

If $g<h$, then $g=O(p^{3/4})<p$ and the transfer argument
through (7) of the upper endpoint proof still applies. In its
notation $H=(h-d/4)/p^{3/4}\ge c_0-o(1)$, so
$H^2\sqrt j\le C^2$ forces $j=1$. We retain the needed bounds
from (8), with $a\ge2-o(1)$. Indeed
$a\ge3H^2/4$ and
$a-a^2/H^2\ge M-2-o(1)>1/3.3$ for $2-o(1)\le a\le M$.
Consequently $b<3.3$, $0.7<z<0.82$, and (9) still holds.
The count for prime $r$ is therefore
$O(h_F p^{1/8}/\log p)$ by the same proof.

For composite $r$ take the least prime divisor $\ell$ as in
Section 3 of that proof. The corresponding vector gives

$$
 c_0p^{3/4}<h\le \frac{4p}{\sqrt{3d}}+O(p^{5/8}),
$$

so $d=2\sqrt p+O(p^{3/8})$. By (9) the vectors of norms $d,e$
span the plane of determinant $4p$ in $Y$, with at most
$p^{o(1)}$ possibilities per $d$ as above. For each choice there
are $O(p^{1/8})$ indices $r$ and the index-$r$ subplane containing
the primitive vector of norm $d$ is forced by (9).
[The completion count](fixed-planes.md#1-completion-labels)
gives at most $\tau(r^2)=p^{o(1)}$ choices for $X$.
This contributes at most $p^{1/2+o(1)}$ more pairs.
Both errors are $o(h_F p^{1/8}/\log p)$ by Siegel's bound.
This proves the middle line of (1) at the threshold itself.
