# When only one first excess is delayed

Use the [three sampling laws and notation](typical-pairs.md) for ordered
pairs of distinct maximal-order types at a prime $p$. The squared
minimum of $X$ is $d_X$, its first strict excess over $Y$ in primitive
counts is $h_X$, and $D_p=(2p)^{2/3}$. Put

$$
 E=\{d_Y<d_X<h_X\},\qquad B=\{h_X>d_X,\ h_Y>d_Y\}.
$$

All assertions concern large primes. At each positive norm below $p$ a nonempty shell
consists of one sign pair, even if we include imprimitive vectors.
Thus $B$ is exactly the event $d_X=d_Y$. On $E$ we have $h_Y=d_Y$,
and $Y$ represents $d_X$ primitively. The reverse of $E$ gives the
only other way exactly one equality can fail.

**Theorem.** For each of the three laws,

$$
 \Pr(E)\asymp p^{-2/3},\qquad \Pr(B)\asymp p^{-2/3}.
 \tag{1}
$$

In fact the first lower bound still holds with
$d_X\in[p^{2/3},(21/20)p^{2/3}]$, $2d_X/5\le d_Y\le 11d_X/12$ and
$h_X\ge 6d_X/5$. In particular neither kind of delay is negligible
among exceptional pairs.

For unequal minima, $\max(h_X,h_Y)\ll p^{3/4}$. For every fixed
$2/3<\beta<3/4$,

$$
 \#\{(X,Y)\in E:h_X>p^\beta\}=p^{6-7\beta+o(1)}.
 \tag{2}
$$

In particular the maximum over unequal minima is $p^{3/4+o(1)}$.
For every fixed $s>0$ the conditional moment satisfies

$$
 \mathbb E\left[(h_X/D_p)^s\mid E\right]
       =p^{\max(0,(s-7)/12)+o(1)}.
 \tag{3}
$$

These exponents also hold with $E$ replaced by the event of exactly
one delay and $h_X$ by $\max(h_X,h_Y)$ in (3). The critical order
here is seven. At seven the assertion is subpower growth only.
The order $9/2$ for [unconditional moments](fixed-planes.md) comes
from a different part of the sample.

Conditioning only on $d_X\ne d_Y$ gives a third critical order,
**fifteen**. Below fifteen the moment of $h_X/D_p$ tends to the Haar
moment. Above fifteen it is $p^{(s-15)/12+o(1)}$. At fifteen it is
$p^{o(1)}$. The same conclusions hold for the maximum of the two
normalized excesses, with the corresponding Haar moment.
Section 6 gives the mixed moments and the pointwise constraint
$h_X^2 h_Y\ll p^2$ on $E$.

**Inputs and scope.** The [one-lattice equidistribution theorem of
Pham](https://arxiv.org/pdf/2611.18167#page=4) describes successive
minima of a single type. We need a conditional count of two types
sharing a specified norm. The proof of (1) uses equidistribution on
the modular curve for a coset of a subgroup of the quadratic class
group. The tail argument in Sections 4–5 does not use either
equidistribution theorem. We make no claim of priority.

## 1. Multiplicities and two elementary averages

Let $A_p(d)$ count types representing $d$ primitively and $B_p(d)$
count types of minimum $d$. For $d<p$ and $A_p(d)>0$,

$$
 h(-d)/2\le A_p(d)\le h(-d).
 \tag{4}
$$

Here $h$ denotes the proper class number, zero for invalid discriminants.
Indeed the primitive representation is an optimal embedding of the
order of discriminant $-d$ by
[Goren and Love, Proposition 3.6](https://arxiv.org/pdf/2307.16828#page=12).
The prime $p$ is inert, since it is unramified and cannot split in an
embedded field. The order is maximal at $p$. By
[Chen and Xue, Corollaries 2.6 and 2.7](https://sxzz.whu.edu.cn/html/2022/2/20220203.htm)
the reductions give exactly $h(-d)$ distinct geometric supersingular
invariants admitting the embedding. Each type has one or two such
invariants by the Frobenius-orbit description.

Put $R=p^{2/3}$ and

$$
 \mathcal D=\{R\le d\le 21R/20:\ d\equiv3\bmod4,\ d\text{ squarefree},
                  \ (-d/p)=-1\}.
$$

We will use

$$
 \sum_{d\le 3R}h(-d)^2\ll R^2,\qquad
 \sum_{d\in\mathcal D}h(-d)\gg R^{3/2}.
 \tag{5}
$$

Here are details to account for the inertness condition varying with
$p$. Write $\chi_{-d}(n)=(-d/n)$ using Kronecker symbols. For valid
discriminants the [order class number formula](fixed-planes.md)
gives $h(-d)\asymp\sqrt d L(1,\chi_{-d})$. Truncate this $L$-value
at $N=\lfloor R^{2/3}\rfloor$ with uniform error
$O(R^{1/2}\log(2R)/N)=o(1)$ by the
[Pólya–Vinogradov inequality, Theorem 3.7](https://tigerweb.towson.edu/akumchev/distributionofprimesnotes.pdf#page=49).
As in the [prime average lemma](critical-max.md#prime-average), for
$1\le Z\le N$,

$$
 \sum_{1\le d\le 3R}
 \left|\sum_{Z<n\le N}\frac{(-d/n)}n\right|^2
 \ll R\frac{\log(2Z)}{Z}+N\log(2N).
$$

The sum over all integers $d$ is permissible for this nonnegative
majorant. Indeed for $nn'$ nonsquare the character in $d$ is
nonprincipal of modulus at most $8nn'$ up to a constant sign.
Summing the Pólya–Vinogradov bound with weights $1/(nn')$ gives
the second term. For square products write $n=j u^2,n'=j v^2$
with $j$ squarefree. Their weights sum to
$O(\sum_{j\ge1}j^{-2}\min(1,j/Z))$. Taking $Z=1$ proves the first
part of (5), allowing for the term at one. Taking
$Z=(\log R)^4$ makes the replacement by the sum up to $Z$ cost
$o(R)$ in absolute first moment by Cauchy–Schwarz.

In that short sum impose inertness by $(1-(-d/p))/2$ and squarefreeness
by $\sum_{v^2\mid d}\mu(v)$. For terms with the character at $p$,
and for the untwisted terms with $n$ nonsquare, the sum over $d$ is

$$
 \ll R^{1/8}\sqrt{pn}\log(2pn)+R^{7/8}=o(R/\log R)
 \qquad(n\le Z).
$$

Indeed $v>R^{1/8}$ costs $O(R^{7/8})$ by counting multiples.
For smaller odd $v$ put $d=v^2 a$. If a common factor makes the
character zero there is nothing to bound. Otherwise impose
$a\equiv3\bmod4$ with the two characters modulo four. In the twisted
case the factor at $p>Z$ stays nonprincipal. In the untwisted
nonsquare case either a nonprincipal odd factor remains or the
character at two has conductor eight, also after the twist modulo
four. Apply Pólya–Vinogradov. Since $p=R^{3/2}$ these bounds suffice
after summing with weights $1/n$. Untwisted square terms are
nonnegative, and $n=1$ alone contributes $\gg R$ since the odd
squarefree integers in the indicated class have density
$\frac14\prod_{q>2}(1-q^{-2})$ in the integers, by the same
Möbius expansion. This proves (5).

## 2. A specified axis and its projected binary form

For every $d\in\mathcal D$ we claim

$$
 B_p(d)\gg h(-d),\qquad A_p(d)-B_p(d)\gg h(-d).
 \tag{6}
$$

In the first bound we can require every primitive vector away from
the axis to have norm at least $6d/5$. In the second bound we can
require the minimum to be between $2d/5$ and $11d/12$.

Take a primitive positive form $F=[k,W,b]$ of discriminant $-d$.
With $C=\left(\begin{smallmatrix}2k&W\\W&2b\end{smallmatrix}\right)$
and $z=(v,u)^t$, a polar matrix

$$
 M=\begin{pmatrix}C&z\\ z^t&2c\end{pmatrix},\qquad
 dc=p+bv^2-Wuv+ku^2
$$

has determinant $2p$ and is positive definite. When $c$ is integral
it gives a Gross lattice with Gram matrix $\operatorname{adj}M$ and
third basis vector of norm $d$, by the
[matrix description](../limits/README.md). Write $\xi$ for the first
two vector coordinates. Completing the square in the last coordinate
gives the projected squared norm

$$
 \frac{2p}{d}\xi^t(\operatorname{adj}C)\xi
 =\frac{4p}{d}(b\xi_1^2-W\xi_1\xi_2+k\xi_2^2).
 \tag{7}
$$

The last binary polynomial is properly equivalent to $F$. A centered
lift adds at most $d/4$.

For a unit value of $F$ modulo $d$ take its square class in
$(\mathbb Z/d)^\times/((\mathbb Z/d)^\times)^2$. Such values exist and
all give the same class, a homomorphism on proper classes by the
unit-value argument of [fixed planes, Section 2](fixed-planes.md).
We need the fiber of $-p$. It is nonempty. Indeed choose an odd prime
$a\equiv-p\bmod d$. Quadratic reciprocity gives
$(-d/a)=(a/d)=(-p/d)=1$, using $d\equiv3\bmod4$ and
$(-d/p)=(p/d)=-1$. A middle coefficient $t$ odd with
$t^2\equiv-d\bmod a$ gives the form $[a,t,(t^2+d)/(4a)]$.
Thus the fiber is a coset of index at most $2^{\omega(d)}=d^{o(1)}$.

For each class in this fiber there are exactly $2^{\omega(d)}$
choices of $z\bmod C\mathbb Z^2$ giving integral $c$. To see this,
reduce at every $q\mid d$. The quotient is the product of the lines
$\mathbb F_q^2/\operatorname{im}C$, by squarefreeness and $\det C=d$.
The polynomial $bv^2-Wuv+ku^2$ descends to each line because
$(\operatorname{adj}C)C=dI$. It is nonzero there and its unit values
lie in the required square class. There are exactly two local roots
of the equation with value $-p$, and CRT gives the count.

Use [Harcos and Michel, Theorem 2](https://users.renyi.hu/~gharcos/rankinselberg.pdf#page=3)
on the indicated coset. Here $-d$ is fundamental, the modular curve
has level one and the index is $o(d^{1/23042})$. The form corresponds
to the CM point $(-W+i\sqrt d)/(2k)$, by the usual form-ideal
correspondence and complex multiplication. Inversion of the class
group action does not change the coset criterion. The theorem is
uniform in the subgroup and its translate. In each of the two open
rectangles in the modular domain

$$
 1/8<\Re z_{\rm CM}<1/4,\qquad
 11/10<\Im z_{\rm CM}<3/2
 \quad\text{or}\quad
 3<\Im z_{\rm CM}<4
$$

a positive proportion of the coset lies there for all sufficiently
large $d$, by testing a continuous function supported inside the
rectangle. These are strictly reduced forms with $0<|W|<k$. The
first basis vector is the unique shortest up to sign. A reflection
fixing it would require $k\mid W$, so the only integral
automorphisms are $\pm I$.

For $y=\Im z_{\rm CM}$, the least projected squared norm divided by
$d$ is $2p/(d^{3/2}y)$ by (7). In the lower rectangle this exceeds
$6/5$ since $d\le21R/20$. In the higher rectangle it is between
$2/5$ and $2/3$, so no vector has norm below $2d/5$ and a centered
lift has norm at most $11d/12$.

Finally there is bounded multiplicity, including the choices of $z$.
An isometry of the Gross lattices takes the third vector to itself
up to sign in the two bases, by uniqueness at $d<p$. On polar
matrices this gives congruence by a matrix with block rows
$(U,0),(w^t,\epsilon)$, where $U\in\mathrm{GL}_2(\mathbb Z)$,
$\epsilon=\pm1$. Thus $C$ changes to $UCU^t$ and $z$ to
$U(Cw+\epsilon z)$. At most two proper classes can give the same
unoriented form, and within one representative at most two residue
vectors are identified since $U=\pm I$. The factor $2^{\omega(d)}$
from the choices of $z$ cancels the possible loss in the size of
the coset. This proves (6).

## 3. Counting the two kinds of delay

The exact ordered counts are

$$
 |E|=\sum_d B_p(d)(A_p(d)-B_p(d)),\qquad
 |B|=\sum_d B_p(d)(B_p(d)-1).
$$

The sums need only $d\le(9/4)R$ by the first-minimum bound.
The upper estimates follow from (4)–(5). For the first lower bound use
(6) and $\sum_{d\in\mathcal D}h(-d)^2\gg R^2$ by (5) and Cauchy–Schwarz.
The strengthened restrictions in (1) follow by pairing the first
rectangle with the second. The only primitive vectors on the axis
are the two generators, and their counts cancel. For $B$ use
$\sum B_p(d)^2\ge T_p^2/\lfloor (9/4)R\rfloor$ with $T_p\sim p/24$
types, then subtract $T_p$. Each ordered pair has probability
comparable to $p^{-2}$ in every sampling law. This proves (1).

## 4. A cutoff and a counting bound for unequal minima

Let $5R\le H<p$, $K=p/H$, and
$\mathcal N_p(H)=\#\{(X,Y)\in E:h_X>H\}$. We claim

$$
 \mathcal N_p(H)\ll_\epsilon p^\epsilon K^7/p,\qquad
 \mathcal N_p(H)=0\quad(H\ge 3p^{3/4}).
 \tag{8}
$$

Throughout this count $h_Y=d_Y\ll K^2$. Write $s=d_Y<d=d_X$
and let $e$ be the second squared minimum of $X$. In $Y$ the two
primitive vectors of norms $s,d$ are independent, since proportional
primitive vectors have equal norm. Thus $d^2>sd\ge 4p$.

**Case $e\ge H$.** By [fixed planes, (7)](fixed-planes.md),

$$
 H\le e\le 4p/\sqrt{3d}+d/4.
$$

As $d\le H$ this gives $s<d<10K^2$, hence $H<\sqrt5\,p^{3/4}$.
In $Y$ the two vectors give a plane

$$
 sd=t^2+4pj,\qquad |t|\ll K^2,\qquad 1\le j\ll K^4/p.
$$

For each $j,t$ there are $O_\epsilon(p^\epsilon)$ possibilities
for $(s,d)$ by factoring the right hand side. We do not know that
this plane occurs saturated anywhere. If its saturation in $Y$ has
index $r$, then $r^2\mid j$. There are at most
$\sigma(r)=\sum_{v\mid r}v$ overlattices of index $r$, by duality
and Hermite normal form in dimension two. Each integral possibility
has determinant $4p(j/r^2)$, so at most $\tau(j/r^2)$ types complete
it as a saturated plane by [typical pairs, Section 2](typical-pairs.md).
Here $j<p$ for large $p$. An inadmissible plane contributes zero. For the others use $2^{\omega(j/r^2)}\le\tau(j/r^2)$, where $\tau$ counts divisors. With
$J_0\ll K^4/p$ denoting the upper cutoff on $j$,

$$
 \sum_{j\le J_0}\sum_{r^2\mid j}\sigma(r)
 \le J_0\sum_{r\le\sqrt{J_0}}\frac{\sigma(r)}{r^2}
 \ll_\epsilon p^\epsilon J_0 .
$$

There are at most $A_p(d)\ll_\epsilon p^\epsilon K$ choices for $X$.
Combining these bounds, with smaller epsilons in the intermediate
steps, gives $O_\epsilon(p^\epsilon K^7/p)$ pairs.

**Case $e<H$.** By [fixed planes, Section 4](fixed-planes.md) the
first two vectors span a saturated plane $P$ in $X$, transferred
isometrically to $Y$, with $\det P=4kp$ and $k<2K$. Write $P'$ for
its saturation in $Y$ and $r=[P':P]$, so $r^2\mid k$. The squared
height outside $P'$ is at least $pr^2/k>H/2>d$, by the determinant
ratio. A shortest vector $z$ of $Y$ therefore lies in $P'$ but
outside $P$, whose minimum is $d$. Let $m$ be the order of $z$
in $P'/P$. Then $2\le m\le r$. Since $z$ is primitive in $Y$,
$P\cap\mathbb Q z=\mathbb Z mz$. Thus $mz$ is primitive in $P$,
hence in $X$, and imprimitive in $Y$. If $m^2s\le H$ the sign-pair
uniqueness in $Y$ would force $h_X\le m^2s$, a contradiction.
By binary reduction in $P'$,

$$
 s\le\frac{4}{r}\sqrt{\frac{kp}{3}},\qquad
 H<m^2s\le\frac{4r}{\sqrt3}\sqrt{kp}
 \le\frac{4k}{\sqrt3}\sqrt p.
$$

Consequently $H<3p^{3/4}$,
$r\gg\sqrt p/K^{3/2}$ and $s\ll K^2$.

Now put $j=k/r^2$. The number of possible $P'$ up to isometry
is $O_\epsilon(p^\epsilon\sqrt{pj})$, including all contents, by
[typical pairs, Section 3](typical-pairs.md). For each there are at
most $\sigma(r)$ sublattices of index $r$, and at most
$\tau(k)\tau(j)$ choices of the two saturated completions for
$P\subset X$ and $P'\subset Y$. Thus the count is

$$
 \ll_\epsilon p^\epsilon
  \sum_{r\gg\sqrt p/K^{3/2}}r\sum_{j<2K/r^2}\sqrt{pj}
 \ll_\epsilon p^\epsilon\sqrt p K^{3/2}
    \sum_{r\gg\sqrt p/K^{3/2}}r^{-2}
 \ll_\epsilon p^\epsilon K^3.
$$

When the count is nonzero $p\ll K^4$ by the cutoff just proved.
This proves (8). Applying the bound $h_Y\ll K^2$ as $H$ increases
to $h_X$, and using $h_Y\le(9/4)R$ for $h_X\le5R$, gives
$h_X^2h_Y\ll p^2$ on $E$. For unequal minima outside $E$ and its
reverse both excesses are at most $(9/4)R$.

## 5. A matching lower exponent throughout the tail

Fix $2/3<\beta<3/4$, set $H=p^\beta$ and $K=p/H$, and choose a fixed
$0<\eta<3/4-\beta$. Put $L=Kp^{-\eta}$ and $J=L^4/p$, so $J\to\infty$.
We will construct pairs counted by $\mathcal N_p(H)$ with

$$
 s=d_Y>L^2p^{-\eta/2},\qquad
 2L^2\le d=d_X\ll L^2p^{\eta/2}.
 \tag{9}
$$

We use two elementary estimates. For $a\ge1$ the number of roots of
$t^2\equiv v\bmod a$ is at most
$2^{1+\omega(a)}\sqrt{\gcd(a,v)}$. Indeed a zero right hand side
modulo a prime power contributes at most its square root. Otherwise
the valuation must be even, say $2b$, and removing the square leaves
at most two unit roots (four at two) with at most $\ell^b$ lifts for
the prime $\ell$. Also, for any positive $v$,

$$
 \sum_{a\le U}\sqrt{\gcd(a,v)}
 \le U\sum_{\nu\mid v}\nu^{-1/2}.
$$

For each integer $J\le j\le2J$, take the completable planes of
content one and determinant $4jp$. Their number of proper classes is

$$
 \frac{h(-16jp)}{2^{\omega(j)+1}}\gg_\epsilon p^{-\epsilon} L^2
$$

by [fixed planes, Sections 1–2](fixed-planes.md) and the
[Siegel bound for orders, (2.8)](https://arxiv.org/pdf/2002.03232#page=11).
We have $2\le j<p$ for all sufficiently large $p$. Represent such a
plane in a reduced basis by diagonal entries $s,d$ and pairing $t$,
where $2|t|\le s\le d$. For $s\le U=L^2p^{-\eta/2}$,
the congruence $t^2\equiv-4pj\bmod s$ and the two estimates above
allow $O_\epsilon(p^\epsilon U)$ pairs $(s,t)$, including the
possible double endpoint. These determine $d$. Discarding them
leaves at least $L^2p^{-o(1)}$ proper classes per $j$, taking
$\epsilon$ sufficiently small compared to $\eta$. For those retained,

$$
 2\sqrt{pj}\le d=\frac{4pj+t^2}{s}\le\frac{4pj}{s}+\frac{s}{4}
 \ll L^2p^{\eta/2}.
$$

Here $s\le4\sqrt{pj/3}$. We obtain (9) and $d=o(H)$, $d=o(p/j)$,
the last since $L^6p^{\eta/2}/p^2\to0$. Select a saturated completion
$Y$ for each plane. By [fixed planes, Section 3](fixed-planes.md),
reduction is strict, $s<d$ are the first two squared minima of $Y$,
and the vectors up to $d$ recover the entire plane. In particular
$d$ is represented primitively. A type $Y$ arises from only one $j$
and at most two proper classes. This produces at least
$J L^2 p^{-o(1)}$ distinct choices for $Y$.

For each such $Y$, there are at least $Lp^{-o(1)}$ types $X$
representing $d$ primitively, by (4) and the same Siegel bound.
Exclude those with any independent vector of norm at most $H$.
Indeed project along the primitive vector of norm $d$, choose a
shortest nonzero projected vector and center a lift. Its plane
with the first vector is saturated, since the shortest projection
is primitive in the quotient. If a competitor of norm at most $H$
exists, the projection has squared norm at most $H$. Thus, writing
$t$ for the centered pairing, the plane has determinant $4pj'$ with

$$
 1\le j'\le dH/(4p),\qquad 2|t|\le d,\qquad
 t^2\equiv-4pj'\pmod d .
$$

Each $j',t$ determines the Gram matrix and admits at most $\tau(j')$
completions. Since $\gcd(4pj',d)\le 4\gcd(j',d)$, the two elementary
estimates, this time summing over $j'$, bound the exclusions by

$$
 O_\epsilon(p^\epsilon dH/p)
 =O_\epsilon(p^\epsilon Lp^{-\eta/2}).
$$

This is negligible. Each remaining $X$ has minimum $d$, and its
only primitive vectors through $H$ are the two at $d$. Both counts
there agree with $Y$, so $h_X>H$ and $X\ne Y$. This gives

$$
 \mathcal N_p(H)\ge J L^3 p^{-o(1)}
       =p^{6-7\beta-7\eta-o(1)} .
$$

Take the lower limit of the logarithm divided by $\log p$, then
let $\eta$ decrease to zero. With (8) this gives (2). Letting
$\beta$ increase to $3/4$ gives the lower exponent for the maximum.

## 6. Mixed moments

Write $x=h_X/D_p$, $y=h_Y/D_p$. For fixed $a,b\ge0$,

$$
 \mathbb E[x^a y^b\mid E]
 =p^{\max(0,(a-2b-7)/12)+o(1)} .
 \tag{10}
$$

Indeed (1) and (8) imply for $t\ge5$ that
$\Pr(x>t\mid E)\ll_\epsilon p^\epsilon t^{-7}$, vanishing for
$t\gg p^{1/12}$. On $E$, $y\ll\min(1,x^{-2})$. Integrating this
tail with exponent $a-2b$ when positive proves the upper bound,
absorbing any logarithm at equality. The rectangles in Section 2
give a positive constant lower bound. When $a-2b>7$, (9) and the
construction give

$$
 \mathbb E[x^a y^b\mid E]\gg
 p^{(a-2b-7)(\beta-2/3)-(7+5b/2)\eta-o(1)}.
$$

Let $\eta$ decrease to zero and then $\beta$ increase to $3/4$.
This proves (10) and hence (3).

For unequal minima only, set $\Delta=\max(a,b)-2\min(a,b)$. Then

$$
 \mathbb E[x^a y^b\mid d_X\ne d_Y]=
 \begin{cases}
 \mathbb E[U^a]\mathbb E[V^b]+o(1)&\Delta<15,\\
 p^{o(1)}&\Delta=15,\\
 p^{(\Delta-15)/12+o(1)}&\Delta>15 ,
 \end{cases}
$$

where $U,V$ are independent Haar squared minima. Off the two
one-sided delay events the normalized minima are bounded and
converge in law by [typical pairs](typical-pairs.md), since we have
removed events of probability tending to zero. Their contribution
therefore tends to the positive Haar moment. The other two
contributions follow by multiplying (10) and its reverse by the
respective probabilities $\asymp p^{-2/3}$. This shifts the critical
exponent from seven to fifteen. The same calculation for $\max(x,y)^a$
uses $x$ on $E$, $y$ on its reverse. For $\min(x,y)^a$ the Haar
limit holds at every fixed order, since the smaller first excess
equals the smaller minimum whenever the two minima differ.
