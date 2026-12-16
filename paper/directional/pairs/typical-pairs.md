# Typical pairs and the high moments of first excesses

Research note. The one-lattice distribution used here is
[Pham, Theorem B(1)](https://arxiv.org/pdf/2611.18167v1#page=4),
a November 2026 preprint. See also [a derivation from EMMV](genus-transfer.md). The exceptional-pair and tail estimates
below do not use equidistribution. The lower bound for the high moments
uses the two completions in the [limit notes](../limits/README.md),
Sections 2 and 3. Throughout, $p$ tends to infinity through the primes.

## Statement

Choose $(X,Y)$ uniformly among the **ordered pairs of distinct types**
of maximal orders in $B_{p,\infty}$. Identify a type with its Gross lattice.
Write $d_X$ for its least positive **squared** norm and put

$$
h_X=h^+(X,Y)=\min\{n:r_X^*(n)>r_Y^*(n)\},\qquad
h_Y=h^+(Y,X),\qquad D_p=(2p)^{2/3}.
$$

The counts are of primitive vectors, with both signs. Let $U,V$ be
independent copies of the **square** of the shortest-vector length of
a Haar-random unimodular three-dimensional lattice. See [the explicit distribution](haar.md). Then

1. The probability that $(h_X,h_Y)\ne(d_X,d_Y)$ is $p^{-2/3+o(1)}$.
   In fact, the same estimate holds for the probability that **both**
   equalities fail.
2. $(h_X,h_Y)/D_p$ converges in distribution to $(U,V)$.
3. For any fixed real $a,b\ge0$ with $s=a+b>0$, put
   $M_p(a,b)=\mathbb E[(h_X/D_p)^a(h_Y/D_p)^b]$. Then

$$
\begin{aligned}
M_p(a,b)&\longrightarrow \mathbb E[U^a]\mathbb E[V^b] &&(s<9/2),\\
M_p(a,b)&=p^{s/3-3/2+o(1)} &&(s>9/2).
\end{aligned}
$$

At $s=9/2$ we have $M_p(a,b)=p^{o(1)}$. Its averages over primes in
$(R,2R]$ are bounded, but its upper limit is infinite. Thus it does
not converge. The [lower limit](critical-min.md) equals the Haar moment.
The stronger [expansion by planes](fixed-planes.md) identifies the
common fluctuation of all these moments at the critical degree.
The same subcritical convergence and supercritical exponent hold for
the $s$-th moment of either $\min(h_X,h_Y)/D_p$ or
$\max(h_X,h_Y)/D_p$, using the corresponding function of $(U,V)$.
The critical assertions hold for these two moments as well.

The conclusions also hold for two independent geometric supersingular
$j$-invariants, sampled uniformly or with weights proportional to
$1/|\operatorname{Aut}(E)|$, **conditioned on different Frobenius
orbits**. Sampling distinct geometric invariants alone does not suffice.

## 1. A collision at the first norm

Let $T_p$ denote the number of types. By the type-number formula in
[the directional paper, final section](../directional.tex),
$T_p=p/24+O_\epsilon(p^{1/2+\epsilon})$. The number of geometric
supersingular classes is $p/12+O(1)$, so only $O_\epsilon(p^{1/2+\epsilon})$
are fixed by Frobenius. An orbit has one or two members and the
automorphism weights are constant except possibly at $0,1728$.
Consequently each of the three laws on one type is within
$O_\epsilon(p^{-1/2+\epsilon})$ in total variation of the others.
Each type has probability comparable to $1/p$ under each law. The
probability of drawing the same type twice is $O(1/p)$, so conditioning
preserves the weak limits. For rare events we use the pointwise
comparability of the probabilities of pairs.

For a positive integer $d<p$ let $A(d)$ be the number of types representing
$d$ primitively. We have

$$
A(d)\le h(-d)\ll_\epsilon d^{1/2+\epsilon},
$$

with zero on the right when $-d$ is not an order discriminant. Indeed a
primitive Gross vector gives an optimal embedding of that order, and
there are at most its class number of types containing it. See
[Chevyrev and Galbraith, Section 4, before Lemma 6](https://arxiv.org/pdf/1301.6875#page=5)
and [Goren and Love, Proposition 3.6](https://arxiv.org/pdf/2307.16828#page=12).
Only existence is used here. The upper estimate for class numbers of
arbitrary imaginary quadratic orders follows from the fundamental
class number formula, $L(1,\chi)\ll \log(2\operatorname{cond}\chi)$
for primitive quadratic $\chi$ by periodicity and partial summation,
and the order formula
[Herrero, Menares and Rivera-Letelier, (2.17)](https://arxiv.org/pdf/2002.03232#page=13).
Its extra Euler factors are bounded by the divisor function of the conductor.

The projection bound in Section 3 of the directional paper gives
$d_X\le (9/4)p^{2/3}<p$ for all sufficiently large $p$. A nonempty
primitive shell below $p$ has exactly one sign pair. Indeed, for two
independent representatives of norm $d$ and inner product $t$, the
positive integers $(d-t)/2,(d+t)/2$ are both below $p$ and their
product is divisible by $p$, which is impossible. It follows that
$h_X\ne d_X$ exactly when $Y$ represents $d_X$ primitively. Conditional
on $X$, this event has probability $O_\epsilon(p^{-2/3+\epsilon})$.
Interchanging the roles proves the upper bound in part 1.

Both equalities fail exactly when $d_X=d_Y$. Grouping by this minimum,
the number of ordered pairs in this event is at least
$T_p^2/\lfloor(9/4)p^{2/3}\rfloor-T_p$ by Cauchy-Schwarz. This proves
the lower bound in part 1. Either marginal exceptional probability
also has this exponent.

Pham's theorem for the Gross lattice $\Lambda_E$, with the normalization
in (1.10), gives weak convergence of $d_X/D_p$ to $U$. Its normalization
is by $(2p)^{1/3}$ for lengths. Independent sampling, the conditioning
estimate above and part 1 now prove part 2. The two directions need not be
independent at any finite prime.

## 2. A bound on the number of types containing a plane

Let $P$ be an integral positive binary lattice of Gram determinant $4kp$
where $1\le k<p$. Assume it occurs **saturated** in at least one Gross
lattice. It occurs, with no saturation requirement on the new occurrence,
in at most

$$
\tau(k)
$$

types. Here $\tau$ counts positive divisors and $\omega$ counts distinct
prime factors.

First count saturated occurrences. Extend a fixed basis of $P$ to a
lattice basis. For its Gram matrix $G$ write $M=2pG^{-1}$ and $J$ for
the Gram matrix of $P$. As in [the limit notes, Section 1](../limits/README.md),

$$
 M=\begin{pmatrix}C&q\\q^t&2k\end{pmatrix},\qquad
 \det M=2p,\qquad \operatorname{adj}J=2kC-qq^t,
$$

where $M$ is even integral. For each prime $\ell\mid k$ at least one
coordinate of $q$ is a unit at $\ell$. Otherwise
$p=k\det C-q^t(\operatorname{adj}C)q/2$ would be divisible by $\ell$,
since $C$ has even diagonal. In particular a diagonal entry of $J$
is a unit at $\ell$.

For any other completion $q'$ the corresponding coordinate squares
agree modulo $4k$ and the coordinate products agree modulo $2k$.
If $\ell^e\Vert k$ is odd, the unit coordinate agrees up to sign
modulo $\ell^e$, since at most one of its sum and difference with
the other unit is divisible by $\ell$. The product fixes the second
coordinate with the same sign. At $2^e\Vert k$, $e\ge1$, the chosen
coordinate is odd. One of the sum and difference has 2-adic valuation
one, so the other is divisible by $2^{e+1}$. The product again suffices.
When $k$ is odd the two parities are already fixed. Thus there are at
most $2^{\omega(k)}$ choices of $q$ modulo $2k$. A change of $q$ by
$2kz$ is realized by congruence of $M$ by the matrix with block rows
$(I,0),(z^t,1)$, after which the identity for $\operatorname{adj}J$
fixes $C$. Congruent polar matrices give isometric Gross lattices and
therefore the same type. This proves the saturated bound.

Now an arbitrary occurrence has saturation $P'$ of index $r$ over $P$.
The plane determinant formula gives $4p\mid\det P'$, hence $r^2\mid k$.
Pull $P'$ back to $P\otimes\mathbb Q$. Integrality gives
$P\subseteq P'\subseteq P^\#$. At each $\ell\mid r$ a diagonal entry
of $J$ is a unit by the original saturated occurrence. Thus the
$\ell$-primary part of $P^\#/P$ is cyclic by Smith reduction. There is
at most one subgroup of order $r$ in this discriminant group. This
leaves at most one $P'$ per $r$, and the saturated bound for $k/r^2$
gives at most
$\sum_{r^2\mid k}2^{\omega(k/r^2)}=\tau(k)$ possibilities. This identity
is multiplicative. On a prime power of exponent $j$ the sum has
$\lceil j/2\rceil$ terms equal to two and one further term equal to
one when $j$ is even. We sometimes keep the weaker upper bound
$\tau(k)2^{\omega(k)}$ below.

## 3. A uniform tail bound

For sufficiently large $p$ and $3p^{2/3}\le H<p$ we claim

$$
\#\{(X,Y):X\ne Y,\ h_X>H\}
\ll_\epsilon p^\epsilon\left(\frac{p^4}{H^4}+\frac{p^2}{H^{3/2}}\right).
\tag{1}
$$

Take a shortest vector of $X$ of norm $d=d_X$ and a centered lift of
a shortest nonzero vector in its perpendicular projection, of norm $g$
after lifting. This pair spans a saturated plane. Its determinant is
$4kp$ for an integer $k\ge1$. The elementary estimates of
[the directional paper, Section 3](../directional.tex) apply to all
$d$ and give

$$
 d\le g\le \frac{4p}{\sqrt{3d}}+\frac d4,\qquad
 l\le \frac pk+\frac{d+g}{4}
$$

for some completing basis vector of norm $l$. We have $d\le H$.
If $g>H$ then $d<10(p/H)^2$. Both types represent $d$ primitively,
so the number of such pairs is at most
$\sum_{d<10(p/H)^2} A(d)^2\ll_\epsilon p^\epsilon(p/H)^4$.
The summation range is below $p$ for large $p$.

Otherwise $g\le H$. The two basis vectors are primitive and $Y$
represents both norms. Since $dg<p^2$, the transfer lemma gives the
same plane up to isometry in $Y$, possibly nonsaturated. Moreover
$l>H$, since otherwise three-norm rigidity would force equal types.
The displayed estimate gives $k<2p/H<p$.

For each $k$ the number of binary planes up to isometry is
$O_\epsilon((kp)^{1/2+\epsilon})$. Their norm polynomials have
discriminant $-16kp$. Removing the content $f$ reduces the count to
at most $\sum_{f^2\mid16kp}h(-16kp/f^2)$, with invalid discriminants
omitted. Section 2 bounds the number of pairs per plane by
$(\tau(k)2^{\omega(k)})^2\ll_\epsilon k^\epsilon$. No uniqueness of
the plane associated to a pair is necessary for this upper bound.
Summing over $k<2p/H$ gives
$O_\epsilon(p^{1/2+\epsilon}(p/H)^{3/2})$, proving (1).

## 4. The transition at total degree nine halves

Write $Z=\max(h_X,h_Y)/D_p$. By (1), the type count and the directional
bound $h_X,h_Y<p$, for $2\le t\ll p^{1/3}$ we have

$$
\Pr(Z>t)\ll_\epsilon p^\epsilon
 \left(p^{-2/3}t^{-4}+p^{-1}t^{-3/2}\right).
$$

The same estimate holds for either geometric sampling law. Integrating
against $s t^{s-1}$ from 2 to the endpoint and adding
$2^s\Pr(Z>2)$ gives

$$
\mathbb E[Z^s;\ Z>2]\ll_{\epsilon,s}p^\epsilon
\left(p^{-2/3}+p^{s/3-2}+p^{-1}+p^{s/3-3/2}\right).
\tag{2}
$$

Endpoint logarithms are absorbed by changing $\epsilon$. This tends to
zero for $s<9/2$. On $Z\le2$ one can use a bounded continuous truncation,
since $d_X/D_p,d_Y/D_p\le9/(4\cdot2^{2/3})<2$. Thus the weak limit has
both coordinates below 2, and (2) gives convergence of the stated
moments. For $s\ge9/2$, (2) gives the claimed upper exponent.

For the lower bound, Sections 2 and 3 of the limit notes give at least

$$
h(-96p)/16-O(1)
$$

**unordered** pairs with **both** $h_X,h_Y>p/6$. Indeed, take the
$h(-96p)/8$ proper classes with unit-value residue 23 modulo 24,
discard the bounded number having minimum below 192, and allow for two
orientations. Each plane admits two inequivalent completions. On each
side the vectors below $p/6$ generate exactly that plane, so both
primitive counts agree there and different unoriented plane classes
give different pairs. Since $p/6$ is not an integer there is no
endpoint ambiguity. This uses only the lower construction, not the
full count of pairs late in at least one direction.

By [Herrero, Menares and Rivera-Letelier, (2.8)](https://arxiv.org/pdf/2002.03232#page=11)
and the class number upper bound, $h(-96p)=p^{1/2+o(1)}$. Hence the
event that **both** directions exceed $p/6$ has probability
$p^{-3/2+o(1)}$ by (1) and this construction. Each such pair contributes
at least a constant times $p^{s/3}$ to the integrand of any of the stated
moments. This proves the lower exponent. Bounded truncation gives the
additional lower-limit assertion at $s=9/2$.

## 5. Critical prime averages

Write $\mathcal P_k(p)$ for the number of integral positive binary
lattices of determinant $4kp$ up to isometry, whether or not they
admit a completion. For large $R$, uniformly in
$1\le k\le 2R^{1/3}$,

$$
\frac1{\pi(2R)-\pi(R)}\sum_{R<p\le2R}\mathcal P_k(p)
  \ll \sqrt{kR}\,\tau(4k).
\tag{3}
$$

Indeed, count all reduced matrices with entries $A,u,C$ satisfying

$$
 AC-u^2=4kp,\qquad 2|u|\le A\le C .
$$

Then $A\le U=\sqrt{32kR/3}<R^{3/4}$. For fixed $A,u$ the congruence
$4kp\equiv-u^2\bmod A$ either has no solution or determines one
residue class modulo $q=A/\gcd(A,4k)$. It must be a unit class to
contain such a prime, since $q<R$. By the
[Brun–Titchmarsh inequality, Montgomery and Vaughan, Theorem 2](https://doi.org/10.1112/S0025579300004708)
there are $O(R/(\varphi(q)\log R))$ such primes, with the same bound
for $q=1$ by the prime number theorem. Each determines $C$. There
are at most $2A$ choices for $u$, and with $f=\gcd(A,4k)$ we have

$$
 \sum_{A\le U}\frac{A}{\varphi(A/\gcd(A,4k))}
 \le\sum_{f\mid4k}f\sum_{q\le U/f}\frac q{\varphi(q)}
 \ll U\tau(4k).
$$

Here $\sum_{q\le Q}q/\varphi(q)\ll Q$ follows by expanding
$q/\varphi(q)=\sum_{j\mid q}\mu^2(j)/\varphi(j)$ and using the
convergent product $\prod_\ell(1+1/(\ell(\ell-1)))$ over primes.
This proves (3).

To apply it, set $s=9/2$ and use the tail integration in Section 4.
The $g>H$ contribution alone is $O_\epsilon(p^{-1/2+\epsilon})$ by
the first term of (1). More precisely this integrates, at each
threshold $H=tD_p$, the count of pairs satisfying $g>H$ at that
threshold. For the other contribution retain the plane sum before
estimating it. Put $L_k=(\tau(k)2^{\omega(k)})^2$. For $t\ge2$,
in either direction the case $g\le tD_p<h_X$ requires
$k<2p/(tD_p)$, hence $k<2R^{1/3}$ for $p\in(R,2R]$.
For each $k$ its probability is at most
$O(p^{-2}L_k\mathcal P_k(p))$, supported on
$t<2p/(kD_p)$. Integrating this bound, including the endpoint term
at 2, gives the total contribution

$$
 \ll p^{-1/2}\sum_{k<2R^{1/3}}
         k^{-9/2} L_k\mathcal P_k(p).
\tag{4}
$$

By (3) its average over these primes is at most a constant times
$\sum_{k\ge1} k^{-4} L_k\tau(4k)<\infty$. The bounded part $Z\le2$
costs at most $2^s$. This proves bounded critical averages for $Z$
and therefore for all the stated critical moments.

On the other hand, [Brink, Moree and Osburn, Theorem 3.1](https://arxiv.org/pdf/1003.1094#page=6)
applied with $\Delta=-24$, $c=1$ and modulus $24$ gives

$$
 \limsup_{\substack{p\to\infty\\p\equiv1\bmod24}}
 \frac{L(1,\chi_{-24p})}{\log\log p}\ge e^\gamma/3 .
$$

Here $-24$ is fundamental, $p^*=p$, and the two local factors are
$1-1/2$ and $1-1/3$. The order and fundamental class number formulas give
$h(-96p)=2h(-24p)=2\sqrt{24p}\,L(1,\chi_{-24p})/\pi$ for $p>3$.
At $s=9/2$ the lower construction of Section 4 bounds each moment
from below by a fixed positive multiple of
$(h(-96p)-O(1))/\sqrt p$. This proves unbounded upper limit along
the indicated progression.

## 6. Degree counts

Let $J(X,Y)$ be the first degree with unequal geometric endomorphism
counts. By [the recognition paper, Proposition 2.1](../../recognition/sharp-recognition.tex),

$$
 J(X,Y)=\left\lceil\frac{\min(h_X,h_Y)}4\right\rceil .
$$

Thus $4J(X,Y)/D_p$ converges in law to $\min(U,V)$, with the same
moment ranges, critical nonconvergence and high-moment exponent.
Indeed the rounding error on this scale is at most $3/D_p$, so it
vanishes on bounded intervals
and leaves both the tail estimate and the lower construction valid.
The scale of a typical pair is $p^{2/3}$ even though the sharp worst
case is linear. This distribution samples two types at each prime.
It is a different statistic from the distribution over primes of the
maximum $B(p)/p$.
