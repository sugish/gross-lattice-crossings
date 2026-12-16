# Approaching the cubic coefficient in growing residue classes

At the cubic scale, how does prescribing a residue affect the number of
candidates? We prove an upper bound for **all primes** at this threshold.
For the [explicit pairs of orders](delay-cubic-order.md) we get the same
order of magnitude on allowing nine prime factors. Neither assertion
assumes a prime-values conjecture.

## 1. Statements

Take $R=P^{1/8}$, $0\le\tau<\eta<1$, $0\le A<K$ fixed. Let $B\le R^\tau$
be squarefree with at most $w$ prime factors, $w$ fixed, including the
possibility $B=1$. Let $c$ be any unit modulo $4B$ with $c\equiv3\bmod4$.
All estimates below are uniform in $B,c$. Write

$$
 x_N=(48N/169)^{1/8},\qquad
 J(N,h)=\frac{CN^{3/4}-D_0\sqrt N-h-(11/6)x_N^3}{x_N^2},
 \qquad C=\sqrt{64/(13\sqrt3)},\quad D_0=4/(13\sqrt3).
$$

**Prime bound.** For the [maximum with unequal minima](unequal.md),

$$
 \#\{P<p\le2P:\ p\ \text{prime},\
 p\equiv c\bmod 4B,\ J(p,U(p))\le K R^\eta\}
 \ll \frac{R^{1+\eta}}{B(\log R)^2}. \tag{1}
$$

**Matching count with a relaxed discriminant.** Assume further

$$
 \eta-\tau>\frac8{9-0.1249}=0.90139829\ldots . \tag{2}
$$

Fix either $t=1$ or $t=-1$. Let $r\ge 24$ run over primes
$r\equiv-t\bmod4$, and $1\le j\le r$ over integers. Use

$$
 q=(13r^4+2r^2-3)/12,\quad m=r+t,\quad
 X_r=3q^2+mq-(m/2)^2,\quad N=X_r-4qj.
$$

Let $h_X$ be the first primitive excess of the explicit pair at $N$.
For some fixed $\kappa>0$, the number of **distinct** such integers
$P<N\le2P$ with

$$
 N\equiv c\bmod4B,\quad P^-(N)>R^\kappa,\quad\Omega(N)\le9,\quad
 A R^\eta<J(N,h_X)\le K R^\eta
$$

is $\asymp R^{1+\eta}/(B(\log R)^2)$. Here $P^-$ is the least prime
factor and $\Omega$ counts factors with multiplicity. For instance,
$\eta=0.91$, $\tau=0.005$ give an error $O(R^{-0.09})$ in the cubic
coefficient and a count of order $P^{191/800}/(B(\log P)^2)$.
We have weakened the [earlier explicit least-factor requirement](delay-cubic-attainment.md#1-moving-down-one-progression).
For composite $N$ we use only these orders, without asserting maximality.

**Example.** Among the primes in this window, the [exact equality
$23B(p)=8p+121$](../README.md) requires $p\equiv5\bmod23$ and
Section 2 forces $p\equiv3\bmod4$. Together this gives
$p\equiv51\bmod92$, which also suffices for equality at large primes.
Thus the count with nine factors applies with modulus parameter
$B=23$ and $c=51$ (take $w\ge1$ and $\tau>0$). For a composite input
this prescribes the residue alone and does not give an equality of maxima.
[Fixing the fourth coefficient](delay-residue23.md) reveals a further
restriction at this residue, excluding both $37/156$ and $89/156$.

The [quadratic sign count](delay-signs.md) handles an unbounded
number of prescribed local signs.

## 2. Reduction to short progressions

In (1), [the moving threshold argument](unequal-rare.md#2-the-third-term-and-a-moving-fourth-term)
forces $r\asymp R$ prime, $m=r+t$ with $t=\pm1$, and
$D\ll_K R^\eta$. The parity condition $1\equiv D-1\bmod2$ and
$D$ square modulo four give $D=4j$. Since $q$ is odd, $m\equiv2\bmod4$
would give an even discriminant. Thus $r\equiv-t\bmod4$ and
$p=X_r-4qj$ with $1\le j\ll_K R^\eta$.
In the explicit family $N=(169/48)r^8+O(r^6)$ and
[the first-excess calculation](delay-cubic-order.md#3-uniform-expansion) gives

$$
 J(N,h_X)=\frac43j-\frac{5t}6-\frac{13}{12}-\frac{20}{39}+O(1/r).
 \tag{3}
$$

Thus the same index bounds apply. For the lower bound restrict $r$ by
$1.1P\le(169/48)r^8\le1.9P$ and take $j/R^\eta$ in a closed
interval of positive length inside $(3A/4,3K/4)$. These choices suffice
by (3). Different $r$ have disjoint ranges for $N$ since the spacing
of the leading terms is $\gg R^7$, and $j$ determines $N$ injectively
at fixed $r$.

Write $g=(q,B)$. For **any** $B$, the congruence is soluble precisely if
$c\equiv X_r\bmod4g$, in which case $j$ lies in one class modulo $B/g$.
This follows by dividing $4qj\equiv X_r-c\bmod4B$ by $4g$.
For an interval of indices of length $\asymp R^\eta$ this leaves

$$
 H\asymp R^\eta g/B\quad\text{terms, with absolute step}\quad b=4qB/g.
 \tag{4}
$$

[Lean](../../../lean/GrossCrossings/Directional/DelayProgression.lean)
checks solubility, the period, the step, the exact count on an integer
interval and the coprimality implication below. The sieves and the
summation over primes are paper arguments.

Only progressions with $(X_r,4q)=1$ need be counted here.
Indeed $4\mid m$, $X_r\equiv3\bmod4$, and a common odd prime
would divide $m$ and $q$. Substituting $r^2\equiv1$ into $12q$
forces that prime to be three, which excludes both prime and rough
values in our range. Since $c$ is a unit, every remaining term is
coprime to $b$.

## 3. Counting rough values in one progression

Let $H$ distinct positive integers form a primitive progression of
absolute step $b$ as in (4), with maximum $O(R^8)$. For any fixed
sufficiently small $\kappa>0$, the count with $P^->R^\kappa$ is

$$
 \ll \frac{b}{\varphi(b)}\frac H{\log R}. \tag{5}
$$

Under (2) we have the reverse inequality up to a constant even with
$\Omega\le9$, for some such $\kappa$.

Here are the details using [Martin, §3, (10)–(18)](https://personal.math.ubc.ca/~gerg/papers/downloads/UBLAPPR.pdf#page=6).
Use $X=H$, $\rho(e)=\mathbf1_{(e,b)=1}$ and $y=H/(\log H)^5$.
Every divisibility remainder is at most one in absolute value. This
gives (12) since $\sum_{e\le y}\mu^2(e)3^{\omega(e)}\ll y(\log y)^2$
by counting ordered factorizations into three factors. Condition (10)
is immediate. For (11) the loss from primes dividing $b$ is at most
$\sum_{\ell\mid b}(\log\ell)/\ell\ll1+\log\log H$ by splitting at
$\log H$, Mertens' estimate and $b\le H^{O(1)}$. Thus $L=O(1+\log\log H)$
suffices. Uniformly for $\log z\asymp\log R$ with fixed comparison constants,

$$
 \prod_{\ell<z}\left(1-\frac{\rho(\ell)}\ell\right)
 \asymp \frac b{\varphi(b)\log R},
$$

since only boundedly many factors of $b$ exceed or equal $z$.
For (5) use (13) with the smaller level $R^{2\kappa}\le y$.

Under (2), the maximum is below $y^{8.8751}$ for large $R$.
Use the Greaves estimate (18) with nine factors, $\delta_9=0.1249$
from [Martin, Theorem 1](https://personal.math.ubc.ca/~gerg/papers/downloads/UBLAPPR.pdf#page=2).
The weight has positive main coefficient and the error tends to zero.
In Martin's notation $m_0=\max(V,(1-U)/2)>0$ and $U<1$.
The bounded nondecreasing weight can be positive only above $m_0$,
by taking the limit from above in (17). Thus at least a constant
times the right side of (5) have $P^->y^{m_0}$, which exceeds
$R^\kappa$ on taking $\kappa$ small enough. Here (18) counts repeated
prime factors only at and above $y^U$. Remove terms divisible by
$\ell^2$ for any prime $y^{m_0}<\ell<y^U$. There are
$O(H/y^{m_0}+y^U)=o(H/\log R)$ such terms by primitivity.
The remaining count uses full multiplicity.

## 4. Summing over the prime index

For the upper bound we need

$$
 \sum_{r\asymp R,\ r\ \mathrm{prime}}
 (q,B)\frac q{\varphi(q)} \ll_{w,\tau} R/\log R. \tag{6}
$$

For a divisor $s$ of $B$ coprime to six, restrict to $s\mid q$.
We claim that the sum of $q/\varphi(q)$ here is $\ll_{w,\tau} R/(s\log R)$.
Expand it over squarefree $a\mid q$ with weight $1/\varphi(a)$,
omitting factors at $6s$ at cost $O_w(1)$. Put
$\alpha=(1-\tau)/2$. For $a\le R^\alpha$, the restriction $as\mid q$
gives at most $4^{\omega(a)+w}$ reduced classes modulo
$as\le R^{1-\alpha}$ by the quartic root bound and CRT.
[Brun–Titchmarsh, Theorem 2](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3)
bounds the resulting sum by a constant times

$$
 \frac{R}{\varphi(s)\log R}
 \sum_{a\ge1}\frac{\mu^2(a)4^{\omega(a)}}{\varphi(a)^2}
 \ll_w\frac{R}{s\log R}.
$$

For modulus one use the prime number theorem. The tail per $r$ is
$O(R^{-\alpha/2+o(1)})$ by the divisor bound and $\varphi(a)\ge\sqrt a$
for $(a,6)=1$. The number of eligible $r$ is itself $O_{w,\tau}(R/(s\log R))$
by the same progression estimate with $a=1$. This proves the claim.
Now $(q,B)\le 6\sum_{s\mid B,\ (s,6)=1,\ s\mid q}\varphi(s)$
and $B$ has at most $2^w$ divisors, proving (6).

Use (4) and (5), enlarging the interval of $j$ to length $\asymp R^\eta$
if needed. Since $b/\varphi(b)\ll_w q/\varphi(q)$, (6) proves the two
upper bounds. Primes in $(P,2P]$ automatically pass this roughness test.
In particular (1) uses no lower sieve or assumption (2).

For the lower bound there are $\gg_{w,\tau} R/\log R$ prime indices in
the smaller interval in Section 2 with $(q,B)=1$ and $3\nmid m$.
Indeed, take $r\equiv-t\bmod4$ and $r\equiv t\bmod9$.
Then $q$ is odd and $q\equiv1\bmod3$, using
$12(q-1)=(r^2-1)(13r^2+15)$. Impose also $r\equiv1\bmod\ell$
at every prime $5\le\ell\le T$ for a large fixed $T$.
These conditions give one reduced class modulo a fixed $F$ and
exclude all such primes from $q$. For an interval of length $Y\asymp R$,
the [prime number theorem in fixed progressions](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/fixed%20progressions.pdf#page=2)
gives $(1+o(1))Y/(\varphi(F)\log R)$ primes there. Each $\ell>T$
dividing $B$ excludes at most four reduced classes modulo $F\ell$,
hence at most a fraction
$(8+o(1))/((1-\tau)(\ell-1))$ by Brun–Titchmarsh.
Choosing $T>2+32w/(1-\tau)$ leaves at least half the indices
for large $R$. For these indices every allowed $c$ is attained
by a progression with $g=1$. The lower bound in Section 3 and
distinctness in Section 2 finish the count.

The count with nine factors does not give a positive lower bound
in (1). Even with $B=1$, obtaining a prime at these distances for
unbounded prime indices would settle the
[third-coefficient liminf](unequal-prime-routes.md#1-one-progression-for-the-third-coefficient).
