# Two simultaneous bounds near one sixth

Use $B(p)$ for the unrestricted maximum and $U(p)$ for the
maximum over ordered pairs with unequal minima. Write

$$
 C=\sqrt{64/(13\sqrt3)},\qquad
 \Delta(p)=Cp^{3/4}-U(p),\qquad
 \mathcal A_c(P)=
 \{P<p\le2P:\ p\text{ prime},\ (B(p)/p-1/6)\log p<c\}.
$$

**Theorem.** For every fixed $\theta>77/120$ there is
$\delta=\delta(\theta)>0$ such that

$$
 \#\{P<p\le2P:\ p\text{ prime},\ \Delta(p)>P^\theta\}
 \ll_\theta P^{1-\delta}.
 \tag{1}
$$

Consequently for every fixed $c>0$,

$$
 \#\{p\in\mathcal A_c(P):\Delta(p)\le P^\theta\}
 \sim |\mathcal A_c(P)|=P^{1-o(1)}.
 \tag{2}
$$

Both conclusions are unconditional. Indeed (2) follows from (1)
and [the all-interval count, equation (1)](../spectrum/all-primes.md).
A logarithmic saving in (1) alone would not suffice for this transfer.

## 1. Short intervals with a power saving in the exceptional set

Fix $2/15<\alpha<1/2$ and $0<a<b$. Put $H=\lfloor X^\alpha\rfloor$.
For some $\eta>0$ depending on $\alpha$, all but
$O_{a,b,\alpha}(X^{1-\eta})$ integers $n\in[aX,bX]$ have a prime in
$(n,n+H]$.

**Deduction from the literature.** This prime estimate follows from
[Gafni–Tao, Theorem 1.2, equation (1.7)](https://arxiv.org/pdf/2505.24017#page=5).
Take $2/15<\alpha'<\alpha$. In their notation $A(\sigma)\le30/13$
by [their Table 1 and (1.4)](https://arxiv.org/pdf/2505.24017#page=3),
and $\limsup_{\sigma\to1^-} A(\sigma)\le0$.
Thus the supremum in (1.7) for sufficiently small fixed $\epsilon$
stays a fixed distance from $\sigma=1$, and
$\mu_{2,\sigma}(\alpha')=1-(1-\sigma)(2-(1-\alpha')A(\sigma))$
is uniformly below one on that set. Hence $\mu(\alpha')<1$.
If $(n,n+H]$ contains no prime, then for every $v\in[n,n+1)$
the interval $(v,v+v^{\alpha'}]$ lies inside it for large $X$.
Higher prime powers contribute only $O_{a,b}(\log^2 X)$ as checked
below. Thus each such $n$ contributes a disjoint unit interval
to the exceptional set with tolerance $1/2$ in
[their Definition 1.1](https://arxiv.org/pdf/2505.24017#page=4).
Covering $[aX,bX+1]$ by boundedly many dyadic intervals proves
the claim.

**Direct check.** We also give the fixed-length estimate directly
from the zero-density bounds, to make clear where a power is saved.

Take $1-\alpha<\tau<13/15$, $Y=X^\tau$. For
$\psi(v)=\sum_{m\le v}\Lambda(m)$ the
[truncated explicit formula and Riemann–von Mangoldt count, Theorems A.2–A.3](https://www.rivmat.unipr.it/fulltext/2016-7-1/pdf/6_Zaccagnini.pdf#page=17)
give, uniformly for $aX\le v\le(b+1)X$,

$$
 \psi(v)=v-\sum_{|\gamma|\le Y}\frac{v^\rho}{\rho}
 +O_{a,b}(XY^{-1}\log^2 X+\log X).
$$

Here $\rho=\beta+i\gamma$ runs through the nontrivial zeros of
$\zeta$, with multiplicity. The $\log X$ term covers the endpoint
convention at integers. The error is $o(H)$. Each interval of
length one in $[-Y,Y]$ contains $O(\log Y)$ ordinates.

Write $N(\sigma,Y)$ for the number of these zeros with
$\beta\ge\sigma$. We first remove those with $u=1-\beta<\nu$,
where $\nu=10^{-6}$. By the
[Korobov–Vinogradov zero-free region, equation (2.4)](https://arxiv.org/pdf/2311.05136#page=5),
all these $u$ are at least
$u_0=c_1(\log Y)^{-2/3}(\log\log Y)^{-1/3}$ for a sufficiently small
absolute $c_1>0$ and large $Y$. Bounded heights are covered by
nonvanishing on the one-line and compactness. For $u_0\le s\le\nu$
the [near-one density estimate of Bellotti, Theorem 1.2](https://arxiv.org/pdf/2311.05136#page=2)
gives

$$
 N(1-2s,Y)\ll Y^{58(2s)^{3/2}}(\log Y)^{12}
 \le X^{s/2}(\log Y)^{12}.
$$

Indeed $1-2s>0.98$ and $58\cdot2^{3/2}\sqrt\nu<1/2$.
The estimate for positive ordinates also covers negative ones
by conjugation. Summing over dyadic blocks $s\le u<2s$ starting
at $u_0$ gives

$$
 \sum_{u<\nu,\ |\gamma|\le Y}|v^{\rho-1}|
 \ll_{a,b}(\log X)^{13}X^{-u_0/2}=o(1).
 \tag{3}
$$

This is a uniform bound on the contribution per unit length.
It does not need to save a fixed power.

For the other zeros put
$S(v)=\sum_{u\ge\nu,\ |\gamma|\le Y}v^{\rho-1}$. We claim

$$
 \sum_{u\ge\nu,\ |\gamma|\le Y} X^{-2u}\ll X^{-\eta_1}
 \tag{4}
$$

for some $\eta_1>0$. The part with $u\ge1/2$ is
$O(X^{-1}Y\log Y)$. For $\nu\le u\le1/2$, use
[Guth–Maynard, equation (1.4)](https://arxiv.org/pdf/2405.20552#page=2)
in the form $N(1-s,Y)\le X^{As+o(1)}$ for each fixed $s$ in
this range, with $A=30\tau/13<2$. Partition the range into
finitely many fixed intervals $[s,s']$ of length at most
$(2-A)\nu/(2A)$. Each contributes at most
$X^{-2s+As'+o(1)}\le X^{-(2-A)\nu/2+o(1)}$. This proves (4).

On expanding the square, direct integration of each pair of powers
bounds the corresponding integral in absolute value by

$$
 \ll_{a,b}\frac{X\,X^{-u}X^{-u'}}{1+|\gamma-\gamma'|}.
$$

Use the trivial integral bound for $|\gamma-\gamma'|\le1$.
For a fixed ordinate the sum of $(1+|\gamma-\gamma'|)^{-1}$ is
$O(\log^2 Y)$ by the unit-interval count. Thus
$2X^{-u-u'}\le X^{-2u}+X^{-2u'}$ and (4) give, after decreasing
the positive exponent,

$$
 \int_{aX}^{(b+1)X}|S(v)|^2\,dv\ll X^{1-\eta}.
 \tag{5}
$$

Subtracting the two explicit formulas and using (3) now yields

$$
 \psi(n+H)-\psi(n)=H-\int_n^{n+H}S(v)\,dv+o(H)
$$

uniformly. If there is no prime in this interval, the left side
is $O_{a,b}(\log^2 X)$. Indeed for each exponent $j\ge2$ the
spacing of consecutive $j$-th powers here is $\gg_a\sqrt X>H$,
and there are $O(\log X)$ possible exponents. Cauchy–Schwarz
therefore gives $\int_n^{n+H}|S(v)|^2\,dv\ge H/4$ at each
exceptional $n$. Every point lies in at most $H+1$ such intervals.
Summing and using (5) proves the claimed power saving.

## 2. Transfer to the lattice maximum

Take $2/15<\alpha<\min(1/2,8\theta-5)$, possible since
$5/8+(2/15)/8=77/120$. Now put $X=P^{1/8}$, $h=X^{-1}$ and
$x=\lambda p^{1/8}$ with $\lambda$ as in the
[local construction](delay-window.md#2-a-local-construction).
The interval of possible values of $n=\lfloor x\rfloor$ lies
in $[aX,bX]$ for fixed $0<a<b$. Each $n$ has $O(P^{7/8})$
integer preimages since the inverse map is $(x/\lambda)^8$.
Discarding the exceptional $n$ from Section 1 therefore costs
$O(P^{1-\eta/8})$ integers.

For each remaining $n$ choose one prime $r\in(n,n+H]$.
Cut the corresponding interval on the $p$ axis into $O(1)$
pieces of length at most $hP=P^{7/8}$. On each piece
$|r-x|\le H$, so $r^2/p^{1/4}=z_*+O(H/X)$ throughout,
including at its midpoint. Here $z_*=\lambda^2$. The window size
satisfies the lower cutoff $X^{-4/3}(\log P)^{3/2}\le h$.

Use the last estimate of
[the mean-square proof, Section 4](delay-window.md#4-mean-square-on-the-window)
before it is weakened to a logarithmic saving. With
$N\gg h^2\sqrt P/\log P$ by (8) there, the number of failures of
the construction per piece divided by $hP$ is

$$
 \ll P^{-\sigma}+\frac1{Nh}+\frac{(\log P)^3}{h^3\sqrt P}
 \ll P^{-\sigma}+P^{-1/8}(\log P)^3
$$

for an absolute $\sigma>0$. Summing over $O(X)$ pieces still
gives a power saving, including $O(X)$ possible endpoints.
For all remaining primes, (6) there and local Lipschitz continuity
of $F$ with $F(z_*)=C$ give

$$
 \Delta(p)\ll P^{3/4}(h+H/X)
 \ll P^{5/8+\alpha/8}=o(P^\theta).
$$

This proves (1), for example with any
$0<\delta<\min(\eta/8,\sigma,1/8)$.
