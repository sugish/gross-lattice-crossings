# When does the limiting Frobenius tail work at moving thresholds?

The normalized Frobenius number has the same weak limit as the largest
coordinate $q$ tends to infinity through any sequence. The tail at a
growing threshold can behave quite differently. This note gives a
two-sided estimate at each threshold below a fixed fraction of the
natural cutoff, then characterizes the families of $q$ for which the
leading constant of the limiting distribution continues to hold.

## 1. Two results

We use the notation of [Frobenius tails with one largest coordinate fixed](frobenius-tail.md).
Fix $n\ge2$, take $a=(a',q)$ uniformly in $\mathcal F_q$, and put

$$
 \beta=1-1/n,\qquad L=q^\beta/R,\qquad r=n-2,\qquad
 Z=\frac{f(a)}{(q\prod_{i\le n}a_i)^{1/n}}.
$$

Here $f$ is the largest exception for strictly positive coefficients.
The coordinates of $a'$ range from 1 to $q$, subject only to joint
primitivity with $q$. For $t$ uniform modulo $q$ let

$$
 G=\gcd(t,q),\qquad w_k=\Pr(G=k)=\varphi(q/k)/q\quad(k\mid q),
 \qquad F_q(X)=\Pr(G\le X).
$$

All sums in $k$ below run over the positive divisors of $q$. Write
$D_L(k)=\min(\log(k/L),\log(L^n/k))$ for $L<k<L^n$.

<a id="profile"></a>

**Theorem 1 (the tail at a given threshold).** Uniformly for $q\ge2$,
$R\ge1$ and $L\ge L_0(n)$,

$$
 R^n\Pr_q(Z>R)\asymp_n
 F_q(L)+\sum_{L<k<L^n} w_k D_L(k)^r .
 \tag{1}
$$

In particular for three variables the answer is comparable to
$F_q(L)$, itself comparable to $\prod_{p\mid q,\ p>L}(1-1/p)$.
We require $L_0(n)$ sufficiently large to keep the comparison away
from the cutoff. There is no claim of a positive lower bound beyond
the support.

<a id="criterion"></a>

**Theorem 2 (uniformity criterion).** For any nonempty family
$\mathcal Q$ of integers $q\ge2$, the following conditions are equivalent.

1. Along every sequence with $q\in\mathcal Q$, $R\to\infty$ and
   $L=q^\beta/R\to\infty$,
   $R^n\Pr_q(Z>R)\to c_n=(n+1)/(2\zeta(n))$.
2. $\displaystyle\lim_{u\to\infty}\sup_{q\in\mathcal Q}u^r\Pr(\log G\ge u)=0$.
3. $\displaystyle\lim_{u\to\infty}\sup_{q\in\mathcal Q}u^r\sum_{p\mid q,\ \log p\ge u}1/p=0$,
   with the sum over primes.

The constant agrees with [Strömbergsson, Theorem 2](https://arxiv.org/pdf/1104.0108#page=3).
Examples include families with bounded numbers of distinct prime
factors. The criterion also applies to families with unbounded numbers
of prime factors. The proof for $n=2$ uses loss of mass from the
interior. For $n\ge3$ an additional contribution near the coordinate
planes detects failure of the criterion.

## 2. Arithmetic and short directions

Constants may depend on $n$. A subscript indicates other allowed
dependence. We use three facts about the distribution of $G$.

**Lemma 1.** For $X\ge2$,

$$
 F_q(X)\asymp \prod_{\substack{p\mid q\\p>X}}(1-1/p).
 \tag{2}
$$

Consequently $F_q(X^b)\asymp_b F_q(X)$ for each fixed $b>0$ and
$F_q(X)\gg1/\log(e\log(3q))$. Also

$$
 \sum_{X\le k\le 2X}w_k\ll \frac{F_q(2X)}{\log X}.
 \tag{3}
$$

**Proof.** The product in (2) is the probability that no prime above
$X$ divides $G$. For the reverse bound fix a small $\eta>0$.
The expected logarithm of the part supported on $p\le X^\eta$ is at
most $\sum_{p\le X^\eta}\log p/(p-1)\ll \eta\log X$ when
$X^\eta\ge2$, by (11) of [the fixed-modulus proof](frobenius-tail.md).
It is zero otherwise. Choose $\eta$ so this is at most $(\log X)/2$.
Markov's inequality, independently of avoiding all primes above $X^\eta$,
gives the lower bound. Replacing $X^\eta$ by $X$ in the product costs
a bounded factor by (12) there. This also proves the comparison for
fixed powers. The lower bound follows by retaining $G=1$, using (12)
up to $\log(3q)$ and $\sum_{p\mid q,\ p>\log(3q)}1/p\ll1$ above it.

To prove (3) multiply by $\log X$ and use
$\log k=\sum_{p^a\mid k,\ a\ge1}\log p$. For $p^aj\mid q$,
$w_{p^aj}\le2p^{-a}w_j$ by the totient formula. The sum is at most

$$
 2\sum_{j\le 2X} w_j
       \sum_{X/j\le p^a\le 2X/j}\frac{\log p}{p^a}.
$$

The inner sum is bounded. The powers $a\ge2$ give a convergent series.
For primes use $\sum_{m<p\le2m}\log p\le\log\binom{2m}{m}\le m\log4$
for positive integers $m$, rounding the lower endpoint up and including
at most one additional prime. $\square$

Let $M=\mathbb Z a'+q\mathbb Z^n$. On each oriented ray with primitive
integer direction $b\in\mathbb Z^n$, let $kb$ be its first nonzero point
in $M$. Call it primitive in $M$. The multiplier $k$ divides $q$.
The notation $\nu_q$ below describes the weights of these directions
in the first moment.

**Lemma 2.** For each fixed $b$ the probability that the multiplier
equals $k$ is $p_q(k)$, where

$$
 \nu_q(k):=\frac{q^{n-1}}{k^n}p_q(k)
 =w_k\,\frac{\prod_{p\mid k}(1-p^{1-n})}
                 {\prod_{p\mid q}(1-p^{-n})}.
 \tag{4}
$$

These weights sum to one. They satisfy $\nu_q(k)\le\zeta(n)w_k$,
$\sum_{k\le X}\nu_q(k)\ge F_q(X)$ and, for any set $E$ of divisors,

$$
 \nu_q(E)\gg w(E)^2.
 \tag{5}
$$

**Proof.** An integer unimodular change of basis takes $b$ to $e_1$
and permutes the primitive rows modulo $q$. The last $n-1$ entries
of the transformed vector have joint gcd $q/k$ with $q$ precisely
when their additive order is $k$. The first entry is then a unit
modulo $q/k$. Multiplying the vector by $k$ and its multiples gives
exactly the multiples of $ke_1$ modulo $q$ on the first axis. There
are $k^{n-1}\prod_{p\mid k}(1-p^{1-n})$ choices of the last entries
and $k\varphi(q/k)$ of the first. Division by $|\mathcal F_q|$ gives
(4). The expected value under $w$ of the numerator product is the
denominator product by independence. That numerator and the indicator
of $k\le X$ are both decreasing functions of the independent prime
exponents. Their covariance is nonnegative, by the independent-copy
identity in one variable followed by conditioning successively.
Finally $\nu_q(k)/w_k\ge\varphi(k)/k$ and

$$
 \mathbb E_w\frac{G}{\varphi(G)}
 =\prod_{p\mid q}\left(1+\frac1{p(p-1)}\right)\le e .
$$

Cauchy–Schwarz applied to $w(E)$ proves (5). $\square$

**Lemma 3.** Given that a specified $v$ is primitive in $M$, the
probability of $a_i/q\le u$ is $O(\sqrt u)$ for $0<u\le1$.
In addition, the expected number of ordered pairs consisting of a
primitive $v\in M$ of supremum norm at most $S$ and an independent
$x\in M$ of supremum norm at most $T$ is

$$
 \ll_n (ST)^n/q^{2n-2}.
 \tag{6}
$$

Independence here means linear independence over $\mathbb R$.

**Proof.** Units modulo $q$ act by scalar multiplication on the
sample and preserve $M$. On any such orbit $a_i/q$ is uniformly
distributed over the reduced fractions of denominator
$D=q/\gcd(a_i,q)$ in $(0,1]$. For $D=1$ it equals one. Otherwise
inclusion-exclusion gives probability $u+O(\tau(D)/\varphi(D))$
and direct counting gives an upper bound $uD/\varphi(D)$.
Use the former for $u\ge D^{-1/2}$ and the latter for smaller $u$,
since $\tau(D)/\varphi(D)\ll D^{-1/2}$ and $D/\varphi(D)\ll D^{1/4}$
by (2) and the elementary divisor bound.

For (6) write $v=kb$, $m=q/k$. By the calculation in Lemma 2,
$a'\equiv z b\bmod m$ for some unit $z$ modulo $m$. Write
$a'=z b+m c\bmod q$, with $c$ modulo $k$ in each coordinate.
Choose $s\bmod q$ with $x\equiv sa'\bmod q$ and put $h=\gcd(s,k)$.
Each row $(b_i,x_i)$ is in the rectangle of radii $S/k,T$
and satisfies $x_i\equiv szb_i\bmod mh$. This planar lattice
has determinant $mh$. If a solution exists, two rows in the
rectangle are independent. The number of lattice points in the
rectangle is then $O(ST/(q h))$. Indeed the two rows span a
sublattice whose fundamental parallelogram fits inside twice the
rectangle. Within each coset its translates by the points counted
have disjoint interiors and fit inside three times the rectangle.
Multiplication by the index gives the asserted estimate.
For each row the congruence for $c_i\bmod k$ has $h$ solutions.
Multiply the resulting $n$ bounds, sum over $s$ and $z$, use
$\sum_{k\mid q}\varphi(q/k)=q$, and divide by
$|\mathcal F_q|\gg_n q^n$. This gives (6). $\square$

## 3. Proof of Theorem 1

### Upper estimate

We refine both branches of [the fixed-modulus upper bound, §3](frobenius-tail.md).
Use its dyadic boxes $a_i/q\in(2^{-j_i-1},2^{-j_i}]$,
$s=\sum j_i$, $b_*=\max j_i$, and an index $\ell$ attaining $b_*$.
In that proof $Y=C L$ for a fixed $C=C(n)>1$ and $J=Y2^{s/n}$.
The witness $H\in M\setminus\{0\}$ satisfies

$$
 |H_i|\le J2^{-j_i}.
$$

If $H_\ell\ne0$, shorten $H$ along its ray to a primitive $v=kb$.
Then $k\le J2^{-b_*}\le Y$ and all bounds
$|b_i|\le J2^{-j_i}/k$ have right side at least one. Their product is
$(Y/k)^n$, so at most $O_n((Y/k)^n)$ vectors $b$ are possible.
For each, Lemma 3 bounds the chance of the smallest coordinate by
$O(2^{-b_*/2})$ conditionally on $kb$ being primitive in $M$.
Multiply by $p_q(k)$ and $R^n$ and sum. Since there are at most
$(1+b_*)^n$ boxes with this maximum, the result is

$$
 \ll_n\sum_{k\le Y}\nu_q(k)\ll_n F_q(L).
 \tag{7}
$$

If in addition $\min_i a_i/q<\alpha$, the same proof restricts to
$2^{-b_*}<2\alpha$. The contribution in (7) is then at most
$\epsilon_n(\alpha) F_q(L)$ with $\epsilon_n(\alpha)\to0$ as
$\alpha\downarrow0$.

Now suppose $H_\ell=0$. Here $k$ denotes $\gcd(t,q)$ for the
witness $H=ta'-qz$, which can differ from the multiplier of a
primitive vector. Put $t_*=\log_2(J/k)$. Equations (5)–(6) of the
fixed-modulus proof give $t_*\ge0$, $k\le Y^n$, $j_i\le\log_2 k$
for every $i$, at least one specified index with $j_i\le t_*$,
and the per-box upper bound $O_n(w_k2^{-t_*})$ after multiplying
probability by $R^n$.

Fix $k,s$, so $t_*$ is fixed. After choosing the specified index and
its exponent, the other $n-1$ exponents have fixed sum bounded by
$s=n(\log_2(k/Y)+t_*)$. Their total deficit from the upper bound
$\log_2 k$ is at most

$$
 (n-1)\log_2 k+t_*-s
 =\log_2(Y^n/k)-(n-1)t_* .
$$

With $n-2$ exponents free, one may count either the exponents or their
deficits, rounding the upper bound down. For $Y<k\le Y^n$ the number
of boxes is therefore at most

$$
 O_n\big((1+t_*)^{n-1}(1+\min(\log(k/Y),\log(Y^n/k)))^r\big).
$$

Summing with $2^{-t_*}$ costs only a constant because consecutive
$t_*$ differ by $1/n$. When $k\le Y$, summing over all exponent
vectors directly costs $O_n(k/Y)$ by the factor $2^{-s/n}$.
Replacing $Y$ by $L$ in the two logarithms changes each by a bounded
amount. The terms with $k\le Y$ or $L^n\le k\le Y^n$, and the
constant summand in the bound for all other terms, cost
$O_n(F_q(Y^n))=O_n(F_q(L))$ by (2). This proves the upper estimate.

### Lower estimate from interior points

Fix a small $\alpha>0$ so that, by Lemma 3 and a union bound,
conditionally on any prescribed primitive vector in $M$ the event
$\min_i a_i/q\ge\alpha$ has probability at least $1/2$.
Fix $0<c<\alpha/3$ to be decreased below. Count primitive $kb$
with all entries of $b$ positive and $\|kb\|_\infty\le cL$.
If the event holds, Lemma 1 of [the fixed-modulus proof](frobenius-tail.md)
gives

$$
 f\ge\frac{\alpha q^2}{3cL},\qquad Z\ge\frac{\alpha R}{3c}>R .
$$

For $k\le cL$, the number of positive primitive $b$ in this range is
$\gg_n(cL/k)^n$, since at most a proportion
$\sum_{j\ge2}j^{-n}\le3/4$ of the integer box fails primitivity.
Distinct such primitive directions in $M$ are independent in pairs.
The first two terms of inclusion-exclusion, (4) and (6), give

$$
 R^n\Pr_q(Z>R)\ge c'_n c^n F_q(cL)-C'_n c^{2n}R^{-n}.
 \tag{8}
$$

For $L\ge c^{-2}$, $F_q(cL)\gg F_q(L)$ with a constant independent
of $c$ by (2). Also $R^{-n}\ll_n F_q(L)$ uniformly. Indeed for
$L\ge q^{\beta/2}$ use (2) and (12) in the fixed-modulus proof
to get $F_q(L)\gg_n1$. Otherwise $R^{-n}\le q^{-(n-1)/2}$
and the lower bound in Lemma 1 suffices. Choose $c$ small and
then $L_0$ large. This proves the lower bound for the first
summand in (1). If $n=2$ it suffices, since $F_q(L^2)\ll F_q(L)$.

### Lower estimate from the coordinate planes

Let $n\ge3$. For $L<k<L^n$ with $D_L(k)$ sufficiently large, use
the construction of [§4 of the fixed-modulus proof](frobenius-tail.md)
with $W=L/2$, so the threshold there equals $R$ exactly. The same
construction works outside its original band as follows. Set
$m=n-1$, $v=q/k$, $B=\lfloor\log_8(W^n/k)\rfloor$.
Both $B/m$ and $\log_8 k-B/m$ are $\gg_n D_L(k)$ when $D_L(k)$
is large. Choose the first $m-1$ positive exponents within
$c_n' D_L(k)$ of $B/m$ for sufficiently small $c_n'>0$, and fix
the last exponent by the sum $B$. There are $\gg_n D_L(k)^r$
choices with $1\le e_i<\log_8 k$.

As in that construction, the boxes $8^{e_i-1}<x_i\le8^{e_i}$ give
$\gg_n (W^n/k)D_L(k)^r$ tuples with joint gcd one with $k$.
For $q/2<z\le q$, $(z,v)=1$, the tuple $(vx_1,\ldots,vx_m,z,q)$
has $f\ge vz$, hence $Z>R$. There are $\gg k\varphi(v)$ choices
of $z$, and different $k$ give disjoint tuples by the joint gcd of
the first $m$ coordinates with $q$. The resulting lower bound is the
sum in (1) over the indicated large $D_L(k)$, up to constant factors.
The remaining sum is $O_n(F_q(L^n))$. Taking the larger of this
construction and (8) proves Theorem 1. $\square$

## 4. The interior term with arbitrary moduli

Use $A=a'/q$. For every fixed $\alpha>0$ and Jordan measurable
$B\subset[\alpha,1]^n$, as $L,R\to\infty$ through arbitrary moduli,

$$
 R^n\Pr_q(Z>R,\ A\in B)=c_n|B|\sum_{k\le L}\nu_q(k)+o(F_q(L)).
 \tag{9}
$$

We justify the relative error using the [moving-tail proof, §§1–4](frobenius-critical-constant.md).
For a continuous test $\Phi(x,A)$ on $\mathbb R^n\times\mathbb T^n$
supported in $\|x\|_\infty\le C$, the multiplier $k$ contributes
$O_{\Phi}(\nu_q(k))$ to $R^n\mathbb E_q\sum_v\Phi(v/L,A)$, with
both signs of primitive $v\in M$ counted, and contributes zero
for $k>CL$. By (2)–(4), the range $L/\log L<k\le(C+1)L$
has total weight $O_C(F_q(L)(1+\log\log L)/\log L)$, by covering
it by dyadic intervals.

On the remaining range $k\le L/\log L$ the proof of (10) in that
note applies **per multiplier**, with error $o(1)$ times $\nu_q(k)$
uniformly in that range. Indeed $L/k\ge\log L$ gives uniform
convergence of the primitive Riemann sums by Möbius inversion.
For each nonzero Fourier mode $h\in\mathbb Z^n$ in $A$, the directions
$h\cdot b=0$ contribute $O_{h,\Phi}(\nu_q(k)k/L)$ by counting the
integer points in a hyperplane. On every other direction unit
averaging gives a Ramanujan factor $\mu(D)/\varphi(D)$ with
$D=q/\gcd(q,h\cdot a')\gg_{h,C}q/L\to\infty$, since the gcd divides
the nonzero $k h\cdot b$. Continuous approximation in the torus
coordinates costs at most a constant times the uniform approximation
error times the total retained weight. Thus the normalized first
moment is

$$
 \frac{\sum_{k\le L}\nu_q(k)}{\zeta(n)}\int\Phi(x,A)\,dx\,dA
       +o(F_q(L)).
$$

The coefficient is comparable to $F_q(L)$ by Lemma 2. Dividing
by the retained weight permits the usual continuity-set argument.

For clarity, write $g_A=(\prod A_i)^{1/n}$ and let $W_A(x)$ be
the range of $0,x_1/A_1,\ldots,x_n/A_n$. In the interior,
$g_A W_A(x)<s$ has bounded support for fixed $s>0$, null boundary
and volume $(n+1)s^n$ by (11) of the moving-tail proof.
Counting once up to sign gives the coefficient $c_n$ at $s=1$.
The width bounds (8) there sandwich $\{Z>R\}$ on $B$ between the
events of having such a direction at $s=1$ and at any fixed
$s>1$, up to the exceptional pairs of (6). Explicitly, when $Z>R$
the short relation gives $\|v\|_\infty\ll_{n,\alpha}L$.
In the absence of an independent vector of norm at most $HL$,
the upper width bound gives
$Z/R\le1/(g_A W_A(v/L))+O_n(1/(\alpha H))$. Choose $H$ large
depending on $\alpha,s$. The normalized pair error is then
$O_{n,\alpha,s}(R^{-n})=o(F_q(L))$ by the split at $q^{\beta/2}$
used after (8). This also controls multiple counting at the lower
threshold. Letting $s\downarrow1$ proves (9).

## 5. Proof of Theorem 2

**The two arithmetic conditions.** Put
$T_q(u)=\sum_{p\mid q,\ \log p\ge u}1/p$. By independence, the lower bound
$\Pr(\log G\ge u)\ge 1-e^{-T_q(u)}$ proves that condition 2
implies 3. Conversely assume 3. The expected total number of distinct
prime divisors of $G$ is uniformly bounded by some $\lambda$, by
splitting off the finitely many primes below a fixed threshold.
As in [§5 of the fixed-modulus proof](frobenius-tail.md), the extra
prime powers have a uniformly bounded exponential moment. For the
first powers, conditioning only on which hit could be largest and
summing over the number $m$ of hits gives

$$
 u^r\Pr\left(\sum_{p\mid G}\log p\ge u\right)
 \le \sum_{m\ge1}\frac{m^r\lambda^{m-1}}{(m-1)!}
                 (u/m)^r T_q(u/m).
$$

The last factor tends uniformly to zero for fixed $m$ and is bounded
for all arguments, so the series tends to zero uniformly.
Splitting the full threshold in half proves condition 2.
This reasoning includes $r=0$.

**Sufficiency.** Condition 2 implies $\sum_{k\le L}\nu_q(k)\to1$ by
(4). Apply (9) with $B=[\alpha,1]^n$. The nonzero-error branch
outside $B$ costs at most $\epsilon_n(\alpha)$ by (7).
For the zero-error branch, the proof of (8) in
[the fixed-modulus note](frobenius-tail.md) bounds the part $k<\sqrt Y$
by $O_n(Y^{-1/2})$, with $Y=CL$. The rest is at most

$$
 O_n\big((1+\log Y)^r\Pr(\log G\ge(\log Y)/2)\big)=o(1).
$$

Letting $\alpha\downarrow0$ proves condition 1. The same argument
gives the joint limit $c_n |B|$ for any fixed Jordan measurable
$B\subseteq[0,1]^n$.

**Necessity for $n\ge3$.** Suppose condition 1 holds. Then $C_n(q)$
in the notation of [Theorem A](frobenius-tail.md#theorem-a) is
bounded on the family. Otherwise one could choose a sequence with
$R^n\Pr_q(Z>R)\to\infty$. This forces $R\to\infty$ and $L\to\infty$,
the latter by the upper bound (8) of that note, valid also for
bounded $L$. This contradicts condition 1.

Write $r=n-2>0$. Theorem A now gives $\Pr(\log G\ge u)\ll u^{-r}$
uniformly on the family for $u\ge1$. If condition 2 fails, take
$u\to\infty$ and corresponding $q$ with
$u^r\Pr(\log G\ge u)\ge\epsilon>0$. By partitioning at successive
multiples of $4/3$ as in the lower bound of Theorem A, some $x\ge u$
satisfies

$$
 x^r\Pr(x\le\log G<4x/3)\ge c(r)\epsilon.
$$

By the [uniform exponential moment](frobenius-tail.md#exponential-moment),
this implies $x=o(\log q)$, since for $x\ge\eta\log q$ the left
side tends to zero for every fixed $\eta>0$ ($x\le\log q$).
Take $W=e^{2x/3}$, $L=2W$. Then $L,R\to\infty$. The lower construction
in (10) of the fixed-modulus note contributes a positive amount
$\gg_n\epsilon$ to the normalized probability, entirely on
$\min_i A_i\le W^{-3/8}$ by its bound $x_i\le W^{9/8}$ and
$k\ge W^{3/2}$. Yet the interior in (9) contributes
$c_n(1-\alpha)^n+o(1)$ for each fixed $\alpha>0$, since
$\nu_q(k>L)\ll(\log L)^{-r}$. For sufficiently small fixed
$\alpha$ these disjoint contributions contradict condition 1.

**Necessity for $n=2$.** Suppose instead that
$\Pr(\log G\ge u)\ge\epsilon>0$ along some sequence $u\to\infty$
and $q\in\mathcal Q$. Choose $t$ among $\sqrt u\,16^j$ with
$j\ge0$ and $t\le u/8$ so that

$$
 \Pr(t/3\le\log G\le4t)=o(1).
$$

This is possible by disjointness and the increasing number of intervals.
Put $L=e^t$. Since $u\le\log q$, both $L$ and $R=q^{1/2}/L$ tend to
infinity. By (5) the missing weight $\nu_q(k>L)$ is at least a
positive constant times $\epsilon^2$. Thus the contribution from
$[\alpha,1]^2$ in (9) is at most $c_2(1-c\epsilon^2)+o(1)$ for
some $c>0$. The nonzero-error branch outside it costs at most
$\epsilon_2(\alpha)$. The entire zero-error branch is $o(1)$,
since $[\log\sqrt Y,\log Y^2]\subset[t/3,4t]$ for large $t$,
$r=0$, and the remaining terms cost $O(Y^{-1/2})$.
Taking $\alpha$ sufficiently small contradicts condition 1.
This completes the proof. $\square$

## 6. A transition for primorials

Let $q_X=\prod_{p\le X}p$. For $L_0(n)\le L\le\sqrt X$ and
$R=q_X^\beta/L\ge1$, the full estimate simplifies to

$$
 R^n\Pr_{q_X}(Z>R)\asymp_n \frac{(\log L)^{n-1}}{\log X}.
 \tag{10}
$$

Indeed $F_{q_X}(L)\asymp\log L/\log X$ by (2) and the elementary
Euler product estimate in [the fixed-modulus note, (12)](frobenius-tail.md).
The sum in (1) is at most $O_n((\log L)^r F_{q_X}(L^n))$, proving
the upper bound. This settles both bounds for $n=2$. For $n\ge3$
use the squarefree integers in $[L^{3/2},L^2]$. They all divide $q_X$,
have total reciprocal sum $\gg\log L$ as in §6 of that note, and
satisfy $w_k\gg1/(k\log X)$ and $D_L(k)\gg\log L$.

Thus for the same sequence of moduli and $n\ge3$ the normalized tail
can tend to zero or to infinity, even with both $R,L\to\infty$.
The transition occurs on the scale $\log L\asymp(\log X)^{1/(n-1)}$.
For three variables it tends to zero if $\log L=o(\log X)$.
