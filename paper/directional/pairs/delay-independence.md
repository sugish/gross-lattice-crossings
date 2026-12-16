# Separating the unequal-minimum deficit from the slope and the critical shift

This note uses the [neighboring-primes theorem](delay-window.md) and
the [joint law of the slope and shift](joint-extreme-shift.md). The
unrestricted maximum and its critical shift are correlated. The
deficit of the maximum over unequal minima becomes independent of
**that pair of statistics together**. The separation even holds on
certain events whose relative prime density tends to zero.

## 1. Statements

Use primes $P<p\le2P$, optionally in a fixed reduced residue class
$c\bmod m$. Put $L=\log P$, $Z_p=B(p)/p$, and let
$S_p=A_p(\Phi)-\mu_\Phi$ for any one of the critical statistics and
sampling laws in [the prime limit theorem](critical-law.md).
Write $(Z,S)$ for the limit using the same profinite unit in both
coordinates, conditioned on the chosen class when applicable.
Let $U(p)$ be the directional maximum with unequal minima, and put

$$
 M=4/\sqrt3,\quad C=\sqrt{16M/13},\quad\lambda=\sqrt{C/M},\quad
 \Delta(p)=Cp^{3/4}-U(p),\qquad
 W_p=\frac{\Delta(p)}{2M\lambda p^{5/8}\log P}.
$$

**Independence at ordinary thresholds.** For any continuous function
$G$ of at most polynomial growth on $\mathbb R^2$,

$$
 \sup_{t\ge0}
 \left|\mathbb E_P\!\left[G(Z_p,S_p)\mathbf1_{W_p>t}\right]
 -\mathbb E[G(Z,S)]\,\mathbb P_P(W_p>t)\right|\ \longrightarrow\ 0 .
 \tag{1}
$$

Here $\mathbb P_P$ and $\mathbb E_P$ use the uniform law in the block
and the chosen class. The survival probability itself differs by $o(1)$
uniformly from the **unrestricted** integral in
[the gap formula (10)](delay-window.md#6-the-distribution-in-terms-of-actual-prime-gaps).
Thus on any subsequence with a weak limit for $W_p$, the joint limit
is the product of that law and the law of $(Z,S)$. No particular law
for prime gaps is assumed.

**Independence under a shrinking cutoff.** Suppose

$$
 P^{7/12}L^{1/3}=o(V),\qquad V=o(P^{5/8}L).
$$

Conditional on $\Delta(p)\le V$, we have

$$
 (p/P,\ \Delta(p)/V,\ Z_p,S_p)
 \ \longrightarrow\ (Y,R,Z,S)
 \quad\text{in every }W_r,\quad 1\le r<\infty .
 \tag{2}
$$

Here $Y$, $R$ and the **pair** $(Z,S)$ are independent. The law of
$Y$ on $[1,2]$ has density $y^{-5/8}/\int_1^2 u^{-5/8}\,du$,
and $R$ is uniform on $[0,1]$. In particular this selection preserves
the unrestricted positive covariance of $Z$ and $S$ when $m=1$.
Any fixed finite list of critical statistics can be used simultaneously.
The possible growth of $G$ and the Wasserstein assertion in (2) concern
the stated coordinates. We make no assumption on higher moments of $W_p$.

## 2. Fixed congruences on short intervals

We use [Thorner and Zaman, Theorem 1.1 and Remark 1.2](https://arxiv.org/pdf/2108.10878#page=1).
For fixed $A,N>0$, an interval inside $[P,2P]$ of length
$H\ge P^{3/4}$ and modulus $b\le L^A$,
the primes in any reduced class are

$$
 \frac1{\varphi(b)}(1+O_{A,N}(L^{-N}))
$$

times the total prime count in that interval. Indeed the exceptional
factor is $1+O_{A,N}(L^{-N})$ by Siegel's bound in the remark,
and the applicable exponent is $7/12$. Thus $H/\varphi(b)$ exceeds
the required power with fixed room and the logarithmically weighted
estimate has arbitrary logarithmic savings. To remove logarithmic weights,
use partial summation on initial segments of length at least $P^{2/3}$,
still with room for the theorem, and the trivial bound on shorter segments.
Modulo one the total can also be read using modulus two.
The estimate carries over to any multiset of such intervals, with
each prime counted once per interval containing it, and to the
conditional law in our fixed class by refining the modulus.

In particular the proof of the gap formula (10) holds separately in
every fixed reduced class. The exceptional sets for the deficit comparison
have relative density zero in each such class. The intervals shorter than
$P^{3/4}$ discarded there have total integer count $O(P^{7/8})$.
All others have the same asymptotic prime proportions as in the full
block. The error remains uniform in the threshold, since the bound for
discarded intervals and the modulus of continuity under multiplicative
changes of threshold are unchanged.

For fixed $\epsilon>0$ there exists a bounded function $G_0$ of a fixed
residue class with

$$
 \limsup_{P\to\infty}\mathbb E_P|G(Z_p,S_p)-G_0(p)|<\epsilon,\qquad
 \mathbb E|G(Z,S)-G_0(u)|<\epsilon,
$$

where $u$ is the random unit. For the slope use the finite maximum
in [the joint convergence proof](joint-extreme-shift.md#1-joint-convergence-and-support).
For $S_p$ and $S$ use the finite replacements in
[Sections 2 and 3 of the prime limit theorem](critical-law.md).
They approximate the coordinates in every fixed finite probability
norm, taking the prime limit before increasing the finite cutoffs.
First truncate $G$ continuously on a large compact box using the bounded
higher moments, then use uniform continuity for the replacements.
For $G_0$ the conclusion (1) follows from the classwise gap formula
by mixing the finitely many refined classes. The two errors are
independent of the threshold, proving (1).

## 3. The slope and shift on sparse unions of intervals

We need a stronger argument for (2). An error small on the full
block may dominate the selected sample. Consider any multiset of
intervals in $[P,2P]$, each of length at least $P^{3/4}$.
Choose primes with multiplicities, in the prescribed reduced class.
We claim that the law of $(Z_p,S_p)$ still converges in every $W_r$
to $(Z,S)$, uniformly in the intervals. It suffices to prove this
for a single such interval, since the multiset law is a mixture.

Put $K=\lfloor L\rfloor$. By the
[critical expansion (1)](critical-law.md#1-expansion-and-the-random-model),
absorbing the Euler factor at two as in the
[sign representation](critical-smooth.md#1-random-signs-and-moment-bounds),

$$
 S_p=\sum_{2\le k\le K}c_k(p)L(1,\chi_{-16kp})+o(1).
$$

Here $c_k$ depends only on the residue modulo eight and
$0\le c_k\ll k^{-7/2}$. The error is pointwise, including a tail
$O(L^{-3/2})$ by the logarithmic bound for $L$-values.
Write $P_{k,y}(v)=\prod_{2<\ell\le y}(1-(-kv/\ell)/\ell)^{-1}$
over primes. We show that for every fixed $r\ge1$, uniformly in
$2\le k\le K$, in the chosen prime sample,

$$
 \left\|L(1,\chi_{-16kp})-P_{k,y}(p)\right\|_r=o(1),
 \qquad y=\log L .
 \tag{3}
$$

Use [Granville and Soundararajan, Proposition 2.2, second estimate](https://arxiv.org/pdf/math/0206031#page=7)
with $Q=P^2$, $A=20$ and $w=(\log Q)^A$.
As in the [Euler product reduction](critical-left-primes.md#1-an-effective-reduction-to-euler-products),
outside $Q^{2/A+o(1)}=P^{1/5+o(1)}$ exceptional primes we have

$$
 L(1,\chi_{-16kp})=P_{k,w}(p)(1+O(1/\log L))
$$

simultaneously for the indicated $k$. The fundamental conductor is
below $Q$ and divisible by $p$ since $p>k$. It cannot contain two
distinct primes above $P$. The removed local factors are at divisors
of $2k$, all below $w$. Exceptions are negligible in every fixed norm
by the bound $O(L)$ for the values, Mertens' bound $O(\log L)$ for
the products and the sample size $\gg_m P^{3/4}/L$.

For any fixed integer $j\ge1$,

$$
 \mathbb E\left|
 \sum_{y<\ell\le w}\frac{(-kp/\ell)}{\ell}
 \right|^{2j}\ll_{j,m} y^{-j}
$$

in this sample. In fact, expanding the moment requires a modulus at
most $m w^{2j}$ in each summand. By Section 2 the average agrees up
to arbitrary logarithmic savings with that for independent uniform
signs $(p/\ell)$, since $y>m$ eventually. The sum of the absolute
weights is at most $(\sum_{\ell\le w}1/\ell)^{2j}$.
In the sign average only even multiplicities survive. Pairing the
indices gives the bound $O_j((\sum_{\ell>y}\ell^{-2})^j)$.
The logarithm of $P_{k,w}/P_{k,y}$ differs from the displayed
sum by $O(1/y)$. Except with probability $O_{j,m}(y^{-j/2})$
its absolute value is at most $2y^{-1/4}$. There the absolute
product difference is $O(y^{-1/4}\log y)$, using Mertens at $y$.
Elsewhere both products are $O(y)$. Taking $j>2r$ proves that
their difference tends to zero in $L^r$. The short products have
bounded $r$-th moments by the following argument, so the relative
error in the longer approximation also gives $o(1)$ in $L^r$.
This proves (3).

Indeed the joint short products for **all** $k\le K$ depend on a
single residue modulo $\operatorname{lcm}(8,m,\prod_{\ell\le y}\ell)$,
which is at most $L^{O(1)}$ by the prime number theorem. Their
underlying residue law agrees in total variation up to arbitrary
logarithmic savings with the conditional Haar unit law by Section 2.
The random products have bounded moments of every fixed order
uniformly in $k$ and the cutoff. Each free local moment is
$1+O_r(\ell^{-2})$, with only finitely many fixed factors.
The crude bound $O(\log y)$ transfers the same moment bounds to
the prime sample.

By (3) and summability of the coefficients the shift can therefore
be coupled in $L^r$ to the same sum of short products of a profinite
unit. In that model the sums converge in $L^r$ to $S$ by convergence
for each fixed $k$ and the uniform moment bounds on both tails.
For $Z_p$ use the same finite maximum as in Section 2, a uniform
approximation for all large primes, with its fixed modulus included
in the coupling. In particular the two coordinates use the same
unit. Let the finite slope approximation error decrease to zero.
This proves the claimed uniform convergence.

## 4. Conditioning on a small deficit

Here we use the [small-window count](delay-smoothing.md).
For fixed $1\le a<b\le2$ and $0<t\le1$, take the event

$$
 E=\{aP<p\le bP,\quad \Delta(p)\le tV\}.
$$

Its unrestricted prime count is asymptotic to

$$
 \frac{832\lambda}{21C}
       (b^{3/8}-a^{3/8})\,\frac{tV P^{3/8}}{L^2}.
 \tag{4}
$$

To verify the subinterval version, run
[the small-deficit calculation](delay-window.md#7-exact-frequency-of-small-deficits)
with the sharpened window estimate in place of (5), restrict the
centers to $[\lambda(aP)^{1/8},\lambda(bP)^{1/8}]$, and replace
$V$ by $tV$. The upper and lower errors only decrease. In the
prime sum of squares the factor $2^{3/8}-1$ becomes
$b^{3/8}-a^{3/8}$. Boundary intervals still have negligible size.

For clarity about the conditional measure, fix $\epsilon>0$.
By the pointwise lower bound for the deficit, $E$ is contained for
all large $P$ in the interval proxy

$$
 aP<p\le bP,\qquad D(\lambda p^{1/8})\le
 \frac{(1+\epsilon)tV}{2M\lambda p^{5/8}} .
$$

This is a union over prime centers in the transformed variable.
Use the full intervals that meet the range, counting overlaps with
multiplicity and clipping at the two endpoints. Each full interval
has length $\asymp_{a,b,t,\epsilon} VP^{1/4}$, which exceeds $P^{3/4}$
for large $P$. Any short clipped pieces may simply be completed to
intervals of length $P^{3/4}$ within the block, at negligible cost.
Indeed there are $O(1+V/P^{5/8})$ possible boundary centers and even
the full intervals at the boundaries are negligible in (4).
The resulting multiset contains $E$ and has total unrestricted
prime count asymptotic to $1+\epsilon$ times (4) by the same
center calculation.

By Section 2 the multiset has proportion
$1/\varphi(m)+o(1)$ in the chosen class. By (4) its excess over
$E$ in that class is at most $(\epsilon+o(1))$ times (4) in
absolute count, since this already bounds the unrestricted excess.
Take $P\to\infty$ and then $\epsilon\downarrow0$. This proves
that the class count for $E$ is asymptotic to (4) divided by
$\varphi(m)$. For bounded continuous tests of $(Z_p,S_p)$ the
same comparison, now using Section 3, proves convergence on $E$
in that class to the original joint law. The multiset with
$\epsilon=1$ also bounds all higher moments there uniformly.

Divide the class counts by the full selected count ($a=t=1,b=2$).
The ratio tends to
$t(b^{3/8}-a^{3/8})/(2^{3/8}-1)$, and the same factor multiplies
the expectation of any bounded continuous test of $(Z,S)$.
These rectangles give joint weak convergence in (2). The first
two coordinates are bounded, using [eventual positivity of the
deficit](unequal-sharp.md). The uniform higher moment bounds give
convergence in every finite Wasserstein order as claimed.
