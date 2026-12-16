# The ordinary deficit distribution on sparse prime samples

Use the [joint-window notation](joint-windows.md). Thus $B(p)$ is the
maximum first primitive excess over all ordered pairs of distinct
types, and $U(p)$ restricts to pairs with unequal minima. Write

$$
 M=4/\sqrt3,\quad C=\sqrt{16M/13},\quad \lambda=\sqrt{C/M},\quad
 \rho=7/19,\quad \Delta(p)=Cp^{3/4}-U(p),\quad Z_p=B(p)/p .
$$

For real $P$ tending to infinity set $L=\log P$, $R=P^{1/8}$ and
$\mathcal P=\{p\text{ prime}:P<p\le2P\}$. Fix $c>0$. Consider

$$
 \mathcal A=\{p\in\mathcal P:(Z_p-1/6)\log p<c\},\qquad
 \mathcal A'=\{p\in\mathcal P:Z_p<1/6+1/(6n)\},
$$

where the integer $n=n(P)\sim L/(6c)$ is held fixed **within** each
block. Put $Y_p=\Delta(p)/(p^{5/8}L)$ and use uniform probability on
each indicated finite sample.

**Theorem.** For $\mathcal S=\mathcal A'$ we have, along all real $P$,

$$
 \sup_{t\in\mathbb R}
 \left|\Pr_{\mathcal S}(Y_p\le t)-\Pr_{\mathcal P}(Y_p\le t)\right|
 =o(1).                                                        \tag{1}
$$

For $\mathcal S=\mathcal A$ the same holds for $P=2^k$ outside a
set of integers $k$ of natural density zero. In fact among $k\le H$
we need omit only $O_c(H/\log H)$ blocks. No limiting law or tightness
assumption on the normalized prime gaps is needed.

This is an absolute comparison. For smaller thresholds on
$\mathcal A$, the [relative estimate with $g=1$](joint-windows.md)
holds on **every** block. With $\alpha=L|\mathcal A|/P$, if
$t=o(1)$ is positive and $t^3R\alpha/L\to\infty$, it gives
$\Pr_{\mathcal A}(Y_p\le t)\sim Kt$ where $K=104\lambda/(7C)$.
This follows by setting $w=tL$.

## 1. Keeping the two branches fixed

The [integer threshold criterion](../spectrum/windows.md#uniform-residue-criterion)
gives exactly two disjoint cosets for $\mathcal A'$, since
$P>(36n+1)^4$ eventually. For $\mathcal A$ write $v(y)=\log y/(6c)$.
Omit a dyadic block if

$$
 [v(P),v(2P)+1]\quad\text{contains any of}\quad
 q/3,\ q,\ q/5,\ q/25,\ 7q/25
$$

for a prime $q$. This slightly enlarged exclusion covers the
$O_c(L^4/P)$ uncertainty of the
[moving cutoff](../spectrum/windows.md#moving-the-cutoff-between-integers).
All remaining sufficiently large blocks therefore have just two
fixed cosets throughout. For $k\le H$ the primes $q$ in this test
are $O_c(H)$, and each can affect $O_c(1)$ blocks since $v(2^k)$
is linear in $k$. The prime number theorem gives the claimed bound.

In either setting each branch $E$ has a modulus $Q=P^{a+o(1)}$
for a fixed $a>0$, eight times an odd squarefree integer with largest
prime factor $O_c(L)$. Its subgroup has index $h=P^{o(1)}$ and quotient
of exponent two. These are the
[modulus calculations for the two branches](joint-windows.md#1-holding-the-residue-conditions-fixed),
unchanged for $n\sim L/(6c)$. Use the real-zero notation of the
[averaged estimate](simultaneous-all.md#1-the-prime-estimate) and set

$$
 d_E=(1-s_EP^{-\delta_1})/h=P^{-o(1)},
$$

omitting the exceptional term if absent. For $X\asymp P$ one has
$1-s_EX^{-\delta_1}\gg\omega$ and
$1-s_EX^{-\delta_1}=(1+O(1/L))h d_E$. Indeed the absolute difference
from $h d_E$ is $O(\delta_1 P^{-\delta_1})$, and
$u e^{-u}\le1-e^{-u}$ for $u=\delta_1 L\ge0$.

## 2. An integer grid and arbitrary unions of cells

For **positive integers** $r$ put $X_r=(r/\lambda)^8$. Use all cells
$J_r=(X_r,X_{r+1}]$ meeting $(P,2P]$ with positive length.
There are $\asymp R$ cells, each of length $\asymp P/R$.
We claim that on each branch

$$
 \sum_r\left|
  \#\{p\in J_r:p\bmod Q\in E\}
           -d_E |J_r|/L\right|=o(d_EP/L),                     \tag{2}
$$

where $p$ is prime and $|J_r|$ denotes real length. The two end cells
can instead be clipped to the block, at a cost $O(P/R)=o(d_EP/L)$.

Here is the extension of [the averaged estimate](simultaneous-all.md)
to these centers. The primality of the center index is used only in
its fourth moment (4). For $|a_r|\le1$ the square of

$$
 \sum_r a_r(X_r/P)^{-1-it}
$$

is, up to a common phase, a polynomial in the frequencies $-8\log m$
with $m=rs\asymp R^2$. Each coefficient is
$O(\tau(m))=P^{o(1)}$ by the divisor bound. Hence the fourth moment
on $[-T,T]$ is at most
$P^{o(1)}(TR^2+R^4\log P)$ by exactly the same diagonal and harmonic
sum. This is $R^4P^{o(1)}$ for the required $T=P^\tau$, $\tau<1/4$.
The rest of that proof applies unchanged, with width $b=1/R$,
all the grid centers, and arbitrary coefficients.

In particular for any fixed smooth compactly supported $f$ we obtain

$$
 \sum_r\left|
 \sum_{p\bmod Q\in E} f\left(\frac{p-X_r}{bX_r}\right)
       -\frac{d_E bX_r}{L}\int f\right|=o(d_E P/L).            \tag{3}
$$

Indeed take phases in the weighted estimate to sum the absolute
errors, then multiply by $X_r/(hL)$. The replacement of
$(\log p)/L$ by one on these supports costs a relative $O(1/L)$
against a fixed nonnegative smooth majorant, using the same estimate.
The real-zero comparison above absorbs both its error term and the
variation in the main term.

The scaled widths $R((1+1/r)^8-1)$ lie in a fixed compact subinterval
of $(0,\infty)$. For any fixed $\epsilon>0$ a finite mesh gives
upper and lower smooth bounds on all the corresponding indicators
of intervals starting at zero, with integral differences below
$\epsilon$. Apply (3) to the finite list, using the appropriate
bounds for each cell. The sum in (2) is at most
$O(\epsilon d_E P/L)+o_\epsilon(d_E P/L)$. This proves (2).

Consequently $|\mathcal S|=(1+o(1))(P/L)\sum_E d_E=P^{1-o(1)}$,
and the conditional probabilities of **all** unions of cells differ
from their relative lengths by $o(1)$ uniformly. The same holds for
$\mathcal P$ by the
[short-interval prime number theorem](https://arxiv.org/pdf/2405.20552#page=2)
on each full cell, with the end cells negligible. In particular
this comparison applies to any union of $O(R/L)$ intervals by
rounding it inward and outward to cells. The boundary cells have
total relative length $O(1/L)$.

## 3. Comparing all thresholds

For real $y\in[P,2P]$ write $x_y=\lambda y^{1/8}$. For
consecutive primes $q<q'$ bracketing $x$, put

$$
 D(x)=\min(x-q,\rho(q'-x)),\qquad H_P(y)=2M\lambda D(x_y)/L .
$$

Take $D(q)=0$ at a prime. We first show that outside
$o(|\mathcal S|)$ exceptional primes of the **whole block**,

$$
 |Y_p-H_P(p)|\le e_P(1+H_P(p)),\qquad e_P\to0.                 \tag{4}
$$

An exception of relative density zero among all primes would be
insufficient. Return to the
[local mean-square estimate](delay-window.md#4-mean-square-on-the-window)
before its final simplification. Take window parameter
$s=P^{-7/48}$ in place of $h$ there. It lies in the permitted range.
Partition the block into intervals of length at most $sP$, also cutting
when $x_y$ crosses a prime. There are $O(1/s+R)=O(1/s)$ pieces.
On each open piece both neighboring primes are fixed and their ratio
to $x_y$ tends uniformly to one by the prime number theorem. Thus
for each neighbor $r$ the local estimate applies. Its exceptional
count divided by $sP$ is

$$
 \ll P^{-\sigma}+\frac{L^3}{s^3\sqrt P}
 =O(P^{-\sigma}+L^3 P^{-1/16})
$$

for fixed $\sigma>0$. Summing over pieces and both neighbors,
including all endpoints, gives $o(|\mathcal S|)$ by Section 2.
Now [the two profile slopes and the deterministic lower bound,
(3)–(4)](delay-window.md#1-fixing-the-index-before-optimizing-the-shape)
give (4). More explicitly, the lower bound for $Y_p$ is
$(1-o(1))H_P(p)-O(P^{-1/8}/L)$. The
[local construction (6)](delay-window.md#2-a-local-construction)
at both neighbors gives the upper bound
$(1+o(1))H_P(p)+O(sR/L)$. Here $sR=P^{-1/48}$.

Each sublevel set of $H_P$ is a union of $O(R/L)$ intervals,
uniformly in its level, by cutting at the prime gaps and the one
turning point within each. Section 2 therefore compares both prime
samples to the uniform real law of $H_P(y)$, with uniform error
$o(1)$. We also need the elementary bound

$$
 \frac1P\left|\{y\in[P,2P]: |H_P(y)-t|\le\epsilon(1+t)\}\right|
 \ll\epsilon\qquad (t\ge0,\ 0<\epsilon<1/4).                   \tag{5}
$$

The normalized weight in $x$ is $O(1/R)$. For $0\le t\le1$,
the two linear portions in each gap contribute total length
$O(\epsilon L)$ per gap. For $t>1$ any contributing gap has length
$\gg tL$. All full gaps meeting the range have total length $O(R)$
by the prime number theorem, including the gaps crossing the ends.
There are thus at most $O(R/(tL))$ contributing gaps, each costing
$O(\epsilon tL)$. This proves (5) without a bound on the tails of
any limiting distribution.

For $t\ge0$, (4) can change the decision at $t$ only in the band
of (5) with $\epsilon=2e_P$, apart from the exceptional primes.
The band again has $O(R/L)$ interval components. By (5) and
Section 2 its probability tends uniformly to zero in both samples.
Negative thresholds are immaterial by the
[eventual positivity of the deficit](unequal-sharp.md). This proves (1).

## 4. An equivalent prime gap prediction on the fixed-cutoff sample

For any choice of the blockwise cutoff $n(P)\sim L/(6c)$ above,
the following statements are equivalent.

* For uniform primes $q\le X$, the gap to the next prime, divided by
  $\log q$, tends in law to a mean-one exponential as $X\to\infty$.
* For uniform $p\in\mathcal A'$ the variable $K Y_p$ tends in law
  to a mean-one exponential as **real** $P\to\infty$.

Indeed (1) permits replacing $\mathcal A'$ by $\mathcal P$ in either
direction. The statistic $V_p$ of the
[gap inversion theorem](gap-inversion.md) equals
$K Y_p(1+O(1/L))$ on this block, since
$\log x_p=L/8+O(1)$ and $M\lambda^2=C$. The multiplicative error
does not affect convergence to the stated continuous law. Convergence
for $V_p$ on all real blocks is equivalent to convergence on initial
segments. Subtract two initial segments in one direction. In the
other, sum the last $J$ dyadic blocks and then let $J\to\infty$,
since the omitted fraction tends to $2^{-J}$ by the prime number
theorem. Gap inversion gives the asserted equivalence.

The gap prediction likewise implies exponential convergence on
$\mathcal A$ along the retained dyadic blocks. The reverse argument
above uses all real blocks. Neither exponential prediction is assumed
in (1) or proved here.

For a moving cutoff the [two-sample theorem](moving-law.md) recovers
the equivalence on initial segments without omitting any scales.
[Short prime intervals](regular-short.md) give further bounds even
without a prediction for prime gaps.
