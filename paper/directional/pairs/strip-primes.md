# A power saving below the transition for prime discriminants

Let $U(p)$ be the largest first strict primitive excess among ordered
pairs of Gross lattice types with unequal minima. As in
[the upper bound](unequal-sharp.md), put

$$
 C=\sqrt{64/(13\sqrt3)},\qquad \Delta(p)=Cp^{3/4}-U(p).
$$

**Theorem.** Fix $1/6<t<0.1668$ and $c>0$. For all sufficiently
large $P$, with $L=\log P$,

$$
 \frac{P^{13/8-4t}}{L^3}
 \ll_{t,c} \#\{P<p\le 2P:\ p\text{ prime},\
                        \Delta(p)\le cP^{3/4-t}\}
 \ll_{t,c} \frac{P^{13/8-4t}}{L^2}.                 \tag{1}
$$

In particular every sufficiently large dyadic block has primes with
$\Delta(p)\ll_\epsilon p^{0.5832+\epsilon}$ for each fixed $\epsilon>0$.
This saves any fixed power less than $1/7500$ over $7/12$.
Neither the endpoint $0.5832$ nor the [square-root correction](unequal-secondary-sieve.md)
is asserted. No hypothesis on simultaneous prime values is used.

The [two-interval argument](strip-double.md) extends (1) to $1/6<t<9/52$.

The upper bound is (3) of [the upper curve estimate](unequal-sharp.md)
with $V=cP^{3/4-t}$. The earlier [amplification argument](delay-amplified.md)
counts primes near the transition by controlling the frequency of failure.
Here the expected number of witnesses per integer in a window is already
small by a power of $P$. We sieve the successful integers themselves.
Combining many windows is essential to the bilinear estimate.

## 1. Positive weights on witnesses

It suffices first to prove the lower bound with some fixed constant
in the deficit. Put

$$
 R=P^{1/8},\quad B=P^{1/2},\quad h=P^{-t},\quad
 Y=hP,\quad H=hB,\quad D=h^2B,\quad J=hP^{1/4}.
$$

Take prime indices $r$ for which $X_r=(r/\lambda)^8\in[1.2P,1.8P]$,
where $M_0=4/\sqrt3$ and $\lambda=\sqrt{C/M_0}$. There are
$\asymp R/L$ of them by the prime number theorem. For each $r$ let
$k=r^2$ and take odd integers $w$ prime to $r$ in $((1-h)k,k)$.
Use the moduli

$$
 \mathcal D_r=\{d=4km-w^2:\ M_0\sqrt{X_r}\le d\le
 (M_0+h)\sqrt{X_r},\quad P^-(d)>P^\kappa\},
$$

where $m$ is integral, $P^-$ denotes the least prime factor and
$\kappa>0$ is sufficiently small and fixed. These sets are disjoint
since successive centres differ by $\gg P/R$ and the corresponding
square roots by $\gg B/R$. They satisfy

$$
 D/L\ll|\mathcal D_r|\ll D,\qquad
 \#\{d\in\mathcal D_r:f\mid d\}\ll D(1/f+1/J).       \tag{2}
$$

Indeed the $\asymp hk$ choices of $w$ give distinct classes modulo
$4k$, since two unit roots agree up to sign modulo $k$ and the
interval excludes opposite roots. The interval for $m$ has length
$\asymp J$. The [elementary sieve in Section 3](delay-window.md#3-a-supply-of-moduli-and-control-of-their-divisors)
applies unchanged since $J\gg P^{1/14}$, choosing
$\kappa(4b+6)<1/14$ with its fixed truncation parameter $b$.
A relevant $f$ is prime to $4k$, so there are $O(1+J/f)$ choices
per $w$ before sieving.

Fix smooth nonnegative functions $W,\phi$ of integral one compactly
supported in $(-1/2,1/2)$ and $(0,1)$ respectively. Use the weights

$$
 W_r(l)=W((l-X_r)/Y),\quad
 \phi_d(v)=\phi\left(\frac{v-(1/2-6h)d}{hd}\right),\quad
 S_d(l)=\sum_{4l+v^2\equiv0\bmod d}\phi_d(v),\quad
 \mu_d=\frac1d\sum_v\phi_d(v)=h+O(1/B).
$$

Sum over eligible $r$ and $d\in\mathcal D_r$, writing

$$
 (A_l,B_l)=\sum_{r,d}W_r(l)(S_d(l),\mu_d),\qquad
 \mathcal N=\sum_r|\mathcal D_r|,\quad
 (a_l,b_l)=\frac P{\mathcal N Yh}(A_l,B_l).
$$

If $p$ is prime and $A_p>0$, the [local construction](delay-window.md#2-a-local-construction)
gives $\Delta(p)\ll h P^{3/4}$. Here we use only its deterministic
implication. Indeed $d\equiv3\bmod4$, $r\nmid pd$,
$e=(4p+v^2)/d$ satisfies $1-O(h)\le e/d<1$ and $v<d/2$.
The binary plane has minimum $e$ and $r^2/p^{1/4}=C/M_0+O(h)$.
Substitution in the displayed minimum of three terms there gives the
claim, with no lower bound on $h^3 B$.

## 2. Applying the sieve

Use [Ford and Maynard, Sections 4 and 7](https://arxiv.org/pdf/2407.14368)
with ambient $x=2P$, parameters

$$
 \gamma=0.545,\quad \theta=0.04225,\quad
 \nu=0.12415,\quad \beta=\theta+\nu=0.1664 .
$$

We give the inputs in detail since the pointwise part of their (w)
does not follow with their stated exponent from our normalization.

1. [Type I, (7)](strip-mean.md#5-arbitrary-intervals-and-divisor-weights)
   gives (I) for $a_l-b_l$ with a power saving, including independent
   intervals in the inner sums. It applies since
   $\gamma<5/6-5t/3$. The varying ratio $hd/H=d/B$ stays in a compact
   subset of the positive reals.
2. [Type II, (3)](strip-small.md) gives (II) for all the required
   coefficients. Indeed $4t-5/8<0.0422<\theta$ and $\beta<1/2-2t$.
   The strict margins absorb the constant factors of the dyadic blocks.
   The loss from using $RD$ in place of $\mathcal N$ is $O(L^2)$ by (2).
3. [Prime products in a window](strip-regular.md) proves (b.2) and
   $\sum_p b_p\sim P/L$. This implies (b.1) for a sufficiently large
   fixed $\varpi$. The short-window example of FM Lemma 4.6 by itself
   does not cover the width here.
4. [Divisor moments and the boundary error](strip-mean.md#6-the-pointwise-hypothesis-in-the-polytope-argument)
   give the first half of (w), increasing $\varpi$ if necessary, and
   $a_l-b_l\ge-x^{0.042}$. We use the proof of FM Proposition 7.22
   at $\sigma=\nu$ with the modified boundary estimate there.
   The resulting exponent $1+0.042-\nu=0.91785$ suffices. All
   Type I and II estimates allow arbitrarily large fixed log savings
   after fixing $\varpi$.
5. To avoid counting repeated large factors by their positions, we
   verify (S) of the [sieve calculation](strip-transfer.md).
   For a prime $P^\nu\le q\le P^{1/4}$ use (I) at $m=q^2$,
   summing all such errors inside its absolute-value bound. In fact
   these errors save a power by step 1. Since $b_l\ll P^{0.042}$,
   the comparison contribution is $\ll P^{1+0.042-\nu}$.
   For $q>P^{1/4}$ there are $O(P^{3/4})$ integers divisible by
   such a square. Terms in $a_l$ with $(l,d)>1$ have total mass
   $\ll P^{1-\kappa+o(1)}$ by counting $\ell\mid d,l$ and then
   $\ell\mid v$ as in [the bilinear proof](strip-small.md#2-cauchy-and-overlaps).
   On unit terms the number of roots modulo $d$ is at most
   $2^{\omega(d)}$, by oddness and lifting. The support in $v$
   is shorter than $d$. At most one centre contributes to $l$, so
   this part of $a_l$ is $\ll P^{2t-1/8+o(1)}\ll P^{0.21}$.
   Thus both ranges save a power.

The [polytope weight and rational integral bound](strip-transfer.md)
now give $\sum_p a_p\ge0.0013\sum_p b_p$ for large $P$, using step 4
in the indicated part of the proof. In the original weights this is

$$
 \sum_p A_p\gg\frac{\mathcal N Y h}{L}
 \gg\frac{\mathcal W}{L^3},\qquad
 \mathcal W=YRDh=P^{13/8-4t}.                       \tag{3}
$$

## 3. Distinct primes and fixed multipliers

Each individual witness contributes $O(1)$. No prime belongs to
two windows, each modulus determines its $w$, and every admissible
$v$ satisfies $0<d/2-v\ll H$. By [the collision estimate (8)](strip-small.md#5-forgetting-multiplicities)
the number of ordered pairs of distinct witnesses, summed even over
all integers in the windows, is

$$
 \ll P^{o(1)}\mathcal W(Dh+h)=o(\mathcal W/L^3)
$$

since $Dh=P^{1/2-3t}$. At any integer with at least two witnesses
their number is at most the number of such ordered pairs. Thus
discarding all such integers preserves the lower bound in (3).
This proves the lower bound for distinct primes. Finally one may
replace $h$ everywhere by $\alpha P^{-t}$ for a sufficiently small
fixed $\alpha>0$ depending on $c$. All power margins are strict,
and the constant in the deterministic implication is uniform as
$h\to0$. This gives the stated multiplier.

## 4. A fixed arithmetic progression

Both bounds in (1) still hold on imposing $p\equiv a\bmod Q$,
for **each fixed** $Q\ge1$ and $(a,Q)=1$. The constants and
the threshold may depend on $Q$. Retain the normalization of
Section 1 and restrict both sequences to that class.

The [Type I computation in a progression](strip-classes-i.md)
and [the comparison with prime products](strip-classes-b.md)
apply, the latter giving $\sum_p b_p\sim P/(\varphi(Q)L)$ for the
restricted sequence. For Type II, sum over the finitely many
factor classes $m\equiv j$, $n\equiv a\bar j\bmod Q$ with $j$
a unit. Their indicators are absorbed into the two independent
coefficients. The absolute majorants for (w), (S) and collisions
persist by restriction. This proves the claim.

## 5. What is checked

The proof uses the cited analytic results and the linked derivations.
[StripWindow.lean](../../../lean/GrossCrossings/Directional/StripWindow.lean)
solves the inequalities for the Type II range.
[StripPower.lean](../../../lean/GrossCrossings/Directional/StripPower.lean)
checks the combined exponent conditions, the power of the count and
the logarithmic absorption in Section 3. The [rational check](check_strip_margin.py)
bounds the sieve integrals as described in the [calculation](strip-transfer.md#4-a-rational-margin).
Neither computation proves the analytic estimates.
