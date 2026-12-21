# A relative asymptotic for the moving Frobenius tail

The [two-sided estimate](frobenius-uniform.md#profile) has an explicit
leading term throughout the range where both the threshold and its
distance from the cutoff on a multiplicative scale tend to infinity.
Two mechanisms contribute. In the interior of the sampling face a
short direction gives the usual simplex-width constant, multiplied
by the mass of the available directions. Near the coordinate planes
a single denomination can be exceptional while all the others share
a large divisor. This produces a second term with a different weight.

## 1. Statement

Use the [fixed-maximum sample](frobenius-tail.md#theorem-a) with $n\ge2$
variable coordinates and one fixed coordinate $q$. Thus $a=(a',q)$
is uniform on the jointly primitive tuples with $1\le a_i\le q$,
$f$ is the largest exception for positive coefficients, and

$$
 Z=\frac{f}{(q\prod_{i\le n}a_i)^{1/n}},\quad
 L=q^{1-1/n}/R,\quad m=n-1,\quad r=m-1,\quad
 c_n=\frac{n+1}{2\zeta(n)}.
$$

All sums in $k$ run over divisors of $q$. Use the probability weights

$$
 w_k=\frac{\varphi(q/k)}q,\quad
 \nu_q(k)=w_k\frac{J_m^*(k)}{J_n^*(q)},\qquad
 J_j^*(b)=\prod_{p\mid b}(1-p^{-j}).
$$

For $T>0$ let $h_m(S,T)$ be the density in $S$ of the sum of
coordinates for **Lebesgue measure** on $[0,T]^m$. For $m=1$ take
$\mathbf 1_{0<S<T}$. For $m\ge2$, with $x_+=\max(x,0)$,

$$
 h_m(S,T)=\frac1{(m-1)!}
          \sum_{j=0}^m(-1)^j\binom mj(S-jT)_+^{m-1}.
 \tag{1}
$$

This follows by inclusion-exclusion in the simplex of sum at most
$S$ and differentiation.

<a id="main-term"></a>

**Theorem.** Along every sequence of integers $q\ge2$ and thresholds
$R>0$ with $R\to\infty$ and $L\to\infty$,

$$
 \boxed{\displaystyle
 R^n\Pr_q(Z>R)\ \sim\
 c_n\sum_{k\le L}\nu_q(k)
  +\sum_{L<k<L^n}\nu_q(k)\,
    h_m\!\left(\log\frac{L^n}{k},\log k\right).}
 \tag{2}
$$

The ratio tends to one even when the expression on the right tends
to zero. In three variables the two contributions reduce to
$c_2\nu_q(k\le L)$ and $\nu_q(L<k<L^2)$. In four variables the
second weight is triangular in $\log k$, with height
$\min(\log(L^3/k),3\log(k/L))$.

The proof uses the elementary and geometric estimates of the
[uniformity note](frobenius-uniform.md) and the
[moving-tail proof](frobenius-critical-constant.md). The use of the
Dickman law in §6 is confined to the primorial example.

## 2. The scale of the error

Put $F=F_q(L)=\sum_{k\le L}w_k$, $S_k=\log(L^n/k)$, $T_k=\log k$,
$D_k=\min(\log(k/L),\log(L^n/k))$ for $L<k<L^n$, and

$$
 P=F+\sum_{L<k<L^n} w_k D_k^r .
$$

We shall prove (2) with additive error $o(P)$.
For $m\ge2$, $0<S<mT$,

$$
 h_m(S,T)\asymp_m \min(S,mT-S)^{m-1}.
 \tag{3}
$$

Indeed, scale to $T=1$ and use reflection about $m/2$. Near zero
the density is $S^{m-1}/(m-1)!$ and on the open interval $(0,m)$
it is positive by a neighborhood of the point with equal coordinates
on the slice. Since $\min(S_k,mT_k-S_k)=\min(S_k,n\log(k/L))$
is comparable to $D_k$, (3) and $\nu_q(k)\asymp_n w_k$ for $n\ge3$
give comparability of the right side of (2) to $P$. For $n=2$ use
$\nu_q(k\le L)\ge F$ and $F_q(L^2)\ll F$ from Lemmas 1–2 of the
uniformity note.

We record three consequences of (2)–(3) in that note. The constants
$C>1$ and $a>0$ below are fixed.

- For every $b>0$,
  $\sum_{k\le CL}w_k(k/L)^b=o(F)$.
  Below $\sqrt L$ use the power saving directly. Above it sum
  the local bound $O_C(F/\log L)$ over dyadic intervals with their
  geometric weights.
- A fixed multiplicative neighborhood $[L^a/C,CL^a]$ has $w$-mass
  $O_{a,C}(F/\log L)$. In particular, omitting $D_k\le H$ for any
  fixed $H>0$ from the second term of (2) costs $o(F)$.
- If $r\ge1$,
  $\sum_{L<k<L^n}w_k(1+D_k)^{r-1}=o(P)$.
  Use the preceding observation on $D_k\le H$ and $O_n(P/H)$
  on its complement, then let $H\to\infty$.

If $L\ge q^\epsilon$ for fixed $\epsilon>0$, then
$\sum_{k>L}w_k\le\tau(q)/L$, where $\tau$ is the divisor count.
Even after multiplication by $(1+\log q)^r$ this tends to zero.
Thus (2) follows in this range from (6) in the moving-tail proof.
It suffices henceforth to treat

$$
 L=q^{o(1)}.
 \tag{4}
$$

Indeed any sequence has a subsequence along which $\log L/\log q$
converges, and the two cases cover every possible limit.

## 3. Reducing to one exceptional coordinate

Write $A=a'/q$ and fix $0<\alpha<1$. By (9) of the uniformity note,

$$
 R^n\Pr_q(Z>R,\ \min_i A_i\ge\alpha)
 =c_n(1-\alpha)^n\sum_{k\le L}\nu_q(k)+o(F).
 \tag{5}
$$

On the remaining region use the short relation and the dyadic boxes
in §3 of that note. We measure all probabilities after multiplication
by $R^n$. The contribution with nonzero error in the smallest row
is at most $\epsilon_n(\alpha)F$, where $\epsilon_n(\alpha)\to0$
as $\alpha\downarrow0$.

Suppose the smallest row has zero error. To distinguish the witness
from the actual common divisor used below, write $\kappa=\gcd(t,q)$
for that witness. Use the notation of the uniformity note,
$Y=CL$ for its fixed $C>1$, $s=\sum_i j_i$, $J=Y2^{s/n}$,
$t_*=\log_2(J/\kappa)\ge0$. The contribution of one box and
$\kappa$ is $O_n(w_\kappa 2^{-t_*})$. We have $\kappa\le Y^n$.
When $\kappa\le Y$, summing over all boxes costs
$O_n(w_\kappa\kappa/Y)$, hence $o(F)$ in total by §2.

Suppose now $\kappa>Y$ and at least two rows have nonzero errors.
This requires $n\ge3$. Fix two such rows. Each index $j_i$ there
is at most $t_*$, and all indices are at most $\log_2\kappa$.
After fixing $s$ and the two indices, the remaining $n-2$ indices
have prescribed sum at most $s=n(\log_2(\kappa/Y)+t_*)$.
Their total deficit from $\log_2\kappa$ is at most

$$
 (n-2)\log_2\kappa+2t_*-s
 \le \log_2(Y^n/\kappa).
$$

Thus only $n-3$ exponents are free. Counting by the smaller of
sum and deficit bounds, then summing $(1+t_*)^{n-1}2^{-t_*}$
over the allowed $s$, gives an upper bound

$$
 \ll_n \sum_{Y<\kappa\le Y^n}w_\kappa
  \left(1+\min\big(\log(\kappa/Y),\log(Y^n/\kappa)\big)\right)^{r-1}.
$$

This is $o(P)$ by §2, since changing $Y$ to $L$ shifts both
logarithms by bounded amounts and the excess endpoint interval
has mass $o(F)$.

There remains a witness with exactly one nonzero error. Denote the
corresponding coordinate by $z$ and the other $m$ variable coordinates
by $a_1,\ldots,a_m$ after permutation. Every one of those $m$ is a
multiple of the reduced denominator $q/\kappa$. Put

$$
 v=\gcd(q,a_1,\ldots,a_m),\qquad k=q/v,\qquad a_i=v x_i .
$$

Then $k\mid\kappa$ and $k\le Y^n$. For the rest of the proof we count
**actual tuples** of the following form with $Z>R$, regardless of the
choice of witness,

$$
 (vx_1,\ldots,vx_m,z,q),\quad
 1\le x_i\le k,\quad \gcd(x_1,\ldots,x_m,k)=1,\quad
 1\le z\le q,\quad (z,v)=1,\quad k\le Y^n .
 \tag{6}
$$

These tuples are disjoint for different $k$ with the same distinguished
position. They are also disjoint for different positions for large $q$.
Indeed $v\ge q/Y^n>\sqrt q$ by (4), so two such divisors of $q$ would
share a prime. This prime would divide every coordinate.

We have shown that outside the interior of (5), the tail is covered by
(6) and errors of normalized size $O_n(\epsilon_n(\alpha)F)+o(P)$.
For the matching lower bound we will check that the leading part of
(6) lies entirely outside that interior.

## 4. Counting tuples with a common divisor

The identity behind (6) is

$$
 f(vx_1,\ldots,vx_m,z,vk)=v f(x_1,\ldots,x_m,z,k).
 \tag{7}
$$

For completeness, write an integer as $bz+vN$, $0\le b<v$, uniquely
using $(z,v)=1$. If $b=0$, the coefficient of $z$ in a positive
representation must be a positive multiple of $v$. The largest
exception in this residue is the right side of (7). If $b>0$, the
coefficient of $z$ is $b+vj$ with $j\ge0$, and representability is
equivalent to positive representability of $N+z$ by $(x,z,k)$.
The largest exception here is smaller by $(v-b)z$.

Moreover $z\le f(x,z,k)\le z+f(x,k)\le z+O_n(k^2)$.
For the last bound each residue modulo $k$ is reachable with at most
$k-1$ summands among the $x_i$ by taking a shortest path in the
finite residue group, which has no repeated vertex. The resulting
sums are at most $k(k-1)$. Passing to positive coefficients adds at
most $(m+1)k$.

For one distinguished position the normalized count of **all**
tuples of (6) at a given $k$ is at most a constant times
$w_k(k/L)^n$, since there are $k\varphi(v)$ admissible $z$ and
at most $k^m$ choices of $x$. Therefore $k\le CL$ costs $o(F)$
for any fixed $C$. The tuples with $z\le\sqrt q$ for all
$k\le Y^n$ together cost at most

$$
 O_n\left(\frac{\sqrt q}{qL^n}\sum_{k\le Y^n} k^m\right)
 =q^{-1/2+o(1)}=o(F)
$$

by (4) and Lemma 1 of the uniformity note. The displayed sum can
even include every integer up to $Y^n$.

For $z>\sqrt q$, equation (7) gives
$Z^n=f(x,z,k)^n/(kz\prod_i x_i)$. Fix $0<\eta<1/2$. The tail
condition is bounded below and above by the respective tests

$$
 \prod_i x_i\le \lambda e^{S_k}(z/q)^m,\qquad
 \lambda=1-\eta,\ 1+\eta ,
 \tag{8}
$$

for all sufficiently large $q$, since $k^2/z=o(1)$ uniformly.
Using $1-\eta$ ensures the lower test implies the strict inequality.
When counting (8) we may restore $z\le\sqrt q$ at the cost just
estimated. The upper test also excludes $k>(1+\eta)L^n$.
Choose a fixed $H$ large in terms of $n,\alpha$. In the range

$$
 e^H L<k<e^{-H}L^n
 \tag{9}
$$

either test forces $\min_i x_i/k<\alpha$, since
$\prod_i(x_i/k)\le 2(L/k)^n$. Thus these tuples contribute outside
(5). For $e^{-H}L^n\le k\le(1+\eta)L^n$ the product bound is
$O_H(1)$ and permits only $O_{n,H}(1)$ tuples $x$ per $z$.
The normalized cost is $O_{n,H}(\sum w_k)=o(F)$ by the endpoint
estimate in §2. This justifies (9) for both upper and lower counts.

### A box with a product constraint

For $m\ge2$, $T=\log k$, $0\le S\le mT$ and
$d_*=\min(S,mT-S)$, the number of $x\in[1,k]^m\cap\mathbb Z^m$
with $\prod_i x_i\le e^S$ and $\gcd(x_1,\ldots,x_m,k)=1$ equals

$$
 e^S\left(J_m^*(k)h_m(S,T)
            +O_m((1+d_*)^{m-2})\right).
 \tag{10}
$$

Here are details that keep the error uniform at both ends.
Without the gcd condition the volume is
$\int_0^S e^t h_m(t,T)\,dt$ by logarithmic coordinates.
Formula (1) and reflection about $mT/2$ bound the absolute derivative
away from the finitely many knots by
$O_m((1+\min(t,mT-t))^{m-2})$ for $0<t<mT$. The density is continuous
for $m\ge2$ and zero off $[0,mT]$. In particular, for any real $a$,

$$
 |h_m(S+a,T)-h_m(S,T)|
       \ll_m |a|(1+d_*+|a|)^{m-2}.
 \tag{11}
$$

Extending the volume integral to $-\infty$ and using (11) gives
$e^S h_m(S,T)+O_m(e^S(1+d_*)^{m-2})$.

The indicator of the product constraint on $[1,k]^m$ is decreasing
in each coordinate. Its integer sum is bounded below by the volume
and above by the volume plus all the lower-dimensional integrals with
some coordinates fixed at 1. This follows by iteration of the
one-dimensional sum-integral bounds. In dimension $1\le j<m$, if
$S\ge jT$ the integral is at most $e^{jT}\le e^S$. Otherwise use
$h_j(t,T)\ll_j(1+\min(t,jT-t))^{j-1}$ in the volume formula, where
$\min(t,jT-t)\le d_*+S-t$ for $0<t<S$. Each face costs at most
$O_m(e^S(1+d_*)^{m-2})$, including the zero-dimensional face.

For Möbius inversion substitute $x_i=b y_i$ with $b\mid k$.
This changes $(S,T)$ to $(S-m\log b,T-\log b)$ and leaves $mT-S$
unchanged. Negative first arguments give zero count. For $b=k$ the
box degenerates to a single point, absorbed in the same error with
the density defined to be zero at $T=0$. The new density equals the
old slice restricted to coordinates at least $\log b$, by translation.
The loss is at most
$O_m((\log b)(1+d_*)^{m-2})$. Indeed, integrate over one coordinate
between 0 and $\min(\log b,T)$ and bound the remaining density by
$O_m((1+d_*)^{m-2})$, since both its sum and its deficit are at most
the corresponding original quantities. Sum this bound over the $m$
choices of coordinate. The convergent series
$\sum_{b\ge1}(1+\log b)/b^m$ controls the errors after inversion,
and the main multiplier is $J_m^*(k)$. This proves (10).

### Summing over the distinguished entry

Still assume $m\ge2$. In (9) put $t=z/q$ and
$a=\log\lambda+m\log t$. The argument $S_k+a$ is at most $mT_k$.
If negative it gives zero count. By (10)–(11), for each $z$ the
count in (8) is

$$
 \lambda e^{S_k}t^m
 \left(J_m^*(k) h_m(S_k,T_k)
    + O_n\big((1+D_k)^{m-2}(1+|\log t|)^{m-1}\big)\right).
$$

The error bound also covers negative $S_k+a$ by (11).
The factor $t^m(1+|\log t|)^{m-1}$ is bounded.
In each of the $k$ blocks of length $v$ there are exactly $\varphi(v)$
admissible $z$. Their average of $t^m$ over all blocks is
$1/(m+1)+O_m(1/k)$ by the upper and lower Riemann sums.

To normalize multiply by $R^n/|\mathcal F_q|=1/(qL^n J_n^*(q))$.
Using $e^{S_k}=L^n/k$ gives, for this one position and $k$,

$$
 \frac{\lambda}{n}\nu_q(k)h_m(S_k,T_k)
   +O_n\left(w_k\left((1+D_k)^{r-1}+\frac{(1+D_k)^r}{k}\right)\right).
 \tag{12}
$$

The errors sum to $o(P)$ by §2. There are $n$ disjoint positions,
cancelling the factor $1/n$ exactly.

## 5. The case of three variables and the final comparison

When $m=1$, for $k$ in (9) the test in (8) bounds $x$ by
$\lambda L^2 t/k<k$. Counting integers coprime to $k$ gives

$$
 \lambda\frac{L^2t}k\frac{\varphi(k)}k+O(\tau(k)).
$$

Fix $0<\delta<1/2$. Up to $k\le L^{2-\delta}$ the normalized error
per position is $O(w_k k\tau(k)/L^2)=o_\delta(w_k)$ uniformly.
The same averaging over $z$ as above gives main term
$\lambda\nu_q(k)/2$ per position and negligible rounding error.
For $L^{2-\delta}<k<L^2$ the direct bound $2L^2/k$ for the number
of $x$ gives normalized cost $O(w_k)$. By (3) of the uniformity note,
the sum on this last range is $O((\delta+1/\log L)F)$, by counting
dyadic intervals. This bounds the omitted main terms too.
Taking first $q\to\infty$ and then $\delta\downarrow0$ proves the
same main term as (12) with summed error $o(P)$.

In every dimension, add (5) to the counts in (9). The errors from
the complementary region in §3 are at most $O_n(\epsilon_n(\alpha)F)+o(P)$.
The interior coefficient differs from the desired one by
$O_n(\alpha F)$, and replacing $\lambda$ by one costs $O_n(\eta P)$.
First let $q\to\infty$ with all auxiliary cutoffs fixed, then take
$\eta,\alpha\downarrow0$. This proves (2). $\square$

## 6. Explicit constants for primorials

Let $q=q_X=\prod_{p\le X}p$ as $X\to\infty$, and continue to assume
$L,R\to\infty$. In the range $L^n\le X$ we have

$$
 R^n\Pr_{q_X}(Z>R)\sim
 \frac{e^{-\gamma}(\log L)^{n-1}}{\log X}
 \left(\frac{n^{n-2}}{(n-1)!}+\mathbf 1_{\{n=2\}}c_2\right),
 \tag{13}
$$

where $\gamma$ is Euler's constant. For instance, with four variables
and $\log L\sim b\sqrt{\log X}$ for fixed $b>0$, this gives the
limit $3e^{-\gamma}b^2/2$. The same sequence of moduli can therefore
exhibit any prescribed positive limit by varying the thresholds.

To derive (13) let $K$ have distribution $\nu_{q_X}$. The prime
indicators of $K$ are independent with probabilities

$$
 \frac{1-p^{1-n}}{p(1-p^{-n})}=\frac1{p+1}+O(p^{-2}).
$$

Couple them with independent Bernoulli variables of probabilities
$1/(p+1)$ by using the same independent uniform draws. The expected
absolute difference of the logarithms of the two products is bounded
by $O(\sum_p(\log p)/p^2)=O(1)$. By
[Cellarosi–Sinai, Theorem 1.1](https://arxiv.org/pdf/1010.0035#page=3)
and [their density identification](https://arxiv.org/pdf/1010.0035#page=6),

$$
 \frac{\log K}{\log X}\Longrightarrow U,\qquad
 \Pr(U\in dt)=e^{-\gamma}\rho(t)\,dt ,
 \tag{14}
$$

where $\rho$ is the Dickman function, equal to one on $[0,1]$.
Their normalization uses the logarithm of the last prime, equivalent
to $\log X$ by Bertrand's postulate.

For (13) we need a relative estimate even on shrinking intervals.
For $1\le k\le X$ one has $\nu_{q_X}(k)=\nu_{q_X}(1)a(k)$, extending
the weight by zero off the divisors, where

$$
 a(k)=\mu^2(k)\prod_{p\mid k}\frac{1-p^{1-n}}{p-1}.
$$

The Dirichlet convolution $a=b*(j\mapsto 1/j)$ has multiplicative
$b$ with $b(p)=a(p)-1/p$, $b(p^2)=-a(p)/p$ and all higher prime-power
values zero. Both nontrivial values are $O(p^{-2})$. Hence
$\sum |b(j)|(1+\log j)<\infty$ and

$$
 \sum_{j\ge1}b(j)
 =\prod_p (1+a(p))(1-1/p)=1/\zeta(n).
$$

Summing the convolution against harmonic sums gives
$\sum_{k\le y}a(k)=(\log y)/\zeta(n)+O_n(1)$ uniformly for $y\ge1$.
By (14) at 1, $\nu_{q_X}(K\le X)\to e^{-\gamma}$. Thus
$\nu_{q_X}(1)\sim e^{-\gamma}\zeta(n)/\log X$.

For $L^n\le X$, it follows that on $[0,n]$ the measures of
$\log K/\log L$ multiplied by $\log X/\log L$ converge weakly to
$e^{-\gamma}$ times Lebesgue measure. By homogeneity, the second
term of (2) is asymptotic to

$$
 \frac{e^{-\gamma}(\log L)^{m}}{\log X}
       \int_1^n h_m(n-t,t)\,dt .
$$

The integral equals $n^m/(n\,m!)$. Indeed in the simplex
$\{y\in\mathbb R_{\ge0}^m:\sum y_i\le n\}$ put $t=n-\sum y_i$.
The condition that $t$ be the largest among the $m+1=n$ coordinates
is exactly $y_i\le t$ for all $i$ and implies $t\ge1$.
Slicing with respect to $t$ gives the displayed integral, with
Jacobian one on eliminating one $y_i$. Permuting the coordinates,
including $t$, preserves the simplex measure and ties are null.
The first term in (2) is asymptotic to $c_n e^{-\gamma}\log L/\log X$.
This proves (13).

For comparison, if $\log L/\log X\to b\in(0,\infty)$, applying (14)
to the bounded test in (2) after scaling gives

$$
 \frac{R^n\Pr_{q_X}(Z>R)}{(\log X)^r}
 \longrightarrow
 \mathbf1_{\{n=2\}}c_2\Pr(U\le b)
   +e^{-\gamma}\int_b^{nb} h_m(nb-t,t)\rho(t)\,dt .
 \tag{15}
$$

Here the scaled tests converge uniformly off arbitrarily small
neighborhoods of the endpoints, which have no limiting atoms.
The probabilistic input in (14) is classical. Equations (13)–(15)
use it for the two separate arithmetic terms of (2).
