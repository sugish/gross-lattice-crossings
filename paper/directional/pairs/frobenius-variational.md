# Which moduli produce the largest Frobenius tails?

For four or more denominations, the largest normalized tail can grow
with the largest coin $q$. This note determines all subsequential
limits after division by the correct power of $\log\log q$. The same
variational constant governs the worst modulus at each sufficiently
large threshold. It has a probabilistic description using prime
divisors on a logarithmic scale.

## 1. Statements

As in [the fixed-maximum problem](frobenius-tail.md#theorem-a), let
$n\ge3$ coordinates vary in $[1,q]$ with one more coordinate fixed
at $q$. The sample is uniform on the jointly primitive ordered tuples.
Let $f$ be the largest integer without a representation using strictly
positive coefficients. Write

$$
 Z=\frac{f}{(q\prod_{i=1}^n a_i)^{1/n}},\quad
 C_n(q)=\sup_{R>0}R^n\Pr_q(Z>R),\quad
 \beta=1-1/n,\quad r=n-2,\quad U_q=\log\log q.
$$

Use $q\ge3$ whenever $U_q$ occurs. On $[0,\infty)$ put

$$
 \mu_q=\sum_{p\mid q}\frac{\log p}{pU_q}\,\delta_{\log p/U_q},
 \tag{1}
$$

with the sum over distinct primes. The possible weak limits as
$q\to\infty$ are exactly $w(t)\,dt$ on $[0,1]$ with $w$ measurable
and $0\le w\le1$ almost everywhere.

Given $w$, let $X_w$ be the sum of the locations of the points of a
Poisson process with intensity $w(t)\,dt/t$ on $(0,1]$. Equivalently,

$$
 \mathbb E e^{-sX_w}
   =\exp\left(-\int_0^1(1-e^{-st})w(t)\frac{dt}{t}\right),\qquad s\ge0.
 \tag{2}
$$

For $b,x\ge0$ use the function

$$
 K_b(x)=h_{n-1}(nb-x,x)
       =\frac1{r!}\sum_{j=0}^{n-1}(-1)^j\binom{n-1}{j}
                              (nb-(j+1)x)_+^r ,
 \tag{3}
$$

where $h$ is the [slice density](frobenius-profile.md). Set $K_b(x)=0$
for $b<0$. Its support for $b>0$ is $[b,nb]$. Write

$$
 \Phi_w(b)=\mathbb E K_b(X_w),\qquad
 \mathcal M(w)=\max_{b\ge0}\Phi_w(b),\qquad
 M_n=\max_{0\le w\le1}\mathcal M(w).
$$

<a id="all-limits"></a>

**Theorem 1.** If $\mu_q\Rightarrow w(t)\,dt$ along a sequence
$q\to\infty$, then

$$
 \sup_{R>0}\left|
 \frac{R^n\Pr_q(Z>R)}{U_q^r}
 -\Phi_w\!\left(\frac{\log(q^\beta/R)}{U_q}\right)
 \right|\longrightarrow0,\qquad
 \frac{C_n(q)}{U_q^r}\longrightarrow\mathcal M(w).
 \tag{4}
$$

The full set of accumulation points of $C_n(q)/U_q^r$ is
$[0,M_n]$, with $0<M_n<\infty$. Every point occurs even with
$q$ restricted to squarefree integers.

<a id="worst-threshold"></a>

**Theorem 2.** One has

$$
 \lim_{T\to\infty}
 \frac{\max_{T<q\le2T} C_n(q)}{(\log\log T)^r}
 =
 \lim_{R\to\infty}
 \frac{\sup_{q\ge2} R^n\Pr_q(Z>R)}{(\log\log R)^r}
 =M_n .
 \tag{5}
$$

Both limits are unchanged if the moduli are required to be squarefree.
The maximum defining $M_n$ is attained. Section 5 gives necessary
conditions on every optimizer. For $n=3$ the [four-denomination theorem](frobenius-cutoff.md)
identifies the unique maximizing density and bounds the constant.
The higher-dimensional optimization remains open here.

## 2. From prime divisors to a measure

The prime sum needed below is

$$
 \sum_{p\le y}\frac{\log p}{p}=\log y+O(1),\qquad y\ge1 .
 \tag{6}
$$

For completeness, $\sum_{m<p\le 2m}\log p\le\log\binom{2m}m\le m\log4$
gives $\sum_{p\le y}\log p=O(y)$ by dyadic summation. In the prime
expansion of $\log(N!)$ the contribution of higher powers is bounded
by $N\sum_p(\log p)/(p(p-1))=O(N)$. Replacing the remaining floors
by $N/p$ costs $O(N)$. Integral comparison for $\log(N!)$ proves
(6).

The terms of (1) beyond 1 have mass at most
$\sum_{p\mid q}\log p/(U_q\log q)\le1/U_q$. By (6) the mass of
any interval $[a,b]\subseteq[0,1]$ is at most $b-a+O(1/U_q)$.
Thus the measures are relatively compact and any weak limit is
dominated by Lebesgue measure on $[0,1]$, with no atoms.

Conversely, fix such a density $w$ and let $T\to\infty$ be arbitrary.
Put $U=\log\log T$. We construct a squarefree $q\in(T,2T]$ with
$\mu_q\Rightarrow w(t)\,dt$. Partition $[0,1-U^{-1/2}]$ into
$O(\sqrt U)$ disjoint intervals of length at most $U^{-1/2}$. Use
primes with $\log p/U$ in each interval. By (6) their total weight
$(\log p)/(pU)$ summed over a cell equals its length up to $O(1/U)$.
Every individual weight is $O(1/U)$. Select primes successively up
to the desired mass $\int_{\mathrm{cell}}w(t)\,dt$, with discrepancy
$O(1/U)$ even if every prime in the cell is needed. Uniform continuity
of test functions and summation of these errors give weak convergence
with the scale $U$.

Let $B$ be the product of the selected primes. Since
$\log B\ll\exp(U-\sqrt U)$, we have $B=T^{o(1)}$.
By Bertrand's postulate choose a prime $\ell\in(T/B,2T/B]$ and set
$q=B\ell$. It is squarefree for large $T$. This last prime has
vanishing weight, and $U_q/U\to1$. The same weak limit holds at
scale $U_q$. This proves the assertion about all possible weak limits.

## 3. The law of the short-direction multiplier

The sum defining $X_w$ can be formed by independent Poisson processes
on successive dyadic intervals. Its expectation is $\int_0^1 w(t)\,dt\le1$, so it converges almost surely. Multiplying the Poisson Laplace
transforms gives (2). For any fixed $a>0$,

$$
 \sup_w\mathbb E e^{a X_w}
 \le \exp\left(\int_0^1(e^{at}-1)\,\frac{dt}t\right)<\infty .
 \tag{7}
$$

In particular weak convergence of the measures $w(t)\,dt$ entails
weak convergence of the laws of $X_w$, by continuity of
$(1-e^{-st})/t$ at zero and uniqueness of Laplace transforms.
The density $w=1$ gives the usual Dickman law, as in
[Cellarosi–Sinai, Theorem 1.1](https://arxiv.org/pdf/1010.0035#page=3).

Now draw $k\mid q$ with the probability weights $\nu_q$ of
[the relative asymptotic](frobenius-profile.md). Define
$X_q=(\log k)/U_q$. The exponents at distinct $p\mid q$ are
independent by the product tilt in
[(4) of the uniformity note](frobenius-uniform.md). The chance that
$p$ occurs at all equals $(1-p^{1-n})/(p(1-p^{-n}))=1/p+O_n(p^{-n})$.
The probability of exponent at least $j\ge2$ is $O_n(p^{-j})$.
By using the same uniform draws for the first-prime indicators as
for Bernoulli variables $I_p$ of mean $1/p$, we obtain

$$
 \mathbb E\left|X_q-\sum_{p\mid q}I_p\frac{\log p}{U_q}\right|
 \ll_n \frac{1}{U_q}\sum_p\frac{\log p}{p^2}.
$$

For fixed $s\ge0$, the logarithm of the Laplace transform of the
Bernoulli sum is

$$
 -\int_{[0,\infty)}\frac{1-e^{-st}}{t}\,d\mu_q(t)
 +O_s\left(U_q^{-2}\sum_p\frac{(\log p)^2}{p^2}\right).
$$

This follows by expanding $\log(1-z)$ for $0\le z\le1/2$ and
using $1-e^{-st}\le st$. It proves $X_q\Rightarrow X_w$ whenever
$\mu_q\Rightarrow w(t)\,dt$. Furthermore $\nu_q(k)\le\zeta(n)w_k$
where $w_k=\varphi(q/k)/q$ is the gcd weight, unrelated to the
limiting density $w(t)$. The [exponential estimate](frobenius-tail.md#exponential-moment)
therefore yields $\sup_{q\ge3}\mathbb E e^{a X_q}<\infty$ for a
sufficiently small absolute $a>0$.

## 4. Proof of the limit statements

Since $r\ge1$, (3) is continuous in both variables and
$K_b(x)\ll_n x^r\mathbf 1_{b\le x\le nb}$ for $b>0$.
For $b\downarrow0$ this is uniformly $O_n(b^r)$. As $b\to\infty$
the expectations at $X_q$ and $X_w$ tend uniformly to zero by the
exponential moment bounds. On compact intervals of $b$, weak
convergence gives convergence of the expectations uniformly in $b$
by continuity and common compact support. In particular
$\sup_{b\ge0}|\mathbb E K_b(X_q)-\Phi_w(b)|\to0$ along the sequence
of Theorem 1.

Put $L=q^\beta/R$ and $b=(\log L)/U_q$. If $L,R\to\infty$,
divide (2) of [the relative asymptotic](frobenius-profile.md#main-term)
by $U_q^r$. The interior term is $O_n(U_q^{-r})$, while the
second term becomes $\mathbb E K_b(X_q)$ by homogeneity.
The latter is bounded, so the relative error becomes $o(1)$ in
absolute value after division. If $R$ stays bounded, the normalized
probability tends to zero and $b\to\infty$. If $L$ stays bounded,
(8) in [the fixed-modulus proof](frobenius-tail.md) bounds the
unnormalized $R^n\Pr_q(Z>R)$ by a constant depending on that bound
for $L$. Here $\max(b,0)\to0$. These cases prove uniformity by
subsequences, since from any thresholds we can extract a subsequence
in one of the three cases. The range of $b$ as $R$ varies is the
real line, proving (4).

The set of measures $w(t)\,dt$ with $0\le w\le1$ on $[0,1]$ is
weakly compact. The same continuity and tail argument shows that
$w\mapsto\mathcal M(w)$ is continuous in this topology. It vanishes
at zero and is positive for $w=1$, since $X_1$ has positive probability
in some interval $(b,nb)$ on which $K_b>0$. A maximizing density
exists, and following the line segment from zero to it gives every
value in $[0,M_n]$. Section 2 and (4) now give precisely the claimed
accumulation points, and give the first limit in (5) since $T$ in
the construction was arbitrary.

For the second limit in (5), if $R\le q^{\beta/2}$ the proof of
(B2) in [the fixed-modulus note](frobenius-tail.md#theorem-b) gives
$R^n\Pr_q(Z>R)=O_n(1)$. The same holds for $L\le1$. In the remaining
range $R^{1/\beta}<q<R^{2/\beta}$, so $U_q/\log\log R\to1$
uniformly. The upper bound follows from relative compactness and
(4). For the lower bound choose a maximizing pair $(w,b)$.
Necessarily $0<b<\infty$. For each large $R$ apply the construction
of §2 with

$$
 T=\big(R(\log R)^b\big)^{1/\beta}.
$$

The selected $q\in(T,2T]$ satisfies $\log(q^\beta/R)/U_q\to b$,
and (4) supplies the matching lower bound. $\square$

## 5. Two necessary conditions at a maximum

For any optimizing pair $(w,b)$ put $X=X_w$ and
$g(t)=\mathbb E K_b(X+t)$ for $0\le t\le1$. Then

$$
 g(1)=(n-1)g(0),\qquad
 w=1\text{ almost everywhere on }(0,\epsilon)\cup(1-\epsilon,1)
 \text{ for some }\epsilon>0.
 \tag{8}
$$

In particular $b>1/n$. These conditions do not determine $w$ on
the middle of the interval.

**First variation.** On any interval away from zero, adding an
infinitesimal nonnegative density $v$ to $w$ gives first derivative

$$
 \int_0^1(g(t)-g(0))v(t)\,\frac{dt}t.
$$

For bounded $v$ this follows by adding an independent Poisson process
of intensity $\delta v(t)\,dt/t$. The chance of two or more points
is $O_v(\delta^2)$ and the one-point term gives the derivative.
For removal use the same addition formula starting from the reduced
density, whose law tends to the original one as $\delta\downarrow0$.
Taking perturbations toward 1 or 0 on measurable subsets gives

$$
 w=1\ \text{a.e. on }\{g>g(0)\},\qquad
 w=0\ \text{a.e. on }\{g<g(0)\}.
 \tag{9}
$$

**Scaling and the endpoint.** The variable $X$ has no atom at any
positive point. To see this, on $[\eta,1]$ the sum conditional on
having at least one jump has a density, independent of the smaller
jumps. If the total intensity is infinite, the no-jump probability
on $[\eta,1]$ tends to zero. For finite intensity condition directly
on the total number. Thus $X$ almost surely avoids all the positive
knots of $K_b$. The function and its derivatives away from the knots
are bounded for $b$ in a small compact neighborhood of the optimum.
Differentiating at the interior optimizer $b$ and using homogeneity
gives

$$
 \mathbb E[X K_b'(X)]
 =r\,g(0)-b\,\partial_b\Phi_w(b)=r\,g(0),
 \tag{10}
$$

where the prime denotes the $x$ derivative. The possible atom at
zero causes no difficulty because $K_b$ vanishes near zero.

For a bounded Borel function $f$ the Poisson sum identity gives

$$
 \mathbb E[X f(X)]=\int_0^1\mathbb E[f(X+t)]\,w(t)\,dt .
$$

Indeed, first sum the contributions of points in $[\eta,1]$ to
$X f(X)$. Condition on the smaller points and expand by the number
of points in $[\eta,1]$. Designating one of $j$ points replaces
$j/j!$ by $1/(j-1)!$, yielding the integral over $[\eta,1]$.
The discarded part has mean at most $\eta\|f\|_\infty$ in absolute
value. Take $f=K_b'$ with any bounded choice at its knots.
The function $g$ is Lipschitz and $g'(t)=\mathbb E K_b'(X+t)$
almost everywhere by Fubini. Using (9) and the vanishing of the
derivative almost everywhere on the level set $\{g=g(0)\}$ gives

$$
 r g(0)=\int_0^1 w(t)g'(t)\,dt
       =\int_0^1\frac{d}{dt}(g(t)-g(0))_+\,dt
       =(g(1)-g(0))_+ .
$$

As $g(0)=M_n>0$, this proves the first identity in (8) and forces
$w=1$ near 1. Positivity at 1 implies $nb>1$ by the support of $K_b$.

**Behavior near zero.** The function $K_b$ is unimodal on its
support. Indeed it is the $r$-dimensional volume in $y$ of

$$
 0\le y_i\le x\quad(1\le i\le r),\qquad
 0\le nb-x-\sum_i y_i\le x .
$$

This region is convex in $(x,y)$, so
[Brunn's section theorem, §1.3](https://www.mimuw.edu.pl/~nayar/iicg_2018/iicg.pdf#page=3)
makes $K_b^{1/r}$ concave on $[b,nb]$. At a point of maximum $x_0$,
$(x_0-x)K_b'(x)\ge0$ wherever the derivative exists.
Consequently $x_0 g'(0+)\ge\mathbb E[XK_b'(X)]=r g(0)>0$.
Here the right derivative follows by dominated convergence and
absence of atoms at the knots. Equation (9) now forces $w=1$ near
zero. $\square$
