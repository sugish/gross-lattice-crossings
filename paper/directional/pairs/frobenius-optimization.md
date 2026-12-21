# Research memo: which moduli maximize the supercritical coefficient?

This is a further proposed argument, separate from the fixed-order
results. It concerns the coefficient $H_s(q)$ in
[the supercritical formula](frobenius-supercritical.md).
First define that coefficient for fixed $s>n$. Only then let $s$
decrease to $n$. The error estimate for the original finite moments
at fixed $s$ is not used uniformly as $s\downarrow n$.

Throughout this memo $n\ge3$ (at least four denominations),
$r=n-1$, $\lambda=s/n-1>0$ and $H_s^*=\sup_{q\ge1} H_s(q)$.
Use the weights $\nu_q(k)$ from
[the direction law (5)](frobenius-critical.md), with $\nu_1(1)=1$.

**Claim 1.** Uniformly for every positive integer $q$ and $0<\lambda\le1$,

$$
 \lambda^r H_{n(1+\lambda)}(q)
 =\sum_{k\mid q}\nu_q(k)\,F(\lambda\log k)+O_n(\lambda),
 \qquad F(x)=e^{-x}(1-e^{-x})^r . \tag{A}
$$

**Claim 2.** There is a constant $0<\mathcal M_n<r^r/(r+1)^{r+1}$
such that

$$
 \lim_{\lambda\downarrow0}\lambda^r H_{n(1+\lambda)}^*
     =\mathcal M_n . \tag{B}
$$

Here is a finite-dimensional description. For a union $E$ of
at most $\lfloor n/2\rfloor$ bounded intervals in $(0,\infty)$ set

$$
 \mathcal J(E)=\sum_{j=1}^n(-1)^{j-1}\binom{n-1}{j-1}
   \exp\left(-\int_E(1-e^{-jx})\,\frac{dx}{x}\right).
$$

Then $\mathcal M_n=\max_E\mathcal J(E)$, and an optimizing $E$
contains $(0,b)$ for some $b>0$. The squarefree moduli
$\prod_{\lambda\log p\in E}p$ attain (B) in the limit.
In particular when $n=3$, a single interval $(0,b)$ suffices.
With $I(y)=\int_0^y(1-e^{-u})\,du/u$, this gives

$$
 \mathcal M_3=\max_{b>0}
 \big(e^{-I(b)}-2e^{-I(2b)}+e^{-I(3b)}\big).
$$

Thus for four denominations one may take the product of all
primes below $\exp(b/\lambda)$ with $b$ chosen by this one-variable
optimization. Section 6 proves uniqueness of this cutoff for $n=3$ in
the limiting problem. No finite-$\lambda$ optimality is claimed.

## 1. The coordinate directions

For a fixed multiplier $k$ and an integer primitive direction $b$,
the coefficient uses a uniform $c\in\mathcal C_k(b)$ and an independent
uniform $\theta\in[0,1]$. As in (14) of the supercritical formula, put

$$
 A=\langle(\theta b+c)/k\rangle\in(0,1]^n,\qquad
 U=(g_A W_A(kb))^{-1}\in(0,1].
$$

Using $|\mathcal C_k(b)|=k^n\prod_{p\mid k}(1-p^{1-n})$
in (13)–(14) of that note gives exactly

$$
 H_s(q)=\frac12\sum_{k\mid q}\nu_q(k) k^n
       \sum_{b\ {\rm primitive}}\mathbf E_{c,\theta} U^s . \tag{C}
$$

The part with one nonzero entry of $b$, from the displayed
axis formula following (14), is

$$
 \frac{n}{1+r(1+\lambda)}
 \sum_{k\mid q}\nu_q(k)k^{-\lambda}
 \frac{\displaystyle\sum_{\substack{1\le d_1,\ldots,d_r\le k\\
                             \gcd(d_1,\ldots,d_r,k)=1}}
                (d_1\cdots d_r)^{-1-\lambda}}
      {\displaystyle\prod_{p\mid k}(1-p^{-r})}.
$$

Uniformly in $k,\lambda$, the fraction here equals

$$
 \left(\frac{1-k^{-\lambda}}{\lambda}\right)^r
       +O_n(\lambda^{1-r}).
$$

Indeed the numerator by Möbius inversion is
$\sum_{d\mid k}\mu(d)d^{-r(1+\lambda)}
(\sum_{i\le k/d} i^{-1-\lambda})^r$.
The inner sum differs from $\int_1^k x^{-1-\lambda}\,dx$ by
$O(1+\log d)$. Both quantities are $O(1/\lambda)$.
Replacing $d^{-r\lambda}$ by 1 costs at most $r\lambda\log d$
in that factor. Use $\sum(1+\log d)d^{-r}<\infty$ and the lower
bound $1/\zeta(r)$ for the denominator. Since
$n/(1+r(1+\lambda))=1+O_n(\lambda)$, the coordinate directions
give the required main term of (A).

## 2. Other directions save one power

For each fixed $k$ and $Y\ge1$ we show

$$
 k^n \sum_{\substack{b\ {\rm primitive}\\|\operatorname{supp} b|\ge2}}
 \Pr_{c,\theta}(U>1/Y)
 \ll_n Y^n(1+\log Y)^{n-3}. \tag{D}
$$

Discard the primitivity condition on $c$ for this upper bound.
The cost of taking all $c\bmod k$ independently in the coordinates
is at most $\zeta(n-1)$. Split $A_i\in(a_i/2,a_i]$ with
$a_i=2^{-j_i}$. Put $s_0=\sum j_i$, $J=2Y2^{s_0/n}$, and
$m=\min a_i=a_\ell$. Then $|b_i|\le J a_i/k$.
By (16) of the supercritical formula $k\le Y^n$.

If $b_\ell\ne0$, all the bounds $J a_i/k$ are at least one.
There are $O_n((Y/k)^n)$ choices of $b$. For each such vector,
$A_\ell$ is uniform on $(0,1]$ because $\theta b_\ell$ is uniform
modulo 1 and $c_\ell$ is uniform modulo $k$.
Thus this box contributes $O_n(Y^n m)$ after multiplication by $k^n$.
The sum of $m$ over the boxes converges.

If $b_\ell=0$, then $m\ge1/k$. Conditional on $\theta$, the
probability of this box for each vector is at most
$\prod_i(a_i+1/k)\le2^n\prod a_i$.
At least two nonzero coordinates require $j_i\le\log_2(J/k)$,
so $J\ge k$. There are at most $O_n((J/k)^{n-1})$ choices of $b$
since $b_\ell=0$. The weighted contribution per box is therefore
$O_n(Y^n k/J)$. At fixed $s_0$ choose the indices of two nonzero
coordinates and their exponents. Of the others choose $n-3$
exponents freely, each at most $\log_2 k$, and recover the last
from the sum. This costs
$O_n((1+\log k)^{n-3}(1+\log(J/k))^2)$ boxes.
The sum over $s_0$ with $J\ge k$ of $(k/J)(1+\log(J/k))^2$
is bounded by a geometric series with a polynomial weight.
This proves (D).

Integrating (D) against $sY^{-s}\,dY/Y$ on $[1,\infty)$ gives
$O_n(\lambda^{-(n-2)})$ for the other directions in (C).
All summands are nonnegative, and the weights $\nu_q$ sum to one.
Together with Section 1 this proves (A).

## 3. Retaining the primes on the logarithmic scale

For each $1\le j\le n$,

$$
 \sum_{k\mid q}\nu_q(k) k^{-j\lambda}
 =\exp\left(-\sum_{p\mid q}\frac{1-p^{-j\lambda}}p\right)
       +O_n(\lambda). \tag{E}
$$

Under $\nu_q$, the prime exponents remain independent since the tilt
from $w_k=\varphi(q/k)/q$ is a product of local factors.
For $p\mid q$, the probability of hitting $p$ is
$(1-p^{1-n})/(p(1-p^{-n}))=1/p+O_n(p^{-n})$.
The probability of exponent at least $a$ is $O(p^{-a})$ for $a\ge2$.
Consequently the local factor is
$1-(1-p^{-j\lambda})/p+O_n((1-p^{-j\lambda})/p^2)$, by telescoping
over the successive powers. Taking logarithms and using
$1-p^{-j\lambda}\le j\lambda\log p$ gives (E), uniformly in $q$.

We use the elementary prime measure limit

$$
 \sum_{p}p^{-1}\delta_{\lambda\log p}
       \ \longrightarrow\ \frac{dx}{x}\qquad(0<x<\infty)
$$

on compact subintervals as $\lambda\downarrow0$.
For completeness, the central binomial coefficient bounds
$\sum_{m<p\le2m}\log p\le m\log4$, so dyadic summation gives
$\sum_{p\le X}\log p=O(X)$. In the prime expansion of
$\log(\lfloor X\rfloor!)$ the higher powers contribute $O(X)$
and replacing $\lfloor X/p\rfloor$ by $X/p$ costs $O(X)$.
Thus $\sum_{p\le X}(\log p)/p=\log X+O(1)$ by integral comparison.
Partial summation gives the displayed limit. It also follows directly
that the mass below $a>0$ after weighting by $1-e^{-x}$ is
$O(a+\lambda)$.

## 4. Passing to the supremum

Allow measurable densities $0\le h\le1$ such that

$$
 \int_0^\infty (1-e^{-x})h(x)\,\frac{dx}{x}<\infty .
$$

Write $\mathcal J(h)$ for the same expression as $\mathcal J(E)$
with the indicator replaced by $h$. This notation has a useful
probabilistic interpretation. Take independent Poisson samples with
intensity $h(x)\,dx/x$ on disjoint dyadic intervals and let $X$ be
the sum of all sampled locations. The expected sum for locations below
one is finite and the number of points above one is finite almost
surely. The elementary Poisson generating function gives
$\mathbf E e^{-jX}=\exp(-\int(1-e^{-jx})h(x)\,dx/x)$.
Thus $\mathcal J(h)=\mathbf E F(X)\ge0$. A nonzero intensity gives
a positive value, strictly below $\max F=r^r/(r+1)^{r+1}$ since
a bounded interval away from zero with positive intensity admits
arbitrarily many points with positive probability.

For every such $h$ the liminf in (B) is at least $\mathcal J(h)$.
To see this, truncate to a compact interval in $(0,\infty)$ and
approximate the $n$ integrals simultaneously by indicators of finite
unions of intervals. One can match the $h(x)\,dx/x$ mass of each
cell of a fine partition by a subinterval of that cell.
For each fixed union take all primes with $\lambda\log p$ in the
union and apply (A), (E) and the prime measure limit.

For the reverse inequality choose a sequence approaching the limsup
and integers $q$ attaining the normalized supremum up to $o(1)$.
This is possible since (A) bounds it uniformly. The values are
bounded below by a positive constant by the preceding paragraph.
Since $F(x)\le e^{-x}$, (E) for $j=1$ shows that the measures

$$
 \sum_{p\mid q}\frac{1-p^{-\lambda}}p\,\delta_{\lambda\log p}
$$

have bounded total mass. Extract a weakly convergent subsequence
on the compactified interval $[0,\infty]$. The prime measure limit
and the small-location bound imply that the limit is
$(1-e^{-x})h(x)\,dx/x+a\delta_\infty$ with admissible $h$ and
$a\ge0$. Indeed the limit on compact subintervals is dominated
by the corresponding full prime measure. Each function
$(1-e^{-jx})/(1-e^{-x})$ extends continuously with values $j$ and
$1$ at the two ends. Expanding $F$ and applying (A), (E) gives
the subsequential limit $e^{-a}\mathcal J(h)\le\mathcal J(h)$.
Together with the liminf bound this proves existence of the limit
and an optimizing density. Its strict upper bound follows from the
Poisson description.

## 5. Why only finitely many intervals are needed

Let $h$ maximize $\mathcal J$, and let $X$ be as above.
At $x>0$ the first variation, relative to $dx/x$, is

$$
 Q(e^{-x})=\mathbf E[F(X+x)-F(X)] .
$$

This follows by differentiating the finite sum of exponentials
for perturbations supported in a compact subinterval. The polynomial
$Q(y)$ has degree at most $n$, $Q(0)=-\mathcal J(h)<0$ and $Q(1)=0$.
At an optimum, $h=1$ almost everywhere on the positive set of
$Q(e^{-x})$, and $h=0$ almost everywhere on its negative set.
Otherwise one may increase or decrease the density towards the
appropriate endpoint on a set of positive measure.

The positive set reaches $x=0$. Indeed scaling all locations by $t>0$
corresponds to the admissible density $h(x/t)$, so
$\mathbf E[X F'(X)]=0$ by differentiating at $t=1$.
The differentiation is valid since $xF'(x)$ is bounded on
$[0,\infty)$. The function $F$ increases up to $x=\log n$
and decreases thereafter. Thus
$\mathbf E[(\log n-X)F'(X)]>0$, with strictness from the positive
chance of arbitrarily large $X$. Hence $\mathbf E F'(X)>0$.
This is the derivative of the variation at $x=0$.

There are at most $n-1$ roots in $0<y<1$ since $y=1$ is already a
root. The sign is negative at $y=0$ and positive just below $1$.
Ignoring isolated zeros, the positive set consists of at most
$\lfloor n/2\rfloor$ intervals. In the $x$ coordinate these intervals
are bounded and the first begins at zero. Taking primes in this
union gives the maximum in (B) asymptotically, including the interval
adjacent to zero by the small-location estimate of Section 3.

## 6. The unique cutoff for four denominations

For $n=3$ the one-interval reduction above leaves the objective
$J(b)=L_1-2L_2+L_3$, where $L_j=e^{-I(jb)}$.
Write $y=e^{-b}$, $v=(1-y^2)/b$ for $b>0$. Differentiation gives

$$
 J'(b)=\frac{(1-y)L_1}{b}\,G(b),\qquad
 G(b)=-1+2(1+y)\frac{L_2}{L_1}
      -(1+y+y^2)\frac{L_3}{L_1}.
$$

Since $L_j'/L_j=-(1-y^j)/b$, the sign of $G'(b)$ is the sign of

$$
 \frac{L_3}{L_2}\left(1+2y-y(1-y)\frac{v}{1+v}\right)-2 .
$$

The ratio $L_3/L_2$ is strictly decreasing in $b$.
The positive parenthesis increases with $y$. Indeed with
$b=-\log y$ one has $dv/dy\le v/(yb)$, so its derivative is at least
$2-1-(1-y)v/(b(1+v)^2)\ge3/4$. Thus the product before subtraction
decreases from $3$ to $2/3$, using
$I(jb)-I(b)\to\log j$ as $b\to\infty$.
It follows that $G$ first increases, then decreases. Its limits at
zero and infinity are $0$ and $-1/3$, respectively. This proves
there is exactly one positive root $b_*$, the unique maximizer.

The following intervals admit a rational check:

$$
 1.0176707261555 < b_* < 1.0176707261558,\qquad
 0.100937694713 < \mathcal M_3 < 0.100937694714 .
$$

For reproducibility, use the two endpoints $a<b$ displayed for $b_*$.
Enclose $e^{-z}$ and $I(z)$ between their Taylor sums through degrees
62 and 63. For $I$ the series is
$\sum_{j\ge1}(-1)^{j+1}z^j/(j\,j!)$. All arguments lie in $[0,4]$
and the tails alternate with decreasing magnitudes. Round each
enclosure outward to multiples of $10^{-26}$, using the upper endpoint
of $I$ for the lower endpoint of $e^{-I}$ and conversely.
Substitution gives $4\cdot10^{-14}<G(a)<5\cdot10^{-14}$
and $-7\cdot10^{-14}<G(b)<-6\cdot10^{-14}$.
For the second enclosure, use monotonicity of each $L_j$ to bound
$J(b_*)$ between $L_1(b)-2L_2(a)+L_3(b)$ and
$L_1(a)-2L_2(b)+L_3(a)$.
