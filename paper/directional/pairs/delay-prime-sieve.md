# Removing the logarithm at the local counting threshold

Write $L=\log P$ and use the [unequal-minimum deficit](delay-window.md)
$\Delta(p)=Cp^{3/4}-U(p)$. For any positive $V=V(P)$ with

$$
 P^{7/12}=o(V),\qquad V=o(P^{5/8}L)
$$

we have

$$
 \#\{P<p\le 2P:\ p\text{ prime},\ \Delta(p)\le V\}
 \sim \frac{832\lambda}{21C}(2^{3/8}-1)\frac{VP^{3/8}}{L^2}.
 \tag{1}
$$

For some absolute constant $K>0$ the count at $V=K P^{7/12}$ is
$\asymp P^{23/24}/L^2$. This is the transition between the two terms
in the [upper bound (3)](unequal-sharp.md). In fact that bound gives
an upper estimate $O((V/P^{7/12})^3)$ for the ratio of the count
to the right side of (1). Thus the ratio tends to zero for
$V=o(P^{7/12})$, and the constant in (1) cannot hold at all
sufficiently small fixed multiples of $P^{7/12}$. The exact asymptotic
at a fixed multiple and prime attainment at the square-root scale
remain open. [Prescribing local signs](delay-amplified.md)
extends the order of magnitude to **every** fixed positive multiplier
and produces primes with $\Delta(p)=o(p^{7/12})$.

The [smoothed estimate](delay-smoothing.md) uses $P^{7/12}L^{1/3}=o(V)$.
The saving comes from applying an upper-bound sieve to a **square**
on the primes. For close but unequal frequencies, the inverse in the
completed quadratic sum has a useful rational approximation because
the original moduli lie in one short interval.

[`DelayInverse`](../../../lean/GrossCrossings/Directional/DelayInverse.lean)
checks the arithmetic of Section 3, including the zero shift, the signed
inverse identity, reduction of its denominator, and the bounds for the
nonresonant range. The sieve, exponential sums and prime counts are
paper proofs.

## 1. Setup and reduction

Keep the [weighted local test](delay-smoothing.md#1-a-weighted-local-test)
and its notation, now with

$$
 h=P^{-1/6+o(1)},\quad B=\sqrt P,\quad
 H=hB,\quad Y=hP,\quad U=1/h,\quad R=P^{1/1000}.
$$

Here $U$ alone denotes the reciprocal width. Sections 1–3 require
no positive constant lower bound on $h^3 B$, since both $hN$ and
its reciprocal are $P^{o(1)}$. All estimates below
are uniform over the intervals $I$ and prime indices $r$ there.
For $d\in\mathcal D$ let $S_d(n)=\sum_{4n+v^2\equiv0\bmod d}w_d(v)$,
$S=\sum_d S_d$. Recall

$$
 N=|\mathcal D|\asymp h^2B,\quad
 M_f=\#\{d\in\mathcal D:f\mid d\}\ll N(1/f+1/J),\quad
 J\asymp hP^{1/4}=P^{1/12+o(1)} .
$$

In particular $N^2B\asymp YhN$. The proofs of (3), (4) and the
estimate for reduced denominators $f<H$ in
[the smoothed argument](delay-smoothing.md#2-the-local-main-term)
still apply. Indeed $D^2\le P^{1/50}=o(J)$, $H^2\le Y$ and the
small-denominator loss there is $O(1/(L\log L)+L^2/J+P^{o(1)}/J)$.
Thus, for fixed $A>1$, the local main term $S_0(p)$ is at least
$c_A hN$ except for $O(A^{-2}Y/L)$ primes in $I$, and all remaining
frequencies with $f<H$ have summed square $o(Y(hN)^2/L)$ on integers.

Write $c_d(a/f)$ for the coefficient at the reduced fraction $a/f$,
$f\mid d$, namely

$$
 d^{-1}\sum_v w_d(v)\,\mathrm e(a\overline4 v^2/f),
 \qquad \mathrm e(t)=\exp(2\pi i t).
$$

For $H\le f<d/R^8$ the same
[large-denominator bounds](delay-smoothing.md#3-the-remaining-frequencies)
give a summed square on integers of

$$
 \ll Y hN R^{-8+o(1)} + N^2 B R^{-24+o(1)} .
$$

Indeed each $f$ divides $O(1)$ of the $d$, and for a fixed $d$ the
sum of the squared coefficients in this range is
$\ll B^{-2}P^{o(1)}(Hd/R^8+H^2)$ by (6) there. The off-diagonal
bound uses $\sum_{f\mid d,\ f<d/R^8} f^{3/2}\le (d/R^8)^{3/2}P^{o(1)}$.

Let $T_d$ consist of the frequencies with $f\ge d/R^8$ in $S_d$.
We prove

$$
 \sum_{p\in I,\ p\ {\rm prime}}\left|\sum_d T_d(p)\right|^2
 \ll Y hN/L. \tag{2}
$$

## 2. A sieve bound on each period

Put $Z=R^{1/10}$, $G=\sum_{m\le Z}\mu^2(m)/\varphi(m)\gg\log P$
by the positive density of squarefree integers. Define real weights
$\lambda_e$ supported on squarefree $e\le Z$ by

$$
 y_m=\sum_{m\mid e}\lambda_e/e=
 \frac{\mu(m)}{\varphi(m)G}\mathbf1_{m\le Z}.
$$

Möbius inversion gives $\lambda_1=1$ and
$|\lambda_e|\le e/\varphi(e)$. The nonnegative weight
$W(n)=(\sum_{e\mid n}\lambda_e)^2$ is one on primes above $Z$.
Write $\mathbb E$ for uniform average over a common period of
the functions in question. For $V_d=d/\varphi(d)$ we have

$$
 \mathbb E[W(n)\mid n\equiv a\bmod d]
 \le V_d^4\tau((a,d))^2/G. \tag{3}
$$

In the divisor sum write $e=bs$ with $b\mid(a,d)$ and $(s,d)=1$.
For fixed $b$ the conditional mean square of
$\sum_{s\mid n,\ (s,d)=1}\lambda_{bs}$ equals

$$
 \sum_{(k,d)=1}\varphi(k)
 \left|\sum_{k\mid s,\ (s,d)=1}\lambda_{bs}/s\right|^2 .
$$

This follows by expanding and using $(s,t)=\sum_{k\mid(s,t)}\varphi(k)$.
The inner sum is $b\sum_{c\mid d}\mu(c)y_{bkc}$ by inclusion-exclusion.
Here $bkc$ must be squarefree to contribute, giving an absolute bound
$V_d^2/(\varphi(k)G)$, zero for nonsquarefree $k$ or $k>Z$.
Cauchy–Schwarz over $b$ proves (3).

We need the following consequence for some fixed $C_1$.

$$
 \mathbb E[W(n)|T_d(n)|^2]\ll h V_d^{C_1}/L . \tag{4}
$$

First, $S_d-T_d$ has ordinary mean square
$\ll P^{o(1)}(h^2+h/R^8)$ by (6) of the smoothed argument and
orthogonality, including now all $f<H$. The factor $\tau((n,d))^2$
costs at most $P^{o(1)}$ here.
For $S_d$ itself the mean of $\tau((n,d))^2 |S_d(n)|^2$ is
bounded by a constant times

$$
 d^{-1}\sum_{\substack{v,v'\text{ in the support}\\d\mid(v-v')(v+v')}}
 \tau((v,d))^4 ,
$$

since $d$ is odd and $(n,d)=(v^2,d)$. Put
$\tau(t)^4=\sum_{a\mid t}\rho(a)$ with nonnegative multiplicative
$\rho$. One can assign $g\mid d$, $g\le\sqrt d$, to one of
$v-v',v+v'$ and $d/g$ to the other, with each assigned divisor
dividing its coordinate. For fixed $a\mid d$ the condition $a\mid v$
restricts the first coordinate to at most one class modulo $[g,a]$
once the second coordinate is fixed. Both ranges have length $O(H)$.
Thus before division by $d$ we have the upper bound

$$
 \ll \sum_{\substack{g,a\mid d\\g\le\sqrt d}}
 \rho(a)(1+Hg/d)(1+H/[g,a])
 \ll H V_d^{31}.
$$

Indeed the terms other than $H/[g,a]$ cost at most
$(1+H/\sqrt d+H^2/d)P^{o(1)}=o(H)$, and the sum of
$\rho(a)/[g,a]$ has local factors at most
$1+\sum_{j\ge1}((j+1)^5-j^5)/\ell^j=1+31/\ell+O(\ell^{-2})$
at primes $\ell\mid d$. This proves (4) by (3).
Finally $\sum_{d\in\mathcal D} V_d^{C_1}\ll N$. Expand the product
using $(1-1/\ell)^{-C_1}\le1+C_2/\ell$ with fixed $C_2$ and apply
the bound on $M_f$. The resulting series with $1/f^2$ converges
and the term with $1/J$ costs $P^{o(1)}/J$ after normalization.

## 3. Comparison of close frequencies

Majorize the interval by a fixed nonnegative smooth compactly
supported bump scaled to length $Y$ about its midpoint. Insert $W$
in the sum in (2) and sum on integers with this bump. On expanding
$W$, its additive frequencies $s/\ell$ have $\ell\le Z^2=R^{1/5}$
and total absolute coefficient mass at most $Z^{2+o(1)}$. Indeed
each condition $[e_1,e_2]\mid n$ has absolute Fourier mass one.

For a fixed shift $s/\ell$ and reduced frequencies $a/f,b/g$ of
$T_d,T_{d'}$, put $f=d/i$, $g=d'/j$, so $i,j\le R^8$. Define

$$
 \theta=a/f-b/g+s/\ell,\qquad
 m=fg\ell(\theta-\operatorname{nint}(\theta)),\qquad
 K=fg\ell/Y\asymp U\ell/(ij),
$$

with a fixed nearest-integer convention. If $m=0$, then $f\mid g\ell$,
so $d\mid i\ell(d'-d)$. Since $|d'-d|\ll hB$, this forces $d=d'$.
After summing over shifts, all zero frequencies therefore contribute
at most

$$
 \ll Y\sum_d\mathbb E[W(n)|T_d(n)|^2]\ll YhN/L
$$

by (4), using exactly the constant coefficient over the common period.

For $m\ne0$ the bump contributes
$O(Y(1+|m|/K)^{-10})$ by Poisson summation. For fixed $d,d',i,j$,
$m$ is a multiple of $t=(f,g)$, with at most $t$ pairs of frequencies
per $m$ since the differences modulo one have this multiplicity
even before imposing coprimality. Thus the sum of these bounds is
$O(YK)=O(fg\ell)$, or $O(fg\ell R^{-9})$ for $|m|>KR$ by
comparison with an integral. If $t>KR$, the tail bound follows also
from $t(K/t)^{10}\ll KR^{-9}$.

The bound $|c_d(a/f)|\ll\sqrt f/B$ gives a total of

$$
 \ll \ell B\,(ij)^{-3/2} \tag{5}
$$

per $d,d',i,j$ for $m\ne0$. We now save a power on average.
Pairs with $(d,d')>R^3$, including $d=d'$, cost a fraction
$O(R^{-3+o(1)})$ in the sum of these bounds by summing $M_s$
over $s\mid d$, $s>R^3$. Henceforth $t\le R^3$ and $d\ne d'$.
Discard $|m|>KR$ as above. The ranges

$$
 0<|m|<K/R^8 \qquad\text{or}\qquad
 (m,\ell(d'-d))>R^9
$$

contain at most $O(KR^{-8+o(1)})$ possible integers $m$.
For the second condition sum $2KR/s$ over positive divisors
$s>R^9$ of $\ell(d'-d)$. Even with multiplicity $R^3$ their
contribution is bounded by (5) times $O(R^{-5+o(1)})$.

It remains to improve the individual coefficient $c_d(a/f)$.
Write $\bar a$ for the inverse modulo $f$. Reduction modulo $f$
gives $m\bar a=g\ell+vf$ for some integer $v$. Hence

$$
 jm\bar a=(jv+i\ell)f+\ell(d'-d),\qquad
 \frac{\bar a}{f}=\frac{jv+i\ell}{jm}+\beta,\quad
 |\beta|\ll \frac{i\ell h}{j|m|}. \tag{6}
$$

The divisor cancelled from the fraction on the right divides
$\ell(d'-d)$, and is at most $j(m,\ell(d'-d))$. Its reduced
denominator $q$ satisfies

$$
 U R^{-33}\ll q\le j|m|\ll U R^2.
$$

In fact $q\ge |m|/R^9$ and $|m|\ge K/R^8$.

To use (6), put $T=f/(hd)=U/i$. Completing the quadratic sum
modulo odd $f$ gives, up to a constant of modulus one,

$$
 c_d(a/f)=\frac{\sqrt f}{dT}
  \sum_{n\in\mathbb Z}\widehat\phi(n/T)
   \mathrm e(-\bar a n^2/f+\gamma n)
$$

for a real $\gamma$ from translating $w_d$. Here the factor
$\overline4$ in the original quadratic coefficient gives exactly
$-\bar a$ after completion. For an arbitrary rational quadratic
coefficient $b_0/q$ in lowest terms and any real linear term, a
sum over an interval of length $D_1$ is
$O((1+D_1/q)\sqrt q\log(2q))$. Split into intervals of length at
most $q$ and use Fourier inversion modulo $q$. Complete quadratic
sums have absolute value at most $\sqrt{2q}$ by squaring and summing
over differences, and the normalized Fourier coefficients of the
linear twist on each interval have absolute sum $O(\log(2q))$ by
the geometric series bound. This includes even $q$.

Partial summation against $\widehat\phi(n/T)\mathrm e(-\beta n^2)$
now gives

$$
 |c_d(a/f)|\ll \frac{\sqrt f}{B}
  (1+|\beta|T^2)\log(2q)
  \left(q^{-1/2}+\frac{\sqrt q}T\right)
 \ll \frac{\sqrt f}{B}R^{-50}.
$$

Indeed apply the interval estimate on $|n|\le T$ and dyadic tails,
using rapid decay of the transform and its derivative. We have
$|\beta|T^2\ll K/|m|\le R^8$, $T\ge U/R^8$ and
$U=R^{1000/6+o(1)}$. Summing (5) with these savings, then summing
over shifts, costs at most

$$
 \ll N^2B R^{-3+1/5+1/5+o(1)}=o(YhN/L).
$$

This proves (2).

## 4. Consequences for primes

For fixed $A>1$ the bounds of §1 and (2) show that the number
of primes in $I$ with $S(p)=0$ is

$$
 \ll \left(A^{-2}+o_A(1)+\frac{C_A}{h^3B}\right)\frac{Y}{L}.
 \tag{7}
$$

Thus if $h^3B\to\infty$ the exceptional count is $o(Y/L)$, by
letting $A$ grow after $P$. For (1) choose $h=P^{-1/6}\omega$
where $\omega\to\infty$ arbitrarily slowly and
$\omega=o(V/P^{7/12})$. The
[local-to-global calculation](delay-window.md#7-exact-frequency-of-small-deficits)
applies with $hP^{1/8}=o(V/P^{5/8})$. Indeed the geometric error
$O(hP^{3/4})$ is $o(V)$ and the total exception count over the
partitions is $o(VP^{3/8}/L^2)$. The center lengths, overlaps and
prime number theorems in that calculation are unchanged.

For a fixed large $A$, then a sufficiently large fixed $H_0$, set
$h=H_0P^{-1/6}$. Take disjoint intervals of length $Y$ centered at
$(r/\lambda)^8$ in $[1.1P,1.9P]$ for prime $r$. There are
$\asymp P^{1/8}/L$ such centers by the prime number theorem and
the spacing is $\gg P^{7/8}$. The same short-interval prime number
theorem gives $\asymp Y/L$ primes per interval. By (7) a positive
proportion have $S(p)>0$. Each then has $\Delta(p)\ll hP^{3/4}$
by the local construction and Lipschitz continuity of $F$ at
$z_*$. This proves the claimed lower bound for a fixed $K$.
Conversely (4) of the [geometric estimate](delay-window.md#1-fixing-the-index-before-optimizing-the-shape)
places all such primes in intervals of length $O_K(P^{5/6})$
at the same kind of centers throughout the dyadic block. Summing
the prime upper bounds over the centers gives the matching upper bound.
