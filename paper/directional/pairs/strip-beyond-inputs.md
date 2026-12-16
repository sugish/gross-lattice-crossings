# Comparison and repeated factors when the Type II range starts above its width

Fix $0<\delta\le 0.001$ and put

$$
 t=0.175+\delta/8,\quad \theta=0.075+\delta,\quad
 \nu=0.075-2\delta,\quad b=\theta+\nu=0.15-\delta,\quad
 \gamma=0.575+\delta .
$$

Use the [witness weights](strip-primes.md#1-positive-weights-on-witnesses)
with $x=2P$, $L=\log P$, $h=P^{-t}$, $Y=hP$, $H=h\sqrt P$,
$R=P^{1/8}$, $D=h^2\sqrt P$. Restrict both normalized sequences
$a_n,b_n$ to a fixed reduced class modulo $Q$, and put $w_n=a_n-b_n$.
The conclusions below also hold for $1/6<t\le0.175+\delta/8$
with the same $\theta,\nu,b,\gamma$ and with $h$ multiplied by any
fixed positive constant. The supply estimate there applies since
$1/4-t>1/14$. Thus each centre has $O(D)$ moduli, and their total
number $\mathcal N$ satisfies $RD/L^2\ll\mathcal N\ll RD$.

## 1. Comparison

We verify [Ford–Maynard (b.1) and (b.2)](https://arxiv.org/pdf/2407.14368#page=12)
with $\sum_p b_p\sim P/(\varphi(Q)L)$ and uniform additive error
$E=O_Q(1/L)$ inside the parentheses in (b.2).
The important change is that a test coordinate can now lie in
$[\nu,\theta)$. We use only $u_i\ge\nu\ge0.073$ and $\sum u_i=1$,
so $2\le k\le13$ and the relevant dyadic prime ranges have lower
endpoints $M_i\ge P^{0.07}$.

Here are the box estimates for a single smooth window of centre
$Z\in[1.2P,1.8P]$. We use [the prime-product proof](strip-regular.md#2-prime-tuples-in-boxes)
and [its fixed-class version](strip-classes-b.md), with the following
uniform margins. If a coordinate is at least $0.44$, its dyadic
length $M$ is at least $P^{0.435}$ for large $P$. For every fixed $A$,

$$
 hM L^{-A-2}\ge M^{0.595},
 \qquad 0.435(1-0.595)>0.176>t.
$$

This covers the large-variable argument, including the logarithm in
[Thorner–Zaman, §1.2](https://arxiv.org/pdf/2108.10878#page=3)
with $\epsilon=0.01$ since $7/12+0.01<0.595$. The other factors
are units modulo $Q$. For $Q=1$ use the odd class modulo two.

Otherwise $k\ge3$. Reserve the smallest coordinate as a spare prime.
Form two disjoint groups each of mass at least $0.20$ as follows.

* For $k=3$ the two largest coordinates each exceed $0.28$.
* For $k\ge4$ with largest coordinate at least $0.20$, take it
  alone. The others apart from the spare have total mass above
  $1-0.44-1/4=0.31$.
* If every coordinate is below $0.20$, take terms until their sum
  first reaches $0.20$. This uses less than $0.40$, leaving more
  than $0.40$ even after reserving the spare.

Each group has product of dyadic lengths at least $P^{0.19}$.
Truncate the Fourier integral at $P^{0.18}$. This exceeds $1/h$
by a power and is below both group lengths by a power. Thus the
two mean squares are $O(M^2 L)$ for group length $M$. The spare
prime estimate by Perron is unchanged since $\log M_i\gg L$
and the contour height is $P^3$, also for fixed nonprincipal
characters by [Khale, Theorem 1.1](https://arxiv.org/pdf/2210.06457#page=1).
This gives the box error $O_{A,Q}(YL^{-A})$ for every $A$.
The [convex cutoff](strip-regular.md#3-the-convex-cutoff) now applies
in these bounded dimensions. Each window has prime mass asymptotic
to $Y/(\varphi(Q)L)$, also by the large-variable argument. Summing
with the nonnegative coefficients $P\mu_d/(\mathcal N Yh)$ gives
the claimed normalization since $\mu_d=h+O(P^{-1/2})$ uniformly.

## 2. Divisor moments and the boundary error

The [maximal Type I estimate](strip-mean-sharp.md#5-maximal-intervals)
applies since $1/2<\gamma<1-2t$ and roughness ensures $(Q,d)=1$
eventually. After normalization it gives (I) with a power saving.
Consequently the [divisor truncation](strip-mean.md#5-arbitrary-intervals-and-divisor-weights)
gives $\sum_n |w_n|\tau(n)^A\ll_A P L^{O_A(1)}$ for every fixed $A$.
Only one centre can contribute at $n$, giving

$$
 b_n\ll \frac{D}{\mathcal N h}\le P^{t-1/8+o(1)}\le P^{0.051}.
$$

Thus $w_n\ge-x^{0.051}$. In the
[localized boundary argument](strip-mean.md#6-the-pointwise-hypothesis-in-the-polytope-argument)
with $\sigma=\nu$, the error $S_4$ is
$O(x^{1+0.051-\nu+o(1)})$, with $1+0.051-\nu\le0.978<1-\nu/10$.
This supplies the replacement for the pointwise part of (w)
in that argument only.

## 3. Repeated factors

For some fixed $\eta>0$ we have

$$
 \sum_{\substack{P<n\le2P\\
   q^2\mid n\ {\rm for\ some\ prime}\ q\ge P^\nu}}
 (a_n+b_n)\ll P^{1-\eta}. \tag{S}
$$

For $P^\nu\le q\le P^{1/4}$ use (I) at $m=q^2\le\sqrt P$.
All absolute errors together save a power. The comparison terms
are bounded by $O(P^{1+0.051-\nu})$ on summing $P/q^2$.

For larger $q$ there are $O(P^{3/4})$ possible integers $n$.
Separate the terms of $a_n$ with $(n,d)>1$. A prime $\ell\mid(n,d)$
must divide $v$. Before normalization, for fixed $r,d,\ell$ this
costs $O((1+H/\ell)(1+Y/d))$ by fixing $v$ and counting $n$ in
one class modulo $d$. Since $\ell>P^\kappa$ and $d\asymp\sqrt P$,
the total nonunit mass after normalization is
$O(P^{1-\kappa+o(1)})$ for the small fixed $\kappa$ of the supply
estimate. On units the number of roots modulo $d$ is at most
$2^{\omega(d)}$ by oddness and lifting. The interval for $v$ is
shorter than $d$. Hence the unit part at any $n$ is at most

$$
 \frac{P D}{\mathcal N Yh}P^{o(1)}
 \le P^{2t-1/8+o(1)}\le P^{0.226}.
$$

Since $3/4+0.226<1$, this proves (S). The same bounds allow
discarding the $O(P^\nu)$ integers with $n^\nu$ integral, by
strict monotonicity. Both savings persist under fixed divisor
powers. No second-moment comparison between $\theta$ and $\nu$
is required.
