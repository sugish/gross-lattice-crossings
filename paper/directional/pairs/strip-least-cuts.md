# Two comparisons for the least-prime-factor test

Put $x=2P$, $L=\log x$, $\theta=47/125$, $\nu=31/125=1-2\theta$.
For $u>1$ write $p(u)$ for the least prime factor of $u$. Suppose
$w_n$ is supported on $P<n\le x$ with $\sum_n|w_n|\ll P$.
We treat the [signed sum](strip-least.md#1-the-test)

$$
 S=\sum_{\substack{n=uv,\ u,v>1\\
 n^\theta<u\le n^{1-\theta},\ u/p(u)\le n^\theta\\
 p(u)\le p(v)}}\mu(u)w_{uv}.
$$

The next reduction is two-sided and keeps the original integer
comparisons, even when the same least prime divides both factors.
It supplies a sufficient analytic test for $S=o(P/L)$.

## 1. An exact partition

Restrict both variables to $P^\theta<u,v\le x^{1-\theta}$, which
contains all pairs in the sum. Write $p=p(u)$, $q=p(v)$ and let

$$
\begin{array}{ll}
 A=\mathbf1_{n^{47}<u^{125}},&
 B=\mathbf1_{u^{125}\le n^{78}},\\
 C=\mathbf1_{u^{125}\le n^{47}p^{125}},&
 D=\mathbf1_{p\le q}.
\end{array}
$$

Only the tests $A,B,C,D$ compare the two variables. The row labels
in this table are restrictions on $u$ and $v$ separately. For large
$P$ the exact indicator $ABCD$ on the rectangle within the support
$P<uv\le x$ is as follows.

| Row | Restriction on $u$ | Restriction on $v$ | Indicator |
|---|---|---|---|
| 1 | $p\le P^\nu$ | none | $CD-(1-A)D$ |
| 2 | $p>P^\nu$, $u$ prime | none | $AD$ |
| 3 | $p>P^\nu$, $u$ composite | $v$ prime | $BC$ |
| 4 | $p>P^\nu$, $u$ composite | $v$ composite | $D$ |

In row 1, $C=1$ implies $u\le pn^\theta\le n^{1-\theta}$
and $A=0$ implies $C=1$. In row 2, $u=p$ gives $C=1$ and
$D=1$ gives $u\le v$, hence $B=1$.

In both remaining rows $u\ge p^2>P^{2\nu}>x^\theta$ since
$2\nu>\theta$. In row 3 we have
$p\le\sqrt u\le x^{(1-\theta)/2}<P^\theta<v=q$, so $D=1$.
In row 4 assume $D=1$. Then $v\ge q^2\ge p^2>P^{2\nu}>x^\theta$,
which gives $B=1$. Also
$u/p=n/(vp)\le2P^{1-3\nu}<P^\theta$ since $1-3\nu=.256$.
Thus $C=1$. This proves the table without any squarefreeness
restriction.

## 2. A sufficient estimate with at most two frequencies

Let $\mathcal U_i,\mathcal V_i$ denote the restrictions in row $i$,
including the rectangle. Define

$$
 F_i(\mathbf z)=
 \sum_{u\in\mathcal U_i,\ v\in\mathcal V_i}
 \mu(u)w_{uv}\exp\!\left(i_{\rm im}\,
 \mathbf z\cdot(\log u,\log p(u),\log v,\log p(v))\right),
 \qquad i_{\rm im}=\sqrt{-1}.
$$

Use the following real direction vectors, obtained from the logarithms
of the monomials in Section 1.

$$
 a=(78,0,-47,0),\quad b=(-47,0,78,0),\quad
 c=(-78,125,47,0),\quad d=(0,-1,0,1).
$$

It suffices to have $|F_i(\mathbf z)|\ll P L^{-4}$ when

* $i=1$ and $\mathbf z=\lambda c+\tau d$ or $\lambda a+\tau d$,
* $i=2$ and $\mathbf z=\lambda a+\tau d$,
* $i=3$ and $\mathbf z=\lambda b+\tau c$,
* $i=4$ and $\mathbf z=\tau d$,

uniformly for $|\lambda|,|\tau|\le x^{250}$. Then $S\ll P L^{-2}$.
The single comparison in row 4 only needs $|F_4|\ll P L^{-3}$.

Indeed the two positive integer monomials in each comparison are
at most $x^{172}$. Thus their log difference is zero or has absolute
value at least $x^{-172}$. For each strict or weak comparison use
a smooth cutoff of this difference agreeing at zero with the
specified endpoint convention, making its transition entirely in
one of the adjacent gaps of width $x^{-172}/2$. Cut it off again
outside $[-173L,173L]$. The cutoff has $L^1$ norm $O(L)$, its
first derivative has norm $O(1)$ and its second derivative has
norm $O(x^{172})$. Fourier inversion with kernel $\exp(i_{\rm im}ty)$
therefore costs $O(L)$ in absolute integral per comparison,
by integrating the minimum of $O(L)$, $O(1/|t|)$ and
$O(x^{172}/t^2)$. Frequencies above $x^{250}$ in absolute value
cost $O(x^{-78})$ per cutoff, negligible even with the other
cutoff and $\sum_n\tau(n)|w_n|\ll P^{1+o(1)}$. Each term of the
table has at most two comparisons, proving the assertion.

This estimate uses the displayed row restrictions in the coefficients.
No bound for these twisted sums is assumed to follow from bounds
for unrestricted coefficients with the same four twists.
