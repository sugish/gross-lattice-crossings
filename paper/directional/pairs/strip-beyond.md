# Continuing the integral bound beyond the edge

This note extends the [two-interval integral](strip-edge-margin.md).
The statement concerns the sieve weight and its integral. It assumes
the indicated recoveries in the application and supplies no estimates
for Type I, Type II or the comparison sequence.

Take a sufficiently small fixed rational $0<\epsilon<10^{-3}$ and put

$$
 \begin{aligned}
 t&=7/40+\epsilon/8,\quad \theta=3/40+\epsilon,\quad
 b=3/20-\epsilon,\quad \nu=b-\theta=3/40-2\epsilon,\\
 \gamma&=23/40+\epsilon,\quad
 q=7/20+2\epsilon,\qquad r=3/8-\epsilon.
 \end{aligned}
$$

Thus $4t-5/8<\theta$, $b<1/2-2t$, $2t<q<r<(2-5t)/3$
and $\gamma<1-2t$. In fact these inequalities persist for
$1/6<t\le 7/40+\epsilon/8$ with the same sieve parameters.

**Claim.** There is a weight in the class of
[Ford–Maynard, Definition 7.2](https://arxiv.org/html/2407.14368v1)
for which the convolution is nonpositive on $\mathcal H$. After
the recoveries of the edge calculation on the large coordinates
alone, the residual loss is still nonnegative and the lower integral
is greater than $0.015$ for all sufficiently small such $\epsilon$.

## The new coordinates

Use FM (7.1). Proper subsums of a coagulation of a fundamental
vector avoid $[\theta,b]$. Thus in $\mathcal H$, where all
coordinates are at least $\nu$ and their sum is one, every coordinate
is either **middle**, in $[\nu,\theta)$, or **large**, in $(b,1)$.
For vectors in $\mathcal Z$ the same alternatives apply to coordinates
at least $\nu$ if one allows the value one as large.

The part of $\mathcal H$ with only large coordinates is exactly
the union of $D_k=\{\sum_i x_i=1,\ x_i>b\}$ for $2\le k\le6$.
Indeed write $a=1-\gamma$. Keep each coordinate below $a$, split
each coordinate in $[a,2a)$ into two equal parts and split each
coordinate at least $2a$ into three equal parts. Each resulting
coordinate lies strictly between $b$ and $a$, by $a/2>b$ and
$1/3<a$. Thus we have produced a fundamental vector.

For any subvector in $\mathcal Z$, additional coordinates below
$\nu$ have combined mass less than $\theta$. Otherwise a first
partial sum reaching $\theta$ would lie in $[\theta,\theta+\nu)$,
which is forbidden. With a middle coordinate $y$ already present,
start the partial sums at $y$ instead of zero. The same argument
shows $\psi\le\theta-y$. In particular $\psi\le\theta$ always.

## The weight and the sign

Write a subvector in $\mathcal Z$ with all coordinates at least $\nu$
as $m$ middle entries and a list $L$ of large entries. Let $g_0(L)$
be the edge formula with the new $c=(1-b)/2$. It equals one on the
empty list, minus one on singles or triples of mass at most $1/2$,
one on pairs of mass in $(c,1/2)$, and zero otherwise. Set

$$
 g(m,L)=
 \begin{cases}
 g_0(L)&m=0,\\
 -g_0(L)&m=1,\\
 -26&m=2,\ L=\varnothing,\\
 0&\text{otherwise}.
 \end{cases}
$$

Set $g$ to zero outside these subvectors. In the first two cases
the support condition follows from $|\mathbf y|+\psi(\mathbf y)
\le1/2+\theta=\gamma$ whenever the weight is nonzero. In the third
case even $3\theta<\gamma$ suffices. The symmetric piecewise constant
rule has the required finite polytope description by FM Lemma 7.6.

Every subvector of a vector in $\mathcal H$ is available in
$\mathcal Z$. Therefore with $F_0(L)=\sum_{L'\subseteq L}g_0(L')$,
counting subsets of positions, the convolution is exactly

$$
 F(m,L)=(1-m)F_0(L)-26\binom m2.
$$

It vanishes at $m=1$. For $m\ge2$ the list $L$ has at most five
entries because $2\nu+6b>1$. Thus $F_0(L)\ge1-5-\binom53=-14$
and $F(m,L)\le14(m-1)-26\binom m2\le0$.

For $m=0$ use the edge sign calculation. All the same pointwise
checks hold since $1/7<b<1/6$. On this part alone recover the
[three-factor terms](strip-edge-margin.md#2-three-factors) and
[each four-factor pair term](strip-edge-margin.md#3-four-factors-and-disjoint-recovery)
by the same rules with the new $[q,r]$. The two complementary
single-coordinate cuts in the four-factor calculation remain disjoint
since their coordinate sum is less than $1-2b<2q$. These recoveries
only remove individual nonnegative losses. Rational cutoffs allow
the usual separation of the selected prime or prime pair by comparing
integer monomials. No such recovery is needed for middle coordinates.

## Continuity of the residual loss

Integrate the remaining loss on ordered vectors against the FM
projection measure divided by $\prod_i x_i$. Since $14\nu>1$ and
$13\theta<1$, every vector in $\mathcal H$ has at most thirteen
coordinates and at least one large coordinate. For $m\ge2$ project
away the last coordinate. The first two coordinates then lie in
intervals of length $3\epsilon$. The integrand is bounded uniformly
because $x_i\ge\nu>0.073$ and the number of terms is bounded.
Hence the total contribution of this part is $O(\epsilon^2)$.

With only large coordinates, integrate in each of dimensions two
through six on the fixed ordered sum-one simplex, extending by zero
outside $D_k$. The loss and the reciprocal product on its support
are uniformly bounded. Membership tests and the recovery rules
converge pointwise off finitely many affine hyperplanes of measure
zero, so dominated convergence gives the edge integral in the limit.
This uses the indicator rules themselves and requires no persistence
of the order of the one-dimensional breakpoints. The lower integral
therefore tends to the edge value, which
[exceeds $0.0156$](strip-edge-margin.md#5-rational-verification).
This proves the claim for sufficiently small $\epsilon$.

## Two explicit choices

One can make the continuation effective. Take either
$\epsilon=1/12500$ or $\epsilon=1/10000$. On the all-large part
use the upper sums in [the edge calculation](strip-edge-margin.md)
with the present $b,q,r$. In its three-factor table the second
row requires one adjustment. For $1-q-b<s\le1/2$ the true upper
endpoint for $z<q$ is $1-s-b<q$. Integrating the positive integrand
all the way to $q$ still gives an upper bound because $q<1-s$.
All other rows and the four- to six-factor bounds remain valid.
In particular $c<1-r-b<1-q-b<1/2$ and $1-2b<2q$.

For $m\ge2$ let $j$ be the number of large coordinates, so
$1\le j\le5$. At most one of those exceeds $1/2$, hence
$F_0(L)\le 1+\binom j2-(j-1)\le7$ and
$-F\le33\binom m2$. To bound the integral, forget ordering within
each class of coordinates and divide by $m!j!$ by symmetry.
Any two middle coordinates have sum greater than $b$. Indeed
$2\nu>\theta$, their sum is a proper subsum and $[\theta,b]$ is
forbidden. Since $\nu+\theta=b$, the first two middle coordinates
must lie in one half of the square $[\nu,\theta)^2$. Their joint
reciprocal-product integral is at most $\lambda^2/2$, where
$\lambda=(\theta-\nu)/\nu$. Each additional middle coordinate
costs at most $\lambda$.

For fixed middle coordinates the large ones sum to
$U=1-\sum_{\rm middle} x_i\le1-b$. If $j\ge2$ and $U>jb$, put
$w=U-jb$. Their simplex has volume $w^{j-1}/(j-1)!$ and their
product is at least $b^{j-1}(b+w)$ by expansion. The ratio
$w^{j-1}/(b+w)$ is increasing. Thus the total integral over
$j=2,\ldots,5$, including $1/j!$, is at most

$$
 A=\sum_{j=2}^5
 \frac{(1-(j+1)b)^{j-1}}{(j-1)!\,j!\,b^{j-1}(1-jb)}.
$$

If $j=1$, the factor $1/U$ is at most $1/(1-2\theta)$ for $m=2$
and at most $1/b$ otherwise. Combining the bounds gives

$$
 d_{\rm mid}
 \le\frac{33\lambda^2}{4}
 \left(A+\frac1{1-2\theta}
       +\left(A+\frac1b\right)\frac{\lambda}{1-\lambda}\right),
$$

using $\binom m2/m!=1/(2(m-2)!)$ and a geometric majorant
for $m\ge3$.

Run [the rational check](check_strip_beyond.py) with `python -B check_strip_beyond.py`
in this directory. It imports just the logarithm and cell upper
bounds from [the edge checker](check_strip_edge.py). The following
loss caps are in **millionths**. The last column gives a strict
lower bound for the integral in ordinary units.

| $\epsilon$ | $t$ | $d_3$ | $d_4$ | $d_5$ | $d_6$ | $d_{\rm mid}$ | lower bound |
|---|---|---:|---:|---:|---:|---:|---:|
| $1/12500$ | $0.17501$ | 842742 | 135671 | 10268 | 262 | 424 | $0.0106$ |
| $1/10000$ | $0.1750125$ | 843568 | 135967 | 10298 | 263 | 665 | $0.0092$ |

Expected output follows.

```text
epsilon = 1/12500, integral margin > 53/5000
epsilon = 1/10000, integral margin > 23/2500
```
