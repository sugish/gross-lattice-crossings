# Strictly below the atom at 25

For a prime $p>3$ take the $N(p)$ unordered pairs of distinct
maximal-order types with identical signed primitive Gross counts at
every positive integer $n<p/6$. Let $h_X,h_Y$ be their first strict
excesses in the two directions. Put $D_X=6h_X-p$, $D_Y=6h_Y-p$ and
$R=\max(D_X,D_Y)/\min(D_X,D_Y)$. See the [ratio law](ratio25.md)
for the limiting mass at 25 and the [upper exceptions](ratio-extremes.md)
for values above 25. We study strict misses from below.

**Theorem 1 (edge of the continuous distribution).** With the uniform
probability on the full set of $N(p)$ pairs, as $\epsilon\downarrow0$,

$$
 \lim_{p\to\infty}\Pr_p(25-\epsilon<R<25)
   =\frac{\sqrt2+\sqrt6}{40\pi}\sqrt\epsilon
     +\frac{\sqrt6}{2400\pi}\epsilon+O(\epsilon^{3/2}).
$$

The inner limit runs through primes with $\epsilon$ fixed. The
denominator of the probability includes the atom.

**Theorem 2 (the last gap).** For every prime $p>3$ and every
retained pair with $R<25$,

$$
 \boxed{\quad (p+864)(25-R)\ \ge\ 714 .\quad}
$$

Equality occurs for exactly one unordered pair if $p\equiv88\pmod{119}$
and for no pair otherwise. In particular, writing $R^-(p)$ for the
largest value strictly below 25 when one exists,

$$
 \liminf_{p\to\infty}p(25-R^-(p))=714 .
$$

Theorem 1 reflects the cusp of the space of marked planes. In Theorem 2
each equality pair at a prime $p\ge4096$ comes from two types whose
common short vectors span just a line. Such pairs have vanishing probability
in Theorem 1.

## 1. Inverting the shortest-generator chart

Use [the marked plane theorem](marked-planes.md) and
[the chart for equality](ratio25.md#2-a-chart-for-equality).
For clarity, the chart also covers ratios below 25. In the marked
cyclic line modulo 12 choose a shortest representative $U$ among
all four generators. It is primitive, so complete it to an oriented
basis $(U,V)$, centering $V$ along $U$. With $H$ the plane form put

$$
 S=H[U],\qquad z=x+iy=\frac{-\langle U,V\rangle+i\sqrt{\det H}}{S},
 \qquad |x|\le1/2.
$$

In the two sign classes the normalized candidate squared lengths are
$|j+12m+12nz|^2$ for $j=1,5$ and integers $m,n$. The minimum for
$j=1$ is 1 and the minimum for $j=5$ is $R$. Apart from null sets the
choice of $U$ is unique up to sign, since equal lengths of vectors
other than a sign pair impose a nontrivial linear equation on the
Gram matrix. Centering $V$ is unique off the two vertical edges.
Simultaneous negation of the basis leaves $z$ unchanged. Thus the chart
has multiplicity one almost everywhere, with area $dx\,dy/(8\pi y^2)$.

Write $w=-1/z=u+iv$, $t=|u|$, and $W=t^2+v^2$. In these coordinates
the same lengths become

$$
 \frac{|(j+12m)w-12n|^2}{W}.
$$

Testing $j=1,m=0,n=\pm1$ gives $t\le6$. Centering gives $W\ge2t$.
The equality criterion in the original chart gives $R<25$ precisely
for $t>6/5$. In that event the test $j=5,m=0,n=\pm1$ gives

$$
 25-R\ge (120t-144)/W.
$$

**Exact strip for small widths.** Put

$$
 F(t)=
 \begin{cases}
  120t-144 & 6/5<t\le18/5,\\
  240t-576 & 18/5<t\le6 .
 \end{cases}
$$

For $0<\epsilon\le1/8$, the entire event, up to null boundaries, is

$$
 6/5<t\le6,\qquad W\ge2t,\qquad F(t)<\epsilon W .
$$

Indeed among the candidates in class 5 with $m=0$ we choose the
multiple of 12 closest to $5u$. Its squared length is $25-F(t)/W$,
using $|n|=1$ up to $18/5$ and $|n|=2$ thereafter. This proves
necessity.

For sufficiency, assume these three inequalities. If $v\ge7$,
terms with $m\ne0$ in either class cost at least $49v^2/W>25$.
Otherwise $W<85$, so $120t-144<85/8$ and $t<13/10$. Here
$v^2/W\ge1-t/2>7/20$. In class 1 the terms with $m\ne0$ cost at
least $121v^2/W>1$. In class 5 the terms with $m\ne0,-1$ cost at
least $289v^2/W>25$. For $m=-1$, the closest multiple of 12 to
$-7u$ has $|n|=1$. The best squared length in this row is

$$
 49-(168t-144)/W=25-F(t)/W+24(W-2t)/W,
$$

which cannot improve the $m=0$ choice. In both ranges the minimum
of class 1 is exactly 1 by $t\le6$, and the other minimum exceeds
$25-\epsilon$. Thus the chosen first vector is a shortest generator
and the coordinates are centered, completing the converse.

Inversion preserves hyperbolic area. Integrating in $v$ and
including both signs of $u$ gives the exact limiting probability

$$
 P(\epsilon)=\frac1{4\pi}\int_{6/5}^{6}
    \frac{dt}{\sqrt{\max(2t,F(t)/\epsilon)-t^2}}.
$$

The radicand is positive. For $t<13/10$ use $2t-t^2>0$, and for
$t\ge13/10$ use $F(t)/\epsilon\ge96$.

**Expansion.** Set $a=6/5$, $b=18/5$, $D=2a-a^2$, and
$s=144/(120-2\epsilon)$. The maximum switches from $2t$ to
$F(t)/\epsilon$ at $s$. On $[a,s]$ the integral before division by
$4\pi$ is $2a\epsilon/(120\sqrt D)+O(\epsilon^2)$ by Taylor's formula.
On $[b,6]$ it is $\sqrt\epsilon\int_b^6 F^{-1/2}+O(\epsilon^{3/2})$
since $F$ stays positive.

For the middle piece let $r$ be the smaller root of
$120(t-a)-\epsilon t^2=0$. Then $r=a+a^2\epsilon/120+O(\epsilon^2)$,
and $s-r=D\epsilon/120+O(\epsilon^2)$. Factoring the radicand gives

$$
\begin{aligned}
 \sqrt\epsilon\int_s^b
 \frac{dt}{\sqrt{(t-r)(120-\epsilon(t+r))}}
 &=
 \frac{2\sqrt\epsilon}{\sqrt{120}}
       \bigl(\sqrt{b-r}-\sqrt{s-r}\bigr)+O(\epsilon^{3/2})\\
 &=\sqrt\epsilon\int_a^b\frac{dt}{\sqrt{F(t)}}-
     \frac{2\sqrt D}{120}\epsilon+O(\epsilon^{3/2}).
\end{aligned}
$$

The first error is uniform since the second factor under the root
differs from 120 by $O(\epsilon)$ and the integral of
$(t-r)^{-1/2}$ stays bounded. Finally

$$
 \int_a^6\frac{dt}{\sqrt{F(t)}}
   =\frac{\sqrt{288}}{60}+
      \frac{\sqrt{864}-\sqrt{288}}{120}
   =\frac{\sqrt2+\sqrt6}{10},
 \qquad
 \frac{2a}{120\sqrt D}-\frac{2\sqrt D}{120}=\frac{\sqrt6}{600}.
$$

For each fixed small $\epsilon$ the probability converges to this
region's normalized area. Indeed $25-\epsilon$ has zero mass by
absolute continuity there, and the exact hits at 25 converge to the
mass of the atom by [the exact equality argument](ratio25.md#3-the-probability-of-exact-equality).
Equivalently, subtract the exact hits and the $O(1)$ upper exceptions
from the count with $R>25-\epsilon$. This proves Theorem 1.

## 2. A separation for every common plane

Take $p\ge4096$. By the [short-span dichotomy](../spectrum/correction.md#1-two-ways-to-agree),
one case is a common plane with determinant $24p$, minimum greater
than 144, primitive norm polynomial and unit-value residue 23 modulo
24. In the preceding integral basis set

$$
 T=|\langle U,V\rangle|=12b,\qquad d=H[V],\qquad
 S d=24(p+6b^2),\qquad 24b\le S.
$$

Both $S,T$ are divisible by 12 since $U$ generates the kernel modulo
12. Primitivity then makes $d$ prime to 6, so $d\equiv23\pmod{24}$
and $d\ge167$. Suppose $R<25$. From $t=T/d>6/5$ we have
$j=10b-d\ge1$, in particular $b\ge17$. Using $W=S/d$ gives

$$
 p(25-R)\ \ge\ \frac{144pj}{S}
       =6jd\,\frac{p}{p+6b^2}.
$$

Suppose the left side were at most 714. Then $R>24$.
The smaller delay is $S/24$ by [the two-coset identity](ratio25.md#1-two-cosets-in-one-plane).
The larger one exceeds $S$ and is at most $(25p+726)/23$ by the
[directional bound](../directional.tex). Hence

$$
 j\le\frac{714S}{144p}<6 .
$$

The centering condition gives $p\ge b(4b-j)$ and therefore
$p(25-R)\ge6j(4b-j)$. For $2\le j\le5$ this is at least
$6\cdot2(4\cdot17-2)=792$. For $j=1$ we have $10b\equiv0\bmod24$,
so $12\mid b$. Values $b\ge36$ are excluded by the same estimate.
At $b=24$, $d=239$ gives

$$
 p(25-R)\ge\frac{6\cdot239\cdot4096}{4096+6\cdot24^2}>714 .
$$

This proves the strict separation $p(25-R)>714$ for common planes.

## 3. The single-axis possibilities

Keep $p\ge4096$. We give the details for passing from the existing
upper bound to a sharp bound for a **strict** miss. Ratios at most
24 already give strict inequality in Theorem 2. Use the reduced blocks,
projection layers and labels in [the positive gap lemma](ratio-auxiliary.md).
That lemma uses the finite exclusion of extra types in
[the single-axis classification](../spectrum/correction.md#3-counting-the-single-axis-classes).
Write $d$ for the common minimum in this section.

* The gap-zero cases have ratios $25,49,121/25$ by
  [the gap-zero computation](ratio-exception.md#3-gap-zero-and-the-exceptional-pair).
* For positive gap put $\delta=24a-d$ with $a$ the smaller first
  coefficient. If $d<23\delta$ then $\delta\ge a+1$ and $a\le7$,
  so $d/\delta\le20$. The ratio is bounded by
  $20(25+726/p)/23<24$.
* In the remaining eight rows the bounds for $d=115,116$ are
  $58/\delta$ with $\delta=5,4$. Two copies of the same block in
  the other rows have ratio below 24. Indeed two $A$ blocks at
  $d<143$ or two $B$ blocks at 143 give ratio below 9, all $A$
  blocks at 143 are isometric, and for two $B$ blocks at $d<143$
  the smaller delay is at least $25p/d$.

This leaves different blocks at $d=24a-1$ for $1\le a\le6$.
Let $t$ be the centered absolute label of the first excess from
block $A$, as in [the label comparison](ratio-auxiliary.md#2-multiplication-by-five-for-the-remaining-rows).
Thus $1\le t<d/2$. Put $L=\min_{j\in\mathbb Z}|5t-dj|$. The two
delays in increasing order are exactly

$$
 D_A=\frac{p+6t^2}{d},\qquad D_B=\frac{25p+6L^2}{d}.
$$

Here is why the centered label $L$ gives the first reverse excess.
At every norm below $p$ the layer and absolute label are forced,
even across blocks. On a coordinate direction all lifts are primitive.
All higher layers cost more than a centered lift since $d^2<16p$.

* At $d=23,47,71,95$, block $A$ has no projection of value $a+1$,
  and block $B$ has at that layer only the second coordinate up to
  sign. Its label is $\pm5t\bmod d$.
* At $d=119$, block $B$ gives both pairs of square roots at layer
  6. They are $\pm5t$ and $\pm12t$ modulo 119, since $t$ is a unit
  and $12^2\equiv5^2\bmod119$. Block $A$ represents the entire
  $\pm12t$ class there and misses the entire $\pm5t$ class.
* At $d=143$, the second coordinate of $B$ at layer 6 is fully
  matched. Block $A$ has the other class at 6 with centered label
  $t$ and misses layer 7 entirely. Only the first coordinate of
  $B$ up to sign contributes at 7, with label $\pm5t\bmod143$.

The assertions about the coordinate directions follow also by
checking $F(i,j)=bi^2-wij+aj^2$ in the table of blocks, with
$d i^2\le4aF$ and $d j^2\le4bF$. In all cases $D_B>D_A$ because
$d^2<16p$.

If $R<25$ then $5t>d/2$, so $t\ge t_0=\lfloor d/10\rfloor+1$.
Since $L\le|5t-d|$,

$$
 (p+864)(25-R)
 =\frac{6(25t^2-L^2)(p+864)}{p+6t^2}
 \ge\frac{6d(10t-d)(p+864)}{p+6t^2}.
$$

To show the last expression is at least 714, clear its denominator.
The difference from the corresponding test at $t_0$ is

$$
 6(t-t_0)\bigl(10d(p+864)-714(t+t_0)\bigr),
$$

strictly positive for $t>t_0$ since $t+t_0\le d$. The six tests at
$t_0$ are explicit.

| $d$ | $t_0$ | $6d(10t_0-d)$ | $6t_0^2$ |
|---:|---:|---:|---:|
| 23 | 3 | 966 | 54 |
| 47 | 5 | 846 | 150 |
| 71 | 8 | 3834 | 384 |
| 95 | 10 | 2850 | 600 |
| 119 | 12 | 714 | 864 |
| 143 | 15 | 6006 | 1350 |

Only $d=119,t=12,L=59$ gives equality. There $t^2\equiv-20p\bmod119$
requires $p\equiv88\bmod119$.

## 4. Existence, uniqueness and the finite range

Conversely take $p\ge4096$ in this progression. Use the two blocks
$(5,6,1)$ and $(6,6,5)$ with $(v,u)=(12,0)$ in both.
In the [even matrix parametrization](../spectrum/proof.md#1-fixed-axes-and-the-residue-test)
we have $F(v,u)=864\equiv-p\bmod119$ and the last diagonal entry is
$2(p+864)/119$. The leading principal minors are $2a,119,2p$.
All off-axis norms are greater than $p/6$ since $4a/119>1/6$, and
$119<p/6$. The covectors are $(-144,12)$ and $(-144,60)$.
Section 3 gives the distinct first leads

$$
 h_A=(20p+144)/119,\qquad h_B=(24p+3481)/119 .
$$

They prove non-isometry as well as equality in Theorem 2. Block $A$
is unique for this $t$, since $\lambda_1\equiv-12\lambda_2\bmod119$.
For $B$ the two label pairs are interchanged by the symmetry swapping
the two coordinates. In fact $\lambda_1\equiv(-5/12)\lambda_2$
modulo 119 and $(-5/12)^2\equiv1$ there. Thus, up to this swap and
overall sign, the label covector is unique. An integral shear in the
last coordinate absorbs changes by multiples of 119.

For $p<4096$ use the [complete type certificate](../../recognition/independent-audit/enumeration.md)
and the signed primitive supports in [the finite ratio check](check_ratio_small.py).
The [edge check](check_edge25.py) compares the two sides over the
integers for all 4,751 pairs strictly below 25 out of 5,544 retained
pairs. There are no violations. The entire equality list is as follows,
with type indices starting at 1.

| $p$ | Types | First leads in the same order |
|---:|:---|:---|
| 683 | 32, 34 | 116, 167 |
| 1873 | 46, 47 | 316, 407 |
| 2111 | 77, 78 | 356, 455 |
| 3301 | 52, 53 | 556, 695 |
| 3539 | 70, 71 | 596, 743 |

These are exactly the primes below 4096 congruent to 88 modulo 119.
At 683 the short prefix is empty. The argument for a common axis
was used only above the finite range.

This proves the sharp inequality and equality statement. By Dirichlet's
theorem there are infinitely many equality primes since $(88,119)=1$.
Theorem 1 ensures $R^-(p)$ exists for all sufficiently large primes.
Multiplying the bound for $25-R^-(p)$ by $p$ and taking the equality
subsequence proves the asserted lower limit.

The [cell-clipping check](check_marked_cdf.py) also compares the exact
integral of Section 1, evaluated by elementary antiderivatives, with
an independent calculation on the ordinary modular region. The
28 widths $1/n$ for $8\le n\le35$ include the upper endpoint. Seven
more widths from $10^{-2}$ to $10^{-14}$ test the expansion. These
floating-point checks are separate from the integer certificate.

## 5. Scope and related results

The proof of Theorem 1 uses the qualitative marked-plane limit and
a geometric computation after taking that limit. It gives no uniform
error for $\epsilon$ depending on $p$. Theorem 2 uses the classification
and a finite certificate, with no quantitative equidistribution input.
For comparison, [Young, Theorem 2.1](https://arxiv.org/pdf/1405.5457#page=4)
treats smooth compactly supported tests on the full modular surface for
odd fundamental discriminants. [Humphries and Radziwiłł, Theorem 1.12](https://arxiv.org/pdf/1910.01360#page=6)
studies small annuli about varying centers for squarefree fundamental
discriminants. Here the common-plane packet has discriminant $-96p$
and a cyclic marking modulo 12. Every sharp equality pair except at
683 lies in the separate single-axis population.
