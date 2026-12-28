# High frequencies with restricted diagonal pairs

This estimate is unconditional. It applies to the entire primitive
box of [the denominator reduction](diagonal-v20.md), with no exclusion
for repeated minors, repeated diagonal entries or large square factors.
It uses a fourth moment of the quadratic sum in the off-diagonal entry.
The resulting upper bound saves a power for some collections of pairs
beyond the range in which the full Haar asymptotic has been proved here.

## Statement

Let $0<\beta<6/7$, $h\asymp R^{-\beta}$, $H=Rh$, $U=R\sqrt h$,
$T=H^2U$, $N=RU^2$, $\Delta=1/(8N)$ and $Q=U^2H^\tau$ with
$\tau>0$. Use the primitive blocks
$C=\left(\begin{smallmatrix}a&u\\ u&b\end{smallmatrix}\right)$
with $a,b$ even, $u$ odd, $a,b=R+O(H)$, $u=O(U)$, and
$D=\det C\asymp R^2$. For a fixed parity and smooth compactly
supported $\phi$, set
$$
 A_C(j/d)=\frac1D\sum_{v\ {\rm of\ the\ fixed\ parity}}
 \phi(v/U)e_d(j\overline2\, v^t(\operatorname{adj}C)v).
$$
Here $e_d(x)=\exp(2\pi i x/d)$ and $d\mid D$.
Write $\theta\in\mathcal L_C$ for the labels $j/d$ in $[0,1)$
with $(j,d)=1$, $d\mid D$ and $d>Q$.
The notation $\lesssim$ allows $R^{o(1)}$.

Let $\mathcal P$ be any symmetric relation on the blocks such that,
for each $C$, at most $K$ **ordered diagonal pairs** $(a',b')$
occur among its partners $C'$. There is no further restriction on $u'$.
With $\|\cdot\|$ denoting circular distance to zero,
$$
 \sum_{(C,C')\in\mathcal P}
 \ \sum_{\substack{\theta\in\mathcal L_C,\ \theta'\in\mathcal L_{C'}\\
                   \|\theta-\theta'\|\le\Delta}}
       |A_C(\theta) A_{C'}(\theta')|
 \ \lesssim\ Th\,K\,\frac{U}{\sqrt H}.
 \tag{S1}
$$
Thus the corresponding part of the triangular sum (8) in the
denominator reduction, even after taking absolute values before
summing over blocks, costs at most
$$
 \lesssim K R^{-5/2+7\beta/2}
 \tag{S2}
$$
after division by $(Th)^2$. In particular

* Matching both diagonal entries up to order gives $K\le2$, including
  the case $a=b$. This saves a power for $\beta<5/7$.
* Sharing at least one diagonal value gives $K\ll H$. This saves a
  power for $\beta<3/5$, with exponent $-3/2+5\beta/2$.

The same two bounds apply to the smaller relations obtained by
requiring $D\ne D'$. In terms of $\alpha=\beta/3$ the thresholds
are $5/21$ and $1/5$. The latter leaves all pairs with disjoint
diagonal sets uncontrolled. Neither bound establishes a new range
for the full Haar law.

## Proof

We use two uniform one-block bounds, valid at every divisor,
$$
 \sum_{j\bmod d}^{*}|A_C(j/d)|^2\lesssim h,\qquad
 |A_C(j/d)|^2\ll 1/d\quad ((j,d)=1).
 \tag{S3}
$$
The first follows by extending to the full $D$ grid and counting
collisions, as in [(2)–(4) of the denominator reduction](diagonal-v20.md#2-square-collisions-without-a-squarefree-restriction).
For the second, the [parity Poisson expansion](return-haar-v19.md#3-the-high-frequencies-including-nonsquarefree-minors)
has a normalized Gauss factor of magnitude $d^{-1/2}$ or zero,
and total absolute dual weight
$\ll\sum_{w\in\mathbb Z^2} h(1+\sqrt h\,|w|)^{-4}\ll1$.
The expansion uses a unit value of the adjugate form, supplied by
primitivity and CRT. Neither the size of the square part of $D$ nor
invertibility of a particular diagonal is needed for these two bounds.

For a fixed label $\theta$ and a fixed partner diagonal $(a',b')$,
each $u'$ supplies at most one neighbor since $2D'\Delta=o(1)$.
Its existence implies $\|(a'b'-u'^2)\theta\|\ll1/H$. Take
$Y=\lfloor c_0H\rfloor$ with $c_0>0$ sufficiently small. On this
set the phases $e(l(a'b'-u'^2)\theta)$, $1\le l\le Y$, lie in a
fixed small arc about one, where $e(t)=\exp(2\pi i t)$.
Majorize the indicator by a constant times the squared magnitude
of their average. Expanding and summing over the full interval
$|u'|\le c_1 U$ containing all candidates gives the neighbor bound
$$
 \ll U/H+\frac1Y\sum_{1\le m<Y}|Z_m(\theta)|,\qquad
 Z_m(\theta)=\sum_{|z|\le c_1 U}e(m z^2\theta).
 \tag{S4}
$$
The right side is independent of $(a',b')$.

For $g=(m,d)$ orthogonality gives
$$
 \sum_{j\bmod d}|Z_m(j/d)|^4\lesssim d U^2 g .
$$
Indeed, after division by $d$ the count is of
$x^2+y^2-z^2-w^2=l d/g$ with all variables $O(U)$.
Since $d>U^2$ there are $O(g)$ choices of $l$. Fix $l,x,z$ and
factor $(y-w)(y+w)=l d/g-x^2+z^2$. Each nonzero right side costs
a divisor bound. For a zero right side there are only $O(U)$ pairs
$x,z$ and then $O(U)$ pairs $y,w$.

Apply the [weighted fourth-moment inequality](../../lean/GrossCrossings/Directional/FourthWeight.lean)
to $w_j=|A_C(j/d)|^2$ and $z_j=|Z_m(j/d)|$ on the reduced grid.
By (S3) and the last display,
$$
 \sum_j^* w_j z_j
 \le \left((\sum_j^* w_j)^3\max_j^* w_j \sum_j^*z_j^4\right)^{1/4}
 \lesssim h^{3/4}U^{1/2}g^{1/4}.
$$
As $Y^{-1}\sum_{1\le m<Y}(m,d)^{1/4}\le\sum_{r\mid d}r^{-3/4} \lesssim1$, the sum of squared coefficients against (S4) is
$\lesssim h U/H+h^{3/4}U^{1/2}\ll h U/\sqrt H$, using $U^2 h=H^2$.
This is the cost per block, divisor and partner diagonal.

By symmetry, bounding each product by half the sum of the two squares
charges each square to its own neighbor count. There are $O(T)$ blocks,
$\lesssim 1$ divisors per block and at most $K$ choices of the partner
diagonal per row. This proves (S1). For a directed relation with row
and column bounds $K_1,K_2$, Cauchy over the interacting labels gives
the same estimate with $K=\sqrt{K_1K_2}$.

[FourthOrthogonality](../../lean/GrossCrossings/Directional/FourthOrthogonality.lean)
proves the exact fourth-moment identity on a finite cyclic group and
[FourthDifference](../../lean/GrossCrossings/Directional/FourthDifference.lean)
proves the divisor bound for a fixed integer right hand side on the
positive box. The extension to signed coordinates, the analytic
estimates and the asymptotic result are paper arguments. See also the
[independent finite check](check_fourth_v20.py).
