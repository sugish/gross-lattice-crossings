# Sparse relations between the two dual half norms

This is an absolute bound for a subfamily of the signed correlation
[(8) in the denominator reduction](diagonal-v20.md#6-what-remains).
It works on the **entire** triangular support. It includes proper
denominators, noncoprime pairs of denominators and nonsquarefree minors.
The restriction is instead on the two integer norms in the Poisson
expansion. No hypothesis on character sums is needed.

## 1. Statement

Use the primitive blocks $C=\left(\begin{smallmatrix}a&u\\u&b\end{smallmatrix}\right)$
of the fixed box, $a,b$ even, $u$ odd, $D=ab-u^2$,
$h\asymp R^{-\beta}$, $H=Rh$, $U=R\sqrt h$, $T=H^2U$, $N=R U^2$,
and $V=h^{-1/2}$. Thus $a,b=R+O(H)$ and $|u|\ll U$.
A dual vector $w=(x,y)$ carries the integer half norm
$$
 m_C(w)=Q_C(w)/2=(b/2)x^2-uxy+(a/2)y^2.
$$
Let $\mathcal R\subseteq\mathbb Z_{\ge0}^2$ have at most $K\ge1$
entries in each row **and** each column. This is one relation for the
whole box. It may depend on $R$. It is imposed on the original integer
norms, before any reduction or inversion modulo a divisor.

**Proposition.** For $1/2<\beta<4/5$, expand the high-frequency terms
at the primitive blocks and then at the dual vectors. Keep pairs with
$(m_C(w),m_{C'}(w'))\in\mathcal R$, and even take absolute values
term by term. Their total contribution, divided by $(Th)^2$, is
$$
 \lesssim K\left(H^{-1}+R^{-2+5\beta/2}+R^{-4+5\beta}\right).
 \tag{N1}
$$
Here $\lesssim$ allows a loss $O_\epsilon(R^\epsilon)$ for every
$\epsilon>0$. The $H^{-1}$ term can be omitted when both norms are
positive. In particular, equality of the moving norms saves a power.
The same holds for $|m-m'|\le R^\eta$ with
$0\le\eta<\min(1-\beta,2-5\beta/2)$, using $K\le 2R^\eta+1$.
This does not remove arbitrary unequal norms.

## 2. A global count of equal norms

For a small $\nu>0$, put $V_1=V R^\nu$ and let $N_m$ count all
$(C,w)$ with $\|w\|_\infty\le V_1$ and $m_C(w)=m$. The number of
blocks is $O(T)$, hence $N_0\ll T$ and $\sum_m N_m\ll TV_1^2$.
We claim
$$
 \sum_{m>0} N_m^2 \lesssim R^{6\nu} T V^2 (H^2+V).
 \tag{N2}
$$

For axis vectors $xy=0$, $m>0$ forces one nonzero coordinate. Its
square divides $m$, leaving a divisor number of choices and fixing
one diagonal. The other diagonal and $u$ give $O(HU)$ choices per
square. There are $O(TV_1)$ axis occurrences over all $m$. Their
sum of squared counts is $\lesssim T V_1 H U$, enough since $U/V=H$.

For $xy\ne0$ write $(x,y)=l(X,Y)$ with $l>0$, $(X,Y)=1$.
Since $l^2\mid m$ there are $\lesssim1$ choices for $l$.
Take $|X|\asymp P$, $|Y|\asymp Q_0$, $1\le P\le Q_0\ll V_1$,
exchanging the coordinates and diagonals if necessary. From
$$
 m/l^2=(b/2)X^2-uXY+(a/2)Y^2
$$
the integer $X^2+Y^2$ lies within
$O(h Q_0^2+\sqrt h P Q_0)$ of $2m/(R l^2)$. Thus there are
$\lesssim R^{2\nu}(1+P Q_0/V)$ choices of $(X,Y)$, using the
sum-of-two-squares bound $r_2(n)\le 4\tau(n)$ for $n>0$.
For a fixed primitive pair, reducing the equation modulo $|X|$ and
$|Y|$ fixes $a/2$ modulo $|X|$ and $b/2$ modulo $|Y|$. Then $u$
is determined. The number of occurrences at that $m,l$ and those
dyadic sizes is at most
$$
 \lesssim R^{2\nu}(1+P Q_0/V)(1+H/P)(1+H/Q_0)
 \ll R^{4\nu}(H^2+V)
$$
up to subpowers. Indeed the product with $P Q_0/V$ expands to
$(P Q_0+H(P+Q_0)+H^2)/V$. Sum over the dyadic sizes and $l$, and
multiply the maximum count by $O(TV_1^2)$ to bound its square sum.
Combining the axis and off-axis counts by $(x+y)^2\le2x^2+2y^2$
proves (N2).

## 3. Full frequency range and common factors

For $d\mid D$ and a unit numerator modulo $d$, the
[parity Poisson formula](return-haar-v19.md#3-the-high-frequencies-including-nonsquarefree-minors)
bounds the absolute coefficient of a single dual vector by
$$
 \ll_s h\,d^{-1/2}(1+|w|/V)^{-s}.
$$
Indeed the primitive block admits a unit value of $Q_C$ modulo $D$.
The reduced Gauss factor has size $d^{-1/2}$. The restriction on
the Poisson vector at $D/d$ may be discarded in this upper bound.
Truncating at $V_1$ costs an arbitrarily small inverse power even in
the absolute sum, by taking $s$ large for fixed $\nu$.

For fixed $d\mid D$ and $d'\mid D'$, let $c=(d,d')$. The map
$(j,j')\mapsto jd'-j'd\bmod dd'$ on the full grids has image the
multiples of $c$ and every fibre has size $c$. Hence the number of
pairs with $0<\|j/d-j'/d'\|\le1/(8N)$ is at most
$2c\lfloor dd'/(8Nc)\rfloor\le dd'/(4N)$, also after restriction
to units. The zero difference must be omitted. Multiplication by
$(dd')^{-1/2}$ costs at most $O(R^2/N)=O(1/H)$. The two divisor
sums cost only subpowers. This applies to every pair of blocks and
vectors. The absolute triangular weight is at most one.

Consequently the normalized cost is at most
$$
 \lesssim \frac{1}{H T^2}\sum_{(m,m')\in\mathcal R} N_mN_{m'}
 \le \frac{K}{H T^2}\sum_m N_m^2
 \lesssim K R^{6\nu}
     \left(\frac1H+\frac{H^2+V}{R T h^2}\right).
$$
The middle inequality uses the two degree bounds. The first term
arises solely from allowing the zero norm in this square sum.
Since $T\asymp R^{3-5\beta/2}$, the last expression gives (N1) by
taking $\nu$ arbitrarily small. In particular this argument can
be used before any attempt at [cancellation in a fixed-norm
kernel](literature-v21.md#1-a-direct-application-at-fixed-norms).
