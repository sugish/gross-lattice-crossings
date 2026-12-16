# No collision at the cubic scale

Keep the [fourth-term parameters](unequal-fourth.md#1-constructing-the-maximizing-pair).
Let $r\ge24$ be prime, choose $t\in\{1,-1\}$
by $r\equiv-t\bmod4$, and put

$$
 \begin{aligned}
 k&=r^2,\qquad W=k-1,\qquad b_0=(4k-1)/3,\\
 d&=4kb_0-W^2=(13k^2+2k-3)/3,\qquad m=r+t,\\
 D&=4j,\qquad e=d-D,\qquad u=d/2-m,\qquad
 N=(de-u^2)/4 .
 \end{aligned}
$$

Thus $N=X_r-dj$ in the [progression notation](unequal-prime-routes.md#1-one-progression-for-the-third-coefficient).
Define $L$ by

$$
 12L=12kd-10r^3+(22t-16D+13)k-(2+6t)r+4D-10t-7. \tag{1}
$$

**Proposition.** For every positive integer $j$ with $4j\le k$, the
construction below gives two
nonconjugate orders of reduced discriminant $N$ in one definite
rational quaternion algebra. Their Gross lattices $X,Y$ have minima
$d,e$, respectively, and the first strict excess of $X$ in signed
primitive counts occurs at $h_X=L$, with counts $(2,0)$.
No primality or squarefreeness of $N$ is required. In particular
there are **no collision exceptions** to discard from a sieve over
$1\le j\le r^{0.99}$.

For composite $N$ we make no claim of maximality. At a prime $N$
the orders are maximal by the
[prime discriminant criterion](../limits/README.md#1-matrices-short-norms-and-a-common-plane).
The proposition concerns this pair, with no assertion about a
maximum over other pairs.

For the [two applications to almost primes](delay-cubic-attainment.md)
we retain the primality of the index $r$.

## 1. The first exterior norm

Use the [explicit construction of orders](unequal-secondary-sieve.md#2-actual-orders).
The plane Gram matrices and completion data are

| Lattice | Entries $(11,12,22)$ | Parameter | Label |
|---|---|---:|---|
| $Y$ | $(d,u,e)$ | $1$ | $(0,0)$ |
| $X$ | $(d,ru,ke)$ | $k$ | $(rA,W)$ |

Here $A=3(r+1)/2$ for $t=1$ and $A=(r-1)/2$ for $t=-1$.
Indeed $k\equiv1\bmod24$ gives $d\equiv4\bmod8$, and both $m$
and $D$ are multiples of four, so $N$ is integral and
$N\equiv3\bmod4$. The even $A$ satisfies $AW\equiv u\bmod2r$
by parity and reduction modulo $r$. Together with $W^2+d=4kb_0$
and $4\mid e$ this gives the integral completions. The map
$\operatorname{diag}(1,r,1/r)$ in the shifted coordinates identifies
the rational algebras as in the cited construction.

We have $d\ge4k^2$, $0<u<d/2$ and
$4N=de-u^2\ge(3/4-1/(4k))d^2>2d^2/3$. Thus $N>kd$.
The lattice $Y$ has minimum $e$
even if $2u>e$. In the latter case use the reduced plane basis
$w,v-w$ instead of $w,v$, where $v,w$ is the displayed basis.
Indeed $\|v-w\|^2=e+2m$ and $|u-e|<e/2$ in this case.
The height cost outside the plane is at least $N$.

At height one and second coordinate zero in $X$, put
$\delta=(d-tmW)/(2rd)$. The axial shift is

$$
 \frac{Ad+uW}{2rd}=
 \begin{cases}
 (r+3)/4+\delta & (t=1),\\
 (r+1)/4-\delta & (t=-1).
 \end{cases}
$$

The displayed fractions with denominator four are half integers
and $0<\delta<1/r$ since $0<mW<d$.
The [rounding calculation](unequal-fourth.md#1-constructing-the-maximizing-pair)
depends only on $r,t,d,m,W$ and gives

$$
 kd+(m-D)b_0-b_0m^2/d-d\delta(1-\delta)=L.
$$

The rounding is unique since $0<\delta<1/2$. Changing the second
coordinate raises the transverse cost by at least $4N/d>d/4$.
Heights of absolute value at least two cost at least $4N/k>ke$,
and negation accounts for height minus one. From (1),

$$
 \begin{aligned}
 12(ke-L)&\ge 10r^3-35k-4r-17>0,\\
 12\big(L-(d+2m)(k-1)\big)&\ge
 32k^2-34r^3-33k-8r-17>0 .
 \end{aligned}
$$

Thus $L$ is the first exterior norm, with a single primitive sign
pair there, and $X$ has minimum $d$ since its plane transverse cost
$4kN/d$ exceeds $d$. The different minima exclude conjugacy.

## 2. Excluding the entire shell in the other lattice

Every representation of $L$ in $Y$ would lie in the plane. Write

$$
 Q_Y(a,b)=d(a^2+ab+b^2)-2mab-Db^2.
$$

Put $s=a^2+ab+b^2$. If $s<k$ then $s+ab=(a+b)^2$
gives $Q_Y(a,b)\le(d+2m)(k-1)<L$. If $s\ge k$, use
$s-3ab=(a-b)^2$ and $4s-3b^2=(2a+b)^2$ to get

$$
 \begin{aligned}
 12(Q_Y(a,b)-L)
 &=2r^3-(30t+13)k+(2+6t)r-4D+10t+7\\
 &\quad+8m(a-b)^2+4D(2a+b)^2\\
 &\quad+(12d-8m-16D)(s-k).
 \end{aligned} \tag{2}
$$

The first line is at least $2r^3-47k-4r-3>0$, and the other
terms are nonnegative. This rules out even an imprimitive
representation.

The Lean theorems
[`all_shells` and `no_collision`](../../../lean/GrossCrossings/Directional/DelayCubicCollision.lean)
verify these inequalities and the exclusion for all integer $a,b$
under the numerical hypotheses. The order construction, the exterior
minimum and the asymptotic expansion are paper arguments.

The plane map $(a,b)\mapsto(a,rb)$ from $X$ to $Y$ preserves
primitivity below $ke$. A failure would force $r\mid a$, since $r$
is prime, giving a nonzero vector in $rY$ of norm at least $ke$.
Thus no positive excess occurs below $L$. At $L$ neither plane
contributes and the exterior pair in $X$ proves the proposition.

## 3. Uniform expansion

Put $x_N=(48N/169)^{1/8}$, $C=\sqrt{64/(13\sqrt3)}$ and
$D_0=4/(13\sqrt3)$. For $D=O(r)$ we have

$$
 \begin{aligned}
 x_N^8&=k^4+\frac4{13}k^3+
   \left(\frac{4(m-D)}{13}-\frac{74}{169}\right)k^2+O(r^3),\\
 x_N^2&=k+\frac1{13}+\frac{m-D}{13k}-\frac{20}{169k}+O(r^{-3}).
 \end{aligned}
$$

The first equality follows from $16N=3d^2+4(m-D)d-4m^2$.
Raising the second right side to the fourth power verifies the
expansion since $x_N^2\sim k$. Thus

$$
 CN^{3/4}-D_0\sqrt N
 =\frac{13x_N^6-x_N^4}{3}
 =kd+k(m-D)-\frac{20}{39}k+O(r).
$$

Subtracting (1) yields, with the implied constant depending only
on the bound for $D/r$,

$$
 CN^{3/4}-D_0\sqrt N-h_X
 =\frac{11}{6}x_N^3+
 \left(\frac D3-\frac{5t}6-\frac{13}{12}-\frac{20}{39}\right)x_N^2
 +O(r). \tag{3}
$$

In particular for $1\le j\le r^{0.99}$ the left side divided by
$x_N^3$ is $11/6+O(r^{-0.01})$, uniformly in $j$.

## 4. Two consecutive inputs below the sufficient index bound

The formulas also work in these two finite examples at $r=17$,
$t=-1$, $d=362116$. Here $N=24587947923-362116j$.

| $j$ | Reduced discriminant $N$ | $L$ | $ke$ |
|---:|---:|---:|---:|
| 4 | $24586499459$ (prime) | 104641059 | 104646900 |
| 5 | $24586137343=90533\cdot271571$ | 104639519 | 104645744 |

From this directory run [the checker](check_cubic_order.py) with
Python 3.9 or later.

~~~sh
python -B -O check_cubic_order.py
~~~

It verifies the prime factors by trial division and compares the
complete signed primitive tables through $ke$ from
[inverse Gram coordinate bounds](check_sieve_shells.py) and
[completion of squares](check_unequal_third.py). For each input
the totals through $L$ are $(36,648)$, the counts at $L$ are
$(2,0)$, and the only positive differences through $ke$ occur
at $L$ and $ke$, both equal to two.
