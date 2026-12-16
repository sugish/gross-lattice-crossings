# The cubic term at primes congruent to one modulo four

Use the notation of [the parity bound](unequal-parity.md). In particular
$U(p)$ is the largest first primitive excess for ordered pairs of unequal
minima. Write

$$
 M=4/\sqrt3,\qquad C=\sqrt{16M/13},\qquad D_0=M/13,\qquad
 x=\sqrt{C/M}\,p^{1/8},\qquad
 T(p)=\frac{Cp^{3/4}-(29/8)D_0\sqrt p-U(p)}{x^3}.
$$

**Theorem.** As $p\to\infty$ through primes congruent to one modulo four,

$$
 T(p)\ \ge\ \frac{23}{16}-O(1/x).
 \tag{1}
$$

Along any such sequence, $T(p)\to23/16$ if and only if, eventually,
there are primes $r\equiv3\bmod32$ and positive integers $D\equiv1\bmod4$
with $r\to\infty$, $D=o(r)$ and

$$
 \begin{aligned}
 k&=r^2,\qquad d=(13k^2-22k-3)/3,\qquad e=d-D,\\
 m&=(39r+11)r/8+2,\qquad u=d/2-m,\qquad p=(de-u^2)/4.
 \end{aligned}
 \tag{2}
$$

For these parameters the maximizing pair is unique. Its first excess is

$$
 U(p)=ke-\frac{48r^3+2947r^2+1566r+8699+256(k-7)(D-1)}{768}.
 \tag{3}
$$

The statements above are unconditional. Under
[Schinzel and Sierpiński's Hypothesis H](https://doi.org/10.4064/aa-4-3-185-208)
the liminf is $23/16$ in **each** class $1,5,13,17\bmod24$, even after
prescribing the signs of $\big(\frac p\ell\big)$ at any fixed finite set
of primes $\ell\ge5$. Under the same hypothesis one can also have
$B(p)/p\to1/6$ and $T(p)\to23/16$ along a single sequence, where $B(p)$
allows equal minima. We obtain these sequences using $D=1$.

## 1. The two bounds at the cubic scale

Take any sequence with $T(p)\le 2$. Write $h=U(p)$ and $E=T(p)x^3$.
Since $x^3=o(\sqrt p)$, the [parity bound, §§1–2](unequal-parity.md)
forces its equality parameters at the square-root scale. Thus $j=-2$,
$k=r^2$ for a prime $r$, $W=k-1$, $b=(4k-7)/3$ and

$$
 d=4kb-W^2,\quad e=d-D,\quad D>0,\quad u=d/2-m,\quad
 4p=3d^2/4+(m-D)d-m^2.
$$

Here $D\equiv1\bmod4$, $m/k\to39/8$, $D/k\to0$ and $x^2=k+O(1)$.
Since $d/4\equiv3\bmod4$ and $m$ is even, reducing
$p=3(d/4)^2+(m-D)d/4-(m/2)^2$ modulo two gives $m/2$ odd.
Thus $m\equiv2\bmod4$. The two bounds on $h$ are

$$
 h\le ke,\qquad
 h\le \frac{4bp}{d}+d(1/2-\delta)^2
 =kd-\tfrac32d+b(m-D)-bm^2/d-d\delta(1-\delta).
 \tag{4}
$$

The second uses $3b+1=4k-6$. To recall the rounding, the completion
label in $X$ is $(rA,W)$ with $A^2\equiv D\bmod4$ and
$AW\equiv u\bmod 2r$. Hence
$A=(r+1)/2+m+ir$ for some integer $i$. At second coordinate zero
and last coordinate one the shift along the first vector is

$$
 \theta=\frac{rA+(ru/d)W}{2k}
        =\frac{r+1}4+\frac i2+\frac{m-mW/d}{2r}.
$$

As $A$ is odd and $m$ even, $(r-1)/2+i$ is even. Thus the distance
from $\theta$ to the nearest half integer is

$$
 \delta=\min_{n\in2\mathbb Z}\frac{|m-nr-mW/d|}{2r}.
$$

This is the rounding argument of [the upper curve, §1](unequal-third.md)
with the present $b$ and $d$. The first bound in (4) uses the
loss of primitivity of the second plane vector in $Y$. The second uses a completing vector with
the two other basis norms $d,ke$ already represented in $Y$.

Put $\mu=m-39k/8$. Expanding the exact identity for $4p$ gives

$$
 Cp^{3/4}=kd-\tfrac{11}3k^2+k(m-D)+O(k),\qquad
 \tfrac{29}8D_0\sqrt p=\tfrac{29}{24}k^2+O(k).
$$

Indeed, with $d_*=13k^2/3$, the relative perturbation of $p$ from
$3d_*^2/16$ is $2(d-d_*)/d_*+4(m-D)/(3d_*)+O(k^{-2})$.
The squared perturbation therefore contributes $O(k)$ to the first
expansion. Subtracting the two bounds (4) yields

$$
 E\ge k\mu+O(k),\qquad
 E\ge \tfrac k3(D-\mu)+d\delta(1-\delta)+O(k).
 \tag{5}
$$

Since $E\le 2x^3=O(r^3)$, $D>0$ and $0\le\delta\le1/2$, these imply
$\mu=O(r)$, $D=O(r)$ and $\delta=O(1/r)$. Take a minimizing $n$,
and set

$$
 t=m-nr,\qquad w=8n-39r.
$$

We have $mW/d=9/8+O(1/r)$, so $t$ is bounded and even. Since
$\mu=wr/8+t$, $w$ is bounded and odd. Equation (5) now gives

$$
 T(p)\ge
 \max\left\{\frac w8,\ -\frac w{24}+\frac{D}{3r}
             +\frac{13}6\left|t-\frac98\right|\right\}-O(1/r).
 \tag{6}
$$

Here $x^3/r^3=1+O(1/r^2)$. For $w\ge13$ the first entry is at least
$13/8$. For $w\le9$ the second is at least $73/48$ since the closest
even integer to $9/8$ is two. If $w=11$ and $t\ne2$, the distance is
at least $9/8$, giving at least $95/48$. The remaining choice
$(w,t)=(11,2)$ gives exactly $23/16+D/(3r)$ for the maximum.
This proves (1). The [three Lean lemmas](../../../lean/GrossCrossings/Directional/DelayParityCubic.lean)
verify this discrete minimization, taking the two inequalities as inputs.

In particular, $\limsup T(p)<73/48$ forces $(w,t)=(11,2)$ eventually.
The identity $m=nr+2$ and $m\equiv2\bmod4$ give $4\mid n$, so
$39r+11=8n\equiv0\bmod32$ and $r\equiv3\bmod32$. Convergence to
$23/16$ also forces $D=o(r)$. This proves necessity in (2).

## 2. Constructing the pair

Conversely take (2), allowing $D=O(r)$, with both $r$ and $p$ prime.
Then $d/4\equiv3\bmod4$, $m\equiv2\bmod4$ and
$p=3(d/4)^2+(m-D)d/4-(m/2)^2\equiv1\bmod4$.
Take $W=k-1$, $A=(3r+5)/2$ and the following completions.

| Lattice | Plane Gram entries $(11,12,22)$ | Parameter | Label |
|---|---|---|---|
| $Y$ | $(d,u,e)$ | $1$ | $(1,0)$ |
| $X$ | $(d,ru,ke)$ | $k$ | $(rA,W)$ |

For $Y$ the top block of the polar matrix is
$(\operatorname{adj}J+\operatorname{diag}(1,0))/2$ for the displayed
plane matrix $J$. It is even integral since $e\equiv3\bmod4$,
$4\mid d$ and $u$ is even. For $X$ we have $W^2\equiv-d\bmod4k$,
$A$ odd and $AW\equiv u\bmod 2r$ since both sides are even and equal
to $-5/2$ modulo $r$. Thus [the completion formula](fixed-planes.md#1-completion-labels)
gives genuine Gross lattices of the same prime.

We have $p\sim3d^2/16$ and $0<2u<e<d$ eventually. The reduced plane
of $Y$ gives minimum $e$, with cost at least $p$ off that plane.
In the plane of $X$ the squared transverse length $4kp/d$ exceeds $d$.
The shift in $X$ at last coordinate one and second coordinate zero is

$$
 \theta=\frac{r+1}4+\frac12+\frac{2-mW/d}{2r}.
$$

As $mW/d\to9/8$ and $r\equiv3\bmod4$, the nearest integer is uniquely
$(r+5)/4$. The resulting norm $L$ equals the right side of (3), by
substituting $\delta=(2-mW/d)/(2r)$ in (4) and using $d+W^2=4kb$.
In particular $d<L<ke<p$. Changing the second coordinate increases
the transverse cost by at least $(4kp/d)(1-W/k)=4p/d>d/4$, more
than the maximum saving along the first vector. Negation handles
last coordinate minus one, and absolute last coordinate at least
two costs at least $4p/k>ke$. Thus $d$ is the minimum in $X$ and
the two signs of the rounded vector give its only shortest vectors
outside the plane.

In the plane the map $(a,c)\mapsto(a,rc)$ into $Y$ preserves norms.
A primitive vector loses primitivity only if $r\mid a$, which forces
norm at least $ke$. Hence no earlier $X$ excess is possible. The
rounded vector completes a basis with other norms $d,ke$, both
represented in $Y$. Since all three norms are below $p$ and the
minima differ, [three-norm rigidity](../limits/README.md#1-matrices-short-norms-and-a-common-plane)
excludes $L$ in $Y$. The first $X$ excess is $L$, with counts two
and zero.

The expansions in §1 and (3) give

$$
 \frac{Cp^{3/4}-(29/8)D_0\sqrt p-L}{x^3}
 =\frac{11}8+\frac1{16}+\frac D{3r}+O(1/r).
$$

Thus this pair reaches the equality regime of [the parity bound,
§2](unequal-parity.md). The uniqueness there gives $U(p)=L$, proving
(3) and sufficiency in (2).

## 3. Prime values with prescribed signs

Set $D=1$ and let $P(R)$ be the resulting polynomial for $p$ in (2).
The ascending coefficients of $F=768P$ are

~~~
-816  -1320  -4339  -4510  -4099  1144  -5096  0  2704
~~~

Modulo seven, $R^{7^8}\equiv R\bmod F$, and $R^{7^4}$ has remainder
$2R+2R^2+2R^3+5R^4+2R^5+4R^6$ whose difference from $R$ is coprime
to $F$. The degree-eight criterion gives irreducibility over
$\mathbb F_7$, hence over $\mathbb Q$. In each row below
$P(s+576N)$ has integer coefficients with every nonconstant
coefficient divisible by 24.

| $s$ | $451$ | $35$ | $163$ | $67$ |
|---|---:|---:|---:|---:|
| $P(s+576N)\bmod24$ | $1$ | $5$ | $13$ | $17$ |

Each $s$ is three modulo 32 and coprime to six. For every odd prime
$\ell\ge5$ we can find a nonzero $R$ modulo $\ell$ with either
specified Legendre sign of $P(R)$. For the 18 primes through 71 this
is a direct check. For $\ell\ge73$, $F$ cannot be a scalar times a
square. Indeed $F_7=0$ (subscripts are coefficient indices), so a
square would have $2F_8F_3-F_6F_5=0$, whereas this integer is
$-2^8\cdot3\cdot13^3\cdot11$. Apply the same quadratic character sum
bound as in [the parity bound, §4](unequal-parity.md). The absolute
sum is at most $7\sqrt\ell$. If only one nonzero sign occurred away
from zero, it would be at least $\ell-10>7\sqrt\ell$, allowing eight
roots and the contribution at zero.

Choose one row and use the Chinese remainder theorem on $N$ for the
prescribed primes, since $576$ is a unit there. The two resulting
polynomials for $r,p$ are irreducible with positive leading coefficients.
At primes dividing the new step both values are units by construction.
At other primes the argument still ranges over all residues, so some
input makes both values nonzero. Their product therefore has no fixed
prime divisor. Hypothesis H gives the asserted infinite sequences.
Finally take $s=451$ and successively prescribe positive signs at
longer initial lists of primes starting at five, choosing a larger
prime pair at each step. The [sign criterion](../spectrum/tail.md#6-which-primes-approach-the-lower-endpoint)
gives $B(p)/p\to1/6$, while the fixed choice $D=1$ gives
$T(p)\to23/16$ along the same sequence.

## 4. Exact checks

Run [the checker](check_parity_cubic.py) from this directory with
[its shared helpers](check_unequal_parity.py) present.

~~~sh
python -B -O check_parity_cubic.py
~~~

It tests the polynomial identities, irreducibility certificate,
progressions and small-prime signs. For $r=111043\equiv451\bmod576$
it certifies both primes and checks the two completions, nearest
lift and primitive plane shells by integer arithmetic.

~~~
p = 81390732764753632994224783165524437197177
minima = 658850444354316265244, 658850444354316265243
first X excess = 8123986929445808532634157569800 (2 versus 0)
plane obstruction = 8123986929445808618257787112307
~~~

This single computation certifies the first excess for this pair.
It does not use a numerical cutoff for the asymptotic uniqueness
statement.
