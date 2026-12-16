# An exact upper curve for unequal minima

Use [the upper endpoint notation](unequal-sharp.md). In particular
$U(p)$ is the largest first excess over ordered pairs with unequal
minima. Put

$$
 M=4/\sqrt3,\qquad C=\sqrt{16M/13},\qquad
 D_0=M/13,\qquad \lambda=\sqrt{C/M},\qquad x=\lambda p^{1/8}.
$$

Define the polynomials

$$
 \begin{aligned}
 d(R)&=(13R^4+2R^2-3)/3,\\
 P(R)&=\big(3d(R)^2/4+(R-7)d(R)-(R+1)^2\big)/4,\\
 L(R)&=R^2 d(R)-(10R^3+93R^2+8R-15)/12.
 \end{aligned}
$$

For sufficiently large $p$ let $R(p)$ be the large positive real
solution to $P(R)=p$. It exists and is unique there since $P$ has
positive leading coefficient.

**Theorem.** For every sufficiently large prime $p$,

$$
 U(p)\le L(R(p)).
 \tag{1}
$$

Equality holds precisely when $R(p)$ is a prime congruent to three
modulo four. In this case exactly one ordered pair attains $U(p)$.
Along primes outside this family,

$$
 L(R(p))-U(p)\ \ge\ (1/3-o(1))x^2 .
 \tag{2}
$$

The expansion of the upper curve is

$$
 Cp^{3/4}-L(R(p))
 =D_0\sqrt p+\frac{11}{6}x^3+\frac{37}{156}x^2+O(x).
 \tag{3}
$$

All three conclusions are unconditional. Equality infinitely often
is equivalent to a simultaneous prime-values problem for polynomials
of degrees one and eight. Section 4 checks the hypotheses of
[Schinzel and Sierpiński's Hypothesis H](https://doi.org/10.4064/aa-4-3-185-208)
for one progression, giving a conditional positive answer.
The [fourth-term classification](unequal-fourth.md) examines the
next family and the constant $1/3$ in (2).

## 1. The cost of the final rounding

For a pair with first excess $h=h_X$ write
$E=Cp^{3/4}-D_0\sqrt p-h$. Consider any sequence of primes tending
to infinity with unequal-minimum pairs satisfying

$$
 E\le (11/6)x^3+O(x^2).
 \tag{4}
$$

By [the square-root bound](unequal-sharp.md) and (4) we have
$E=o(\sqrt p)$. Apply [the isolation argument](unequal-isolation.md).
With $r$ prime and $k=r^2$, put $W=k-1$, $b=(4k-1)/3$. Then

$$
 k=x^2-1/13+o(1),\qquad d=d_X=d(r)=4kb-W^2,\qquad
 e=d_Y=d-D,\qquad 0<D=o(k).
$$

In the notation of that argument the plane bases in $X,Y$ are
respectively $v,rw$ and $v,w$. Choose the sign of $w$ so
$u=\langle v,w\rangle\ge0$. Put $m=d/2-u$. We have $0\le m=o(k)$ and

$$
 4p=de-u^2=3d^2/4+(m-D)d-m^2.
 \tag{5}
$$

Since $k\equiv1\bmod24$ we have $d\equiv4\bmod8$. Thus $u$ and $m$
are even, and $m=0$ would force $d/4$ to divide the prime $p$,
impossible for large $p$ since $1<d/4<p$. Divide (5) by four and
reduce modulo two. Since $d/4$ and $p$ are odd, this gives

$$
 D\equiv m/2\pmod2.
 \tag{6}
$$

The [completion label](fixed-planes.md#1-completion-labels) in $X$
can be taken with second coordinate $W$ by changing the sign of
the completing vector if necessary. The first coordinate is $rA$
for an integer $A$ since its square is $-ke$ modulo $4k$. We have

$$
 A^2\equiv-e\equiv D\bmod4,\qquad AW\equiv u\bmod 2r.
$$

Reducing the last congruence modulo $r$, using $d\equiv-1\bmod r$,
gives $A=(r+1)/2+m+jr$ for some integer $j$.

Take a completing vector with last coordinate one and second
coordinate zero. Its shift along $v$, before rounding, is

$$
 \theta=\frac{rA+(ru/d)W}{2k}
 =\frac{r+1}4+\frac j2+\frac{m-mW/d}{2r}.
$$

Let $\delta$ be the distance from $\theta$ to $\mathbb Z+1/2$.
Equivalently choose $n\in\mathbb Z$ to minimize

$$
 \delta=\frac{|m-nr-mW/d|}{2r},
 \qquad n\equiv(r-1)/2+j\equiv D-1\pmod2 .
 \tag{7}
$$

The parity follows from even $m$ and $A\equiv D\bmod2$.
Here $0\le\delta\le1/2$. The cost along $v$ is $d(1/2-\delta)^2$.
As in [Section 1 of the upper bound](unequal-sharp.md), this vector
and the possible loss of primitivity of $rw$ give

$$
 \begin{aligned}
 h&\le ke,\\
 h&\le \frac pk+\frac{W^2p}{kd}+d(1/2-\delta)^2\\
  &=kd+b(m-D)-bm^2/d-d\delta(1-\delta).
 \end{aligned}
 \tag{8}
$$

Indeed the vector completes a basis with norms $d,ke$ below $p$,
both represented in $Y$. Its norm is also below $p$ for large
$p$ by the displayed formula, so three-norm rigidity applies.
The last equality uses $d+W^2=4kb$ and $3b+1=4k$.

## 2. Two discrete minimizations

We need the expansion

$$
 Cp^{3/4}-D_0\sqrt p
 =kd+k(m-D)-\frac{20}{39}k+o(k).
 \tag{9}
$$

To see it put $s=4(m-D-m^2/d)/(3d)$. By (5) the left side is

$$
 kd\sqrt{1+2/(13k)-3/(13k^2)}\,(1+s)^{3/4}
 -\frac d{13}(1+s)^{1/2}.
$$

The square root is $1+1/(13k)-20/(169k^2)+O(k^{-3})$.
After the displayed terms of (9) the error is
$O(1+m+D+(m+D)^2/k)=o(k)$, and it is $O(r)$ if $m,D=O(r)$.

From $h\le ke$ we get $E\ge km-20k/39+o(k)$, hence $m=O(r)$.
The second part of (8) gives

$$
 E\ge (b-k)(D-m)+bm^2/d+d\delta(1-\delta)-20k/39+o(k).
 \tag{10}
$$

Since $b-k=(k-1)/3$, (4) now forces $D=O(r)$ and
$\delta=O(1/r)$. In (7), $mW/d=O(1/r)$. Thus $m=nr+t$ with
bounded integers $n,t$, where $n\ge0$ for large $r$. Since $m$ is
positive and even, $t\equiv n\bmod2$ and $(n,t)\ne(0,0)$.

Using both bounds for $E$ and keeping the leading term of
$d\delta(1-\delta)$ yields

$$
 \frac E{r^3}\ge
 \max\left(n,\frac{13}6|t|-\frac n3\right)+O(1/r).
$$

For $n=0$ we have $|t|\ge2$, and for $n\ge2$ the first entry is
at least two. The only possibilities compatible with (4) are
$n=1$, $t=\pm1$, since then $|t|$ must be odd.
Here $x^3=r^3+O(r)$ by Section 1.

By (7), $D$ is even. The square congruence for $A$ gives $4\mid D$
and then (6) gives $4\mid m$. For $m=r+t$ with $t=\pm1$,
expanding (7) one term further gives

$$
 d\delta=\frac{13}6 r^3-\frac t2 k+O(r),\qquad
 d\delta^2=\frac{13}{12}k+O(r).
$$

Indeed $2rd\delta=d-tmW$ for large $r$. Substituting in (10)
with the improved remainder in (9) gives

$$
 E\ge\frac{11}6 x^3+
 \left(-\frac{20}{39}-\frac{13}{12}-\frac{5t}6+\frac D3\right)x^2
 +O(x).
 \tag{11}
$$

Here $k=x^2+O(1)$ and $D=O(r)$ suffice for the conversion.
The apparent best case $t=1,D=4$ is impossible for large primes.
Indeed $48p$ is then an integer polynomial in $r$ vanishing at one
by (5) and $d(1)=4$, so $r-1\mid48p$. Since $1<r<p$, this gives
$r-1\mid48$.

For $t=-1$ the coefficient in parentheses is at least $89/156$.
For $t=1$ its least remaining value is $37/156$ at $D=8$, and
every larger admissible $D$ adds at least $4/3$. Thus values strictly
below $89/156$ by a fixed margin in the normalized fourth term force

$$
 m=r+1,\qquad D=8,\qquad r\equiv3\bmod4,\qquad p=P(r).
 \tag{12}
$$

## 3. Attaining the curve

Let $r\ge7$ be a prime congruent to three modulo four and assume
$p=P(r)$ prime. Use the parameters of (12), with $k,W,b,d,e,u$
as above. Both $d,e$ are divisible by four and $u$ is even.
Complete the plane with Gram matrix
$\left(\begin{smallmatrix}d&u\\u&e\end{smallmatrix}\right)$
in $Y$ with parameter one and zero label. The matrix construction
is valid directly at one by the three congruences and determinant
$de-u^2=4p$. For $X$ use the matrix
$\left(\begin{smallmatrix}d&ru\\ru&ke\end{smallmatrix}\right)$
with parameter $k$ and label $(rA,W)$ for $A=3(r+1)/2$.
The congruences hold since $A$ is even, $W^2\equiv-d\bmod 4k$
and $AW\equiv u\bmod2r$. For the last congruence both sides are
even and equal $-3/2$ modulo $r$.

Here $d>4k^2$ and $4p>d^2/2$ by (5) and $r\ge7$. Hence $ke<p$.
The plane in $Y$ is reduced in the order $w,v$ since $2u<e<d$.
All vectors outside it cost at least $p$. In the plane of $X$ the
squared transverse length is $4kp/d>d$. For the completing vector
of (8) the shift has distance
$\delta=(d-mW)/(2rd)$ from the nearest half integer. Therefore
its norm after rounding is

$$
 \begin{aligned}
 kd+(r-7)b-bm^2/d-d\delta(1-\delta)
 &=kd+(r-6)b-\frac{d-mW}{2r}-\frac{(r+1)^2}4\\
 &=L(r)<ke.
 \end{aligned}
$$

The first equality uses $(W+m)^2=k(r+1)^2$. The final gap is
$ke-L(r)=(10r^3-3r^2+8r-15)/12>0$. The formula for $L(r)$ also
gives $L(r)>d$. No other off-plane norm is smaller. With last
coordinate one, a nonzero second coordinate increases the transverse
cost by at least $4p/d>d/4$, more than the maximum available saving
along $v$. Negation covers last coordinate minus one. Larger absolute
coordinates cost at least $4p/k>ke$ in height alone.

It follows that the minima are $d,e$. Below $L(r)$ all primitive
vectors of $X$ are in the plane and stay primitive in $Y$ since a
loss of primitivity requires a multiple of $r$ there, of norm at
least $ke$. At $L(r)$ the completing vector cannot be matched in
$Y$ since $d,ke,L(r)$ are three basis norms below $p$ and the types
are distinct. See [three-norm rigidity](../limits/README.md#1-matrices-short-norms-and-a-common-plane).
Thus the first excess is exactly $L(r)$, with counts two and zero.

The polynomial identities and Taylor expansion (9) apply to every
large real $r$, with $p=P(r)$ and $m=r+1$, $D=8$. Here
$x^2=r^2+O(1)$ directly from $P$. Subtracting $L(r)$ in (9) now gives
(3), since $-7-20/39+93/12=37/156$. For prime inputs the constructed
pair therefore satisfies the threshold of [the isolation theorem](unequal-isolation.md)
for large $r$. It is the unique maximizing pair.

Finally, if (2) were false along primes outside this family, a
subsequence would satisfy (4) with normalized fourth term at most
$37/156+1/3-\epsilon=89/156-\epsilon$ for some fixed $\epsilon>0$,
by (3). This contradicts (12). This proves (2), hence (1) and both
directions of the equality criterion.

## 4. The prime-values question and one certificate

The polynomial $F=48P$ is

$$
 F(T)=169T^8+52T^6+52T^5-438T^4+8T^3-80T^2-36T+81 .
$$

Modulo seven it has degree eight,
$T^{7^8}\equiv T\bmod F$ and $\gcd(T^{7^4}-T,F)=1$.
For the second check the ascending coefficient list of $T^{7^4}$
is $(6,3,6,3,2,0,1,4)$. As in the
[other polynomial construction](unequal-second.md), this proves
irreducibility over $\mathbb Q$. For $r=48n+7$, $P(r)$ has integral
coefficients since $48\mid F(7)$. The product $rP(r)$ takes coprime
values at $n=0,1$. Thus the two polynomials are primitive with no
fixed prime divisor of the product and have positive leading
coefficients. Hypothesis H for these two polynomials implies infinitely
many equalities in (1). Conversely the exact equivalence in (1)
concerns all primes $r\equiv3\bmod4$, without restricting to this
progression.

Run [the integer checker](check_unequal_third.py) from the repository
root, with [its arithmetic helper](check_unequal_second.py) alongside.

~~~sh
python -B -O paper/directional/pairs/check_unequal_third.py
~~~

~~~text
degree 8 irreducible modulo 7, product fixed divisor 1
r = 7, p = 20420627, minima = 10436, 10428
first X excess = 510695 (2 versus 0), plane obstruction = 510972
~~~

The finite check proves the first excess for this pair. No explicit
threshold in (1) is claimed, so we do not infer that $U(20420627)$
equals this value.

[DelayCorrection.lean](../../../lean/GrossCrossings/Directional/DelayCorrection.lean)
checks the two discrete optimizations, the exclusion of $(t,D)=(1,4)$,
the polynomial forced by the smallest coefficient and the rounded
norm identity under the displayed arithmetic constraints. The geometric
reduction, the asymptotic expansion and the construction of the actual
lattices are paper arguments.
