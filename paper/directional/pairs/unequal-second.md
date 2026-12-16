# Can the square-root correction be attained?

Let $U(p)$ be the maximum first excess over ordered pairs with unequal
minima, $C=\sqrt{64/(13\sqrt3)}$ and $\Delta(p)=Cp^{3/4}-U(p)$.
[The upper bound, (1)](unequal-sharp.md) gives the unconditional
inequality

$$
 \liminf_{p\to\infty}\frac{\Delta(p)}{\sqrt p}\ge\frac4{13\sqrt3}.
$$

We show **equality conditional on one simultaneous prime-values
conjecture**, a special case of
[Schinzel and Sierpiński's Hypothesis H](https://doi.org/10.4064/aa-4-3-185-208).
The following construction and the example at $p=28118980481843$
are unconditional. The conjecture enters only to obtain infinitely
many examples with this accuracy.

## 1. An exact family

Let $r\ge 41$ be a prime with $r\equiv1\bmod4$. Define

$$
 k=r^2,\quad W=k-1,\quad b=(4k-1)/3,\quad
 d=4kb-W^2,\quad e=d-1,\quad u=d/2-2r,\quad
 p=(de-u^2)/4 .
$$

Assume $p$ is prime. Here $k\equiv1\bmod24$, $d\equiv4\bmod8$,
$e\equiv3\bmod4$ and $u$ is even. In particular $b,d,e,u,p$ are
integers. We construct types $X,Y$ with

$$
 d_X=d,\qquad d_Y=e,\qquad h_Y=e,\qquad h_X=ke.
 \tag{1}
$$

At $ke$ the counts are two in $X$ and zero in $Y$.

Use the [completion formula (4) and congruences (5)](fixed-planes.md#1-completion-labels).
For $Y$ take the plane with basis $x,w$, Gram matrix
$J'=\left(\begin{smallmatrix}d&u\\u&e\end{smallmatrix}\right)$,
index parameter one, and label $(1,0)$. The parity conditions give
all three congruences at this parameter, so the same Schur complement
construction applies. For $X$ use the plane with basis $x,rw$, Gram
matrix $J=\left(\begin{smallmatrix}d&ru\\ru&ke\end{smallmatrix}\right)$,
index parameter $k$, and label $(rA,W)$ where $A=(r+1)/2$.
Indeed $W^2\equiv-d\bmod4k$ and $(rA)^2\equiv-ke\bmod4k$ by
oddness of $A$. Finally $AW\equiv u\bmod2r$, since both are even
and modulo $r$ they both equal $-1/2$. This gives the product
congruence. The two determinants are $4p$ and $4kp$, respectively.

We will use $d=(13k^2+2k-3)/3>4k^2$ and

$$
 4p=\frac{3d^2}{4}+(2r-1)d-4k>\frac{3d^2}{4}.
$$

The first plane is reduced in the order $w,x$ since $2u<e<d$.
All vectors of $Y$ outside that plane have norm at least $p>ke$.
In the second plane every vector independent of $x$ has norm at
least $4kp/d>d$.

The first squared norm outside the second plane is exactly

$$
 L=ke+(2r-1)b.
 \tag{2}
$$

To see this, write $z$ for the last coordinate in the completion.
First take $z=1$. Choosing zero for the second coordinate costs
$p/k+W^2p/(kd)$ before the last rounding along $x$. The shift on
that axis modulo one is

$$
 \frac{rA+(ru/d)W}{2k}
 =\frac{r+1}{4}-\frac Wd
 \equiv\frac12-\frac Wd\pmod1 .
$$

Its cost is therefore $(d-2W)^2/(4d)$. The total equals

$$
 \frac pk+\frac{W^2p}{kd}+\frac{(d-2W)^2}{4d}
 =4b\frac{p+k}{d}+\frac d4-k
 =ke+(2r-1)b .
$$

A nonzero second coordinate replaces $|W|$ by at least $k+1$,
increasing the transverse cost by at least $4p/d>d/4$.
Changing all signs handles $z=-1$. For $|z|\ge2$ the height alone
costs at least $4p/k>L$, since $L\le p/k+kp/d+d/4$,
$k^2<d/4$ and $p>3d^2/16$. This proves (2). The minima are thus
$d,e$ and the two types are distinct.

Below $ke$, a primitive plane vector $i x+jr w$ of $X$ with
$\gcd(i,j)=1$ stays primitive in $Y$ unless $r\mid i$.
In that case it is $r$ times a nonzero vector in the first plane,
of norm at least $r^2e=ke$ after multiplication. Thus the injection
of planes precludes an earlier excess. At $ke$ the second basis
vector $rw$ and its negative are primitive in $X$ and imprimitive
in $Y$. As $ke<p$, uniqueness of each sign pair including
imprimitive vectors gives exactly the claimed counts.

## 2. Secondary asymptotic and the conjectural input

Along any unbounded sequence of the prime pairs just described,

$$
 C p^{3/4}
 = kd\left(1+\frac{1}{13k}+O(k^{-3/2})\right),\qquad
 \frac{C p^{3/4}-ke}{\sqrt p}\longrightarrow\frac4{13\sqrt3}.
$$

Indeed $p=3d^2/16+O(k^{5/2})$ and
$C(3/16)^{3/4}\sqrt{13/3}=1$, giving the expansion from the
exact polynomial for $d$. Use $d/\sqrt p\to4/\sqrt3$ and $ke=kd-k$.
The maximum $U(p)$ is at least $ke$ by (1). Such a sequence
therefore suffices for the matching upper bound on the liminf.

For $r=48n+41$, the polynomial $p$ in $n$ has integer coefficients,
as $48p=F(r)$ with

$$
 F(T)=169T^8+52T^6+104T^5-126T^4+16T^3-68T^2-24T+21
$$

and $48\mid F(41)$. The degree-eight polynomial is irreducible
over $\mathbb Q$. Modulo 19 the degree is preserved and

$$
 T^{19^8}\equiv T\pmod F,\qquad
 \gcd(T^{19^4}-T,F)=1 .
$$

Indeed the residue of $T^{19^4}$ has ascending coefficients
$(5,1,13,0,6,14,8,10)$. The first test leaves only irreducible
degrees dividing eight and rules out multiplicities, and the second
excludes every proper divisor of eight. An invertible affine
substitution over $\mathbb Q$ preserves irreducibility.
The two values of $rp$ at $n=0,1$ are relatively prime, excluding
a fixed prime divisor and ensuring primitive polynomials. Both
leading coefficients are positive. Hence Hypothesis H for these
two polynomials supplies the required simultaneous primes.

## 3. A finite certificate

For $n=0$ we have $r=41$ and $p=28118980481843$. Use
$d=12246084$, $e=12246083$, $u=6122960$, $k=1681$ and
$(rA,W)=(861,1680)$. From the repository root run

~~~sh
python -B -O paper/directional/pairs/check_unequal_second.py
~~~

[The checker](check_unequal_second.py) uses trial division,
finite-field polynomial arithmetic, exact rounding and integer
enumeration. For a plane Gram matrix with diagonal entries $a,b$
and determinant $D$, the squared coordinates at norm at most $h$
are bounded by $hb/D$ and $ha/D$, by completing the square.
The resulting boxes include every vector needed for (1).

~~~text
degree 8 irreducible modulo 19, product fixed divisor 1
r = 41, p = 28118980481843, minima = 12246084, 12246083
first X excess = 20585665523 (2 versus 0), first X off-plane norm = 20585847044
~~~

The finite check establishes one pair at this prime.
It does not determine $U(p)$ or establish infinitely many prime values.
