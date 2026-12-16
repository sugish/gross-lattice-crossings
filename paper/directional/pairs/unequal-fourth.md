# Finite cluster values of the fourth term

Keep $M,C,D_0,\lambda,x=\lambda p^{1/8},d(R)$ and $U(p)$ from the
[upper curve](unequal-third.md). Here $U(p)$ is the maximum first
primitive excess over ordered pairs of Gross lattice types with
unequal minima. Along primes $p\to\infty$ define

$$
 J_p=\frac{Cp^{3/4}-D_0\sqrt p-(11/6)x^3-U(p)}{x^2}.
$$

Take $t\in\{1,-1\}$ and a positive multiple $D$ of four, excluding
$(t,D)=(1,4)$. Define

$$
 \begin{aligned}
 \gamma_{t,D}&=\frac D3-\frac{5t}6-\frac{13}{12}-\frac{20}{39},\\
 P_{t,D}(R)&=\frac{3d(R)^2/4+(R+t-D)d(R)-(R+t)^2}{4},\\
 12L_{t,D}(R)&=12R^2d(R)-10R^3+(22t-16D+13)R^2\\
 &\qquad -(2+6t)R+4D-10t-7.
 \end{aligned}
$$

Write $\mathcal H_{t,D}$ for the statement that infinitely many
primes $r\equiv-t\bmod4$ give a prime $p=P_{t,D}(r)$.

**Theorem.** The finite cluster values of $J_p$ are exactly the
$\gamma_{t,D}$ for which $\mathcal H_{t,D}$ holds. The candidates
form two disjoint progressions, with $j=0,1,\ldots$.

| $t$ | $D$ | $\gamma_{t,D}$ |
|---|---|---|
| $1$ | $8+4j$ | $37/156+4j/3$ |
| $-1$ | $4+4j$ | $89/156+4j/3$ |

For each fixed $(t,D)$ and all sufficiently large prime inputs
$r,p$ as above, there is a unique maximizing ordered pair and

$$
 U(p)=L_{t,D}(r),\qquad J_p=\gamma_{t,D}+O_D(1/x).
 \tag{1}
$$

Conversely, for every fixed real $B$, all sufficiently large primes
with $J_p\le B$ come from the finite list with $\gamma_{t,D}\le B$.
In particular only $O_B(X^{1/8}/\log X)$ primes $p\le X$ have
$J_p\le B$. A [sieve refinement](unequal-rare.md) saves another
factor of $\log X$.

These assertions are unconditional. Section 3 gives the additional
consequence of [Schinzel and Sierpiński's Hypothesis H](https://doi.org/10.4064/aa-4-3-185-208)
that a candidate occurs exactly when $48P_{t,D}$ is irreducible
over $\mathbb Q$. The [irreducibility proof](unequal-irreducible.md)
verifies this for every listed candidate. Thus under Hypothesis H
both progressions occur in full. Section 4 treats the second
candidate separately with a small certificate.

For an unconditional relaxation of the prime input, [each candidate
has a family of actual pairs](delay-cubic-attainment.md#2-fixing-the-fourth-coefficient)
with prime index and at most twelve prime factors of the reduced
discriminant. This is a statement about the pair's first excess.

[Restricting the characteristic to a fixed residue class](delay-residue23.md#2-a-finite-test-for-any-fixed-modulus)
selects a periodic list of candidate labels. At $23B(p)=8p+121$
the first remaining label is $(1,12)$.

**Formal verification.** [DelayFourth.lean](../../../lean/GrossCrossings/Directional/DelayFourth.lean)
proves the two progressions, their uniqueness and separation,
finiteness below any bound, the rounding identities in Section 1,
and the absence of a fixed prime divisor in Section 3. The geometric
construction, asymptotic analysis and sieve bounds are paper proofs.

## 1. Constructing the maximizing pair

Fix $(t,D)$ and take a sufficiently large prime $r\equiv-t\bmod4$
such that $p=P_{t,D}(r)$ is prime. Set

$$
 k=r^2,\quad W=k-1,\quad b=(4k-1)/3,\quad d=d(r)=4kb-W^2,
 \qquad e=d-D,\quad m=r+t,\quad u=d/2-m.
$$

Then $de-u^2=4p$. As $k\equiv1\bmod24$ we have
$d\equiv4\bmod8$, $4\mid e$, $4\mid m$ and $2\mid u$. Use the
[completion construction](fixed-planes.md#1-completion-labels)
with these data.

| Lattice | Plane basis | Gram entries $(11,12,22)$ | Parameter | Label |
|---|---|---|---|---|
| $Y$ | $v,w$ | $(d,u,e)$ | $1$ | $(0,0)$ |
| $X$ | $v,rw$ | $(d,ru,ke)$ | $k$ | $(rA,W)$ |

Here $A=3(r+1)/2$ for $t=1$ and $A=(r-1)/2$ for $t=-1$.
The determinants are $4p$ and $4kp$. At parameter one, writing
$J$ for the Gram matrix in $Y$, we can take the polar matrix
$\operatorname{diag}(\operatorname{adj}(J)/2,2)$ directly.
It is even integral of determinant $2p$ by the divisibilities
above. In $X$,
$A$ is even, so $(rA)^2\equiv-ke\bmod4k$. Moreover
$W^2\equiv-d\bmod4k$, and $AW\equiv u\bmod2r$ since both sides
are even and reduce to $-t-1/2$ modulo $r$. These are actual
Gross lattices.

We have $d\sim13k^2/3$, $p\sim3d^2/16$ and $0<2u<e<d$ eventually.
The reduced plane in $Y$ gives minimum $e$ since the height cost
outside it is at least $p$. In the plane of $X$ the squared
transverse length $4kp/d$ exceeds $d$. For last coordinate one
and second coordinate zero, the shift along $v$ has distance

$$
 \delta=\frac{d-tmW}{2rd}
$$

from the nearest half integer. Indeed the nearest odd $n$ in
[equation (7)](unequal-third.md#1-the-cost-of-the-final-rounding)
is one since $m/r\to1$ and $mW/d=O(1/r)$. Thus $0<\delta<1/2$
and rounding is unique. By equation (8) there the least norm with
these two coordinates is

$$
 \begin{aligned}
 kd+(m-D)b-bm^2/d-d\delta(1-\delta)
 &=kd+(m-D+1)b-\frac{d-tmW}{2r}-\frac{m^2}{4}\\
 &=L_{t,D}(r).
 \end{aligned}
$$

The first equality uses $d+W^2=4kb$ and $W+tm=rm$.
Write $L=L_{t,D}(r)$. We have $d<L<ke<p$ since
$ke-L=(5/6)r^3+O_D(r^2)$ and $L\sim kd$.
Any nonzero second coordinate at last coordinate one increases
the transverse cost by at least $(4kp/d)(1-W/k)=4p/d>d/4$,
exceeding the maximum saving along $v$. Negation covers last
coordinate minus one. Larger absolute last coordinates cost
at least $4p/k>ke$. This proves that $X$ has minimum $d$ and
its least norm outside the plane is $L$.

Below $L$ every primitive vector of $X$ stays primitive in $Y$.
Indeed $iv+jrw$ with $\gcd(i,j)=1$ can lose primitivity only if
$r\mid i$, forcing norm at least $ke$. At $L$ the rounded vector
completes a basis in $X$ and its norm cannot occur in $Y$ by
[three-norm rigidity](../limits/README.md#1-matrices-short-norms-and-a-common-plane).
The other two basis norms $d,ke$ already occur in $Y$, all three
are below $p$, and the minima distinguish the types. The same
primitivity argument excludes any primitive plane vector of norm
$L$ in $X$. The first excess is therefore $L$, with counts two and
zero.

Directly from $p=P_{t,D}(r)$ we get $x^2=k+1/13+O_D(1/r)$.
Subtracting $L$ in
[equation (9)](unequal-third.md#2-two-discrete-minimizations)
with its $O_D(r)$ remainder gives

$$
 Cp^{3/4}-D_0\sqrt p-L
 =\frac{11}6x^3+\gamma_{t,D}x^2+O_D(x).
$$

The constructed pair satisfies the [isolation threshold](unequal-isolation.md)
for all sufficiently large such primes, since $x^3=o(\sqrt p)$.
Any maximizing pair must then be this pair. This proves (1).

## 2. Exhaustion at bounded fourth term

Consider any sequence of primes tending to infinity with $J_p\le B$.
Choose a maximizing ordered pair at each prime. It satisfies (4) in
[the upper curve proof](unequal-third.md). Sections 1 and 2 there
give $k=r^2$ for a prime $r$, $d=d(r)$, $m=r+t$ with $t=\pm1$,
$4\mid m$, $4\mid D$, $0<D=O(r)$ and $p=P_{t,D}(r)$.
The case $(1,4)$ is excluded there by $r-1\mid48p$.
Equation (11) gives

$$
 J_p\ge\gamma_{t,D}-O(1/x).
$$

The error here is valid along the sequence even before $D$ is
bounded, since $m,D=O(r)$ in the improved remainder of (9).
Thus $D$ is bounded. Passing to a subsequence fixes $(t,D)$,
and (1) now gives the limit $\gamma_{t,D}\le B$.
Applying this to a hypothetical sequence outside the stated finite
list proves exhaustion. Each polynomial has degree eight and
positive leading coefficient, so $p\le X$ forces $r\ll_B X^{1/8}$.
The counting bound follows from the elementary prime counting
estimate $\pi(y)\ll y/\log y$.
For any convergent subsequence of $J_p$, apply this extraction
with $B$ an upper bound. Along the resulting fixed branch,
$r\to\infty$, so its limiting value requires $\mathcal H_{t,D}$.
Conversely (1) proves sufficiency.

## 3. Local obstructions and irreducibility

Set $G(T)=13T^4+2T^2-3$ and

$$
 F_{t,D}(T)=48P_{t,D}(T)=G(T)^2+4(T+t-D)G(T)-12(T+t)^2 .
$$

If $F=F_{t,D}$ is reducible over $\mathbb Q$, so is $cF$ over
$\mathbb Z$ for a positive integer $c$, with two nonconstant
factors. For large $r$ both factors have absolute value greater
than $48c$. Their product cannot be $48c$ times a prime. Thus
irreducibility is necessary unconditionally.

For sufficiency under Hypothesis H put $r=48n+a$, taking $a=31$
when $t=1$ and $a=5$ when $t=-1$. Then $a\equiv-t\bmod4$.
Write $v=d(a)/4$ and $w=(a+t)/2$. The pairs $(v,w)$ are
$(1000641,16)$ and $(681,2)$ respectively. Hence

$$
 P_{t,D}(a)=3v^2+(a+t-D)v-w^2
$$

is integral and $P_{t,D}(48n+a)$ has integer coefficients, since
all positive powers of $n$ in $F(48n+a)$ have coefficients divisible
by $48$.

No prime divides $rP_{t,D}(r)$ for all integers $n$.

* At two and three use $n=0$. Here $a$ is coprime to six,
  $v$ is odd and divisible by three, $w$ is even and prime to
  three, and $a+t-D$ is even. Thus $P_{t,D}(a)$ is coprime to six.
* At every prime $\ell\ge5$ we can arrange $r\equiv1$ or $-1$
  modulo $\ell$ since $48$ is a unit. The two values of $F$ cannot
  both vanish there since $G(1)=G(-1)=12$ and
  $F(1)-F(-1)=48(2-t)$ is either $48$ or $144$.

When $F$ is irreducible over $\mathbb Q$ the two polynomials in $n$
are irreducible there, have positive leading coefficients and, by
the local checks, are primitive with no fixed prime divisor of
their product. Hypothesis H gives $\mathcal H_{t,D}$. Consequently,
under that hypothesis the finite cluster set is determined by the
irreducibility test alone.

## 4. The second candidate and the gap

At $t=-1,D=4$ the polynomials are

$$
 \begin{aligned}
 48P_{-1,4}(T)&=169T^8+52T^6+52T^5-334T^4+8T^3-64T^2+12T+57,\\
 12L_{-1,4}(T)&=12T^2d(T)-10T^3-73T^2+4T+19.
 \end{aligned}
$$

Modulo five, $F=48P_{-1,4}$ has degree eight,
$T^{5^8}\equiv T\bmod F$ and $\gcd(T^{5^4}-T,F)=1$.
The ascending coefficients of $T^{5^4}\bmod F$ are
$(0,4,1,3,3,4,0,2)$. All factor degrees divide eight and none
divides four. This proves irreducibility over $\mathbb Q$.
For the specific progression $r=48n+17$ the product $rP_{-1,4}(r)$
already takes coprime values at $n=0,1$.

The same modular irreducibility check works for $t=-1,D=4+20j$
for every integer $j\ge0$. The
[modulo seven check](unequal-third.md#4-the-prime-values-question-and-one-certificate)
works for $t=1,D=8+28j$. Thus Hypothesis H gives infinitely many
finite cluster values in each progression.

Let $\mathcal P_1$ be the primes $p=P_{1,8}(r)$ for primes
$r\equiv3\bmod4$, and use the real inverse $R(p)$ from the upper
curve. Then

$$
 \liminf_{\substack{p\to\infty,\ p\ \mathrm{prime}\\p\notin\mathcal P_1}}
 \frac{L_{1,8}(R(p))-U(p)}{x^2}=\frac13
 \quad\Longleftrightarrow\quad \mathcal H_{-1,4}.
$$

Indeed the quotient is $J_p-37/156+O(1/x)$ by (3) there and
its lower limit is at least $1/3$ by (2). The value $89/156$
requires $\mathcal H_{-1,4}$ by the theorem and cannot arise along
$\mathcal P_1$ by (1). This proves conditional sharpness of that
gap using just Hypothesis H for the two polynomials on $48n+17$.

Run [the checker](check_unequal_fourth.py) from the repository root.
It uses [the third-term checker](check_unequal_third.py) and
[its arithmetic helper](check_unequal_second.py).

~~~sh
python -B -O paper/directional/pairs/check_unequal_fourth.py
~~~

~~~text
all branches: small-prime checks at 2, 3, 5, 7 passed
degree 8 irreducible modulo 5, product fixed divisor 1
r = 17, p = 24587585807, minima = 362116, 362112
first X excess = 104645679 (2 versus 0), plane obstruction = 104650368
~~~

The finite example enumerates primitive vectors through $ke$ in
both lattices. It certifies this pair's first excess. The isolation
theorem gives no explicit threshold here, so we make no claim
that $U(24587585807)$ has already reached the formula.
