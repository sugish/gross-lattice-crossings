# A larger deficit when the unrestricted maximum approaches its lower limit

For a prime $p$, write $B(p)$ for the maximum first primitive excess
over all ordered pairs of distinct Gross lattice types, and $U(p)$
for the maximum over pairs with different minima. Put

$$
 M=4/\sqrt3,\quad C=\sqrt{16M/13},\quad z_*=C/M,\quad
 x=\sqrt{z_*}\,p^{1/8},\quad D_0=M/13,\qquad
 \Delta(p)=Cp^{3/4}-U(p).
$$

The [global lower bound](unequal-sharp.md) for the lower limit of
$\Delta(p)/\sqrt p$ is $D_0$. We obtain a strictly larger constant
on the primes relevant to the [lower limit of $B(p)/p$](../limits/).

**Theorem.** Along primes $p\equiv1\bmod4$,

$$
 \liminf\frac{\Delta(p)}{\sqrt p}
 \ \ge\ D_1=\frac{29}8D_0=\frac{29}{26\sqrt3}.
 \tag{1}
$$

Consequently **every** sequence of primes tending to infinity with
$B(p)/p\to1/6$ satisfies (1). In fact the
[sign criterion](../spectrum/tail.md#6-which-primes-approach-the-lower-endpoint)
forces $p\equiv1\bmod24$ eventually on such a sequence.

Under [Schinzel's Hypothesis H](https://doi.org/10.4064/aa-4-3-185-208)
there exists a single sequence realizing both limits

$$
 \frac{B(p)}p\longrightarrow\frac16,\qquad
 \frac{\Delta(p)}{\sqrt p}\longrightarrow D_1.
 \tag{2}
$$

More generally, for each fixed $\alpha\in\{1,5,13,17\}$ and each
finite prescription of signs $(p/\ell)$ at primes $\ell\ge5$, the
lower limit in (1) is $D_1$ on the corresponding primes
$p\equiv\alpha\bmod24$ under the same hypothesis.
Only simultaneous prime values in Section 4 require that hypothesis.

[The residue table](slope-fibres.md) gives the conclusion at each
cluster value of $B(p)/p$. The [next-order estimate](unequal-parity-cubic.md)
also identifies the sharp candidate at the scale $x^3$ in these
four classes.

## 1. A parity restriction on the plane

Take any sequence of ordered pairs at primes $p\equiv1\bmod4$
tending to infinity, with different minima and first excess $h=h_X$
satisfying $Cp^{3/4}-h=O(\sqrt p)$. It suffices to analyze such
sequences for the lower bound, by the global bound.
Use [the geometric reduction and estimates (8)–(11)](unequal-sharp.md).
The minima are $d=d_X>e=d_Y$. There are plane bases $v,rw$ in $X$
and $v,w$ in $Y$ with $\|v\|^2=d$, $\|w\|^2=e$, and $r$ prime.
Write $k=r^2$, $u=\langle v,w\rangle\ge0$. Thus $de-u^2=4p$,
$2u\le d$ by minimality of $e$, and

$$
 k=x^2+O(1),\qquad d,e=M\sqrt p+O(k),\qquad
 D=d-e=O(k),\qquad d/2-u=O(k).
$$

Here the normalized loss in (10) of that proof is $O(p^{-1/4})$.
Use the positive sign of the second label $W$ in the centered
interval in $X$, by reversing the completing vector if necessary.
By (11), $l=k-W$ is a bounded positive integer.

If $l\ge2$, the proof of [the square-root estimate](unequal-sharp.md#4-loss-from-the-integer-lift)
applies with $(2l-l^2/k)/b-b/4$ in place of $(2-1/k)/b-b/4$,
where $b=d/\sqrt p$. In fact $W^2/k^2=(1-l/k)^2$ in the
exterior cost. This gives

$$
 \frac{Cp^{3/4}-h}{\sqrt p}
 \ge\frac{4/M-M/4}{2(1-1/M^2)}-o(1)=4D_0-o(1)>D_1
$$

eventually. We can therefore work with $W=k-1$.

The [label congruence](fixed-planes.md#1-completion-labels) gives
$d+W^2=4k b_0$ with $b_0$ an integer. Since $k\equiv1\bmod24$ and
$d=(13/3)k^2+O(k)$, we can write

$$
 b_0=(4k-1)/3+j,\qquad
 d=(13k^2+(2+12j)k-3)/3,\qquad j\in\mathbb Z,\quad j=O(1).
 \tag{3}
$$

Put $q=d/4\equiv1+j\bmod4$. The determinant forces $u$ even.
Write $m=d/2-u=2v_0$. The first label is $rA$ since its square
is $-ke$ modulo $4k$. Hence

$$
 D\equiv A^2\bmod4,\qquad
 p=3q^2+(m-D)q-v_0^2=4q^2-Dq-(v_0-q)^2 .
 \tag{4}
$$

If $D\equiv0\bmod4$ the right side cannot be one modulo four.
Thus $D\equiv1\bmod4$, and (4) gives $q\equiv2$ or $3\bmod4$.
In either case $v_0$ is odd. Both possibilities matter. Consequently $j\ge1$ or $j\le-2$.

Now $4p=3d^2/4+(m-D)d-m^2$. Using (3), $m,D=O(k)$ and expanding,

$$
 Cp^{3/4}
 =kd+(1/3+2j)k^2+k(m-D)+O(k).
 \tag{5}
$$

Indeed factor the left side as
$kd\sqrt{3d/(13k^2)}(1+4(m-D-m^2/d)/(3d))^{3/4}$.
Both deviations from one inside the powers are $O(1/k)$.
The two bounds from loss of primitivity and a completing vector are

$$
 h\le ke,\qquad
 h\le\frac{4b_0 p}{d}+\frac d4
   =kd+\frac{3j}4d+b_0(m-D)-b_0m^2/d .
$$

The latter uses the height and transverse costs at last coordinate
one and second coordinate zero, with the rounding cost bounded by
$d/4$, as in [the rounding argument](unequal-third.md#1-the-cost-of-the-final-rounding).
Subtracting gives

$$
 \frac{Cp^{3/4}-h}{k^2}\ \ge\
 \max\left(\frac13+2j+\frac mk,\quad
           \frac13-\frac54j+\frac{D-m}{3k}\right)+O(1/k).
 \tag{6}
$$

For $j\ge1$ the first entry is at least $7/3$. Otherwise take
one quarter of the first plus three quarters of the second to get
$1/3-7j/16+D/(4k)\ge29/24$. Since $k^2/\sqrt p\to z_*^2=3D_0$,
this proves (1).

## 2. Uniqueness in the equality regime

If the left side of (6) tends to $29/24$, then eventually $j=-2$,
$D/k\to0$ and both entries tend to $29/24$, whence $m/k\to39/8$.
For these pairs

$$
 p=\frac{169}{48}k^4\left(1-\frac{49}{26k}+o(1/k)\right),\qquad
 x^2=k-\frac{49}{104}+o(1),\qquad
 \frac{m^2}d\to\frac{351}{64}.
$$

The first equality follows from (3) and (4). Thus rounding
$x^2+49/104$ fixes $k$ and (3) fixes $d$. Since $5<351/64<6$,
we recover $m^2$ as $5d$ plus the least nonnegative residue of
$-4p$ modulo $d$. This determines $m,u,e$.
Both saturated completions are unique up to isometry as in the
[isolation proof](unequal-isolation.md#2-recovering-the-ordered-pair).

Hence there is $\epsilon>0$ such that, at any sufficiently large
$p\equiv1\bmod4$, at most one ordered pair with unequal minima has
$Cp^{3/4}-h\le (D_1+\epsilon)\sqrt p$. Otherwise use two such pairs
at increasing primes with $\epsilon\downarrow0$. By (1) each satisfies
the equality regime, and the recovery just given makes them identical.

## 3. Construction at the new bound

For a prime $r$ in one of the four classes below set

$$
 \begin{aligned}
 k&=r^2,\quad W=k-1,\quad b_0=(4k-7)/3,\quad
 q=(13k^2-22k-3)/12,\quad d=4q,\quad e=d-1,\\
 n&=(39r+1)/8,\quad m=nr+2,\quad
 u=d/2-m,\quad A=(r+5)/2,\\
 p&=P(r)=3q^2+(m-1)q-(m/2)^2.
 \end{aligned}
$$

| $r\bmod576$ | $n\bmod8$ | $m\bmod24$ | $q\bmod24$ | $p\bmod24$ |
|---:|---:|---:|---:|---:|
| 233 | 0 | 18 | 23 | 1 |
| 73 | 4 | 22 | 23 | 5 |
| 521 | 4 | 6 | 23 | 13 |
| 41 | 0 | 18 | 7 | 17 |

Assume $p$ prime and $r$ sufficiently large.
Use the [completion construction](fixed-planes.md#1-completion-labels).

| Type | Plane Gram entries $(11,12,22)$ | Parameter | Label |
|---|---|---|---|
| $Y$ | $(d,u,e)$ | $1$ | $(1,0)$ |
| $X$ | $(d,ru,ke)$ | $k$ | $(rA,W)$ |

Indeed $de-u^2=4p$, $d\equiv0\bmod4$, $e\equiv3\bmod4$, $u$ even.
For $Y$ the Schur complement construction at parameter one
has even integral upper block
$(\operatorname{adj}J+\operatorname{diag}(1,0))/2$ for the plane matrix $J$.
In $X$, $A$ is odd, $W^2+d=4kb_0$, and $AW\equiv u\bmod 2r$
since both sides are even and equal $-5/2$ modulo $r$.
As $0<2u<e<d$ the reduced plane of $Y$ has minimum $e$, and vectors
outside cost at least $p$. In the plane of $X$ the squared transverse
length $4kp/d$ exceeds $d$. For last coordinate one and second
coordinate zero the shift along the first axis is

$$
 \theta=\frac{rA+(ru/d)W}{2k}
        =\frac{r+1}{4}+\frac{2-mW/d}{2r}.
$$

As $r\equiv1\bmod4$, its distance to the nearest half integer is
$\delta=(2-mW/d)/(2r)=7/(16r)+O(1/r^2)$.
The rounded vector has norm

$$
 L=\frac{4b_0p}{d}+d(1/2-\delta)^2,\qquad
 L-ke=-\frac32d+b_0 m-(b_0-k)-b_0m^2/d-d\delta(1-\delta)
      =-\frac{83}{48}r^3+O(r^2).
$$

Here $b_0m-3d/2=r^3/6+O(r^2)$. A nonzero second coordinate adds
at least $4p/d>d/4$ to the transverse cost, more than the largest
saving along the first axis. Negation covers last coordinate minus
one, and larger absolute last coordinates cost at least $4p/k>ke$.
Thus $d<L<ke<p$ and $X$ has minimum $d$. The minima distinguish
the two types.

Below $L$ every primitive vector in $X$ remains primitive in $Y$
since any failure requires divisibility by $r$ in the latter plane
and hence norm at least $ke$. The rounded vector completes a basis
in $X$ with norms $d,ke,L$. The first two are represented in $Y$,
so by [three-norm rigidity](../limits/README.md#1-matrices-short-norms-and-a-common-plane)
$L$ cannot be represented in $Y$. We get $h_X=L$ with counts two and
zero. By (5),

$$
 \frac{Cp^{3/4}-L}{k^2}=\frac13-4+\frac{39}{8}+O(1/r)
 =\frac{29}{24}+O(1/r).
$$

Section 2 now shows that $U(p)=L$ with a unique maximizing pair
at all sufficiently large prime inputs of the construction.

## 4. Choosing signs at the same primes

Let $F=768P$. Its coefficients, in increasing order, are

$$
 (-816,-120,-3979,-410,-4099,104,-5096,0,2704).
$$

In each row of the table above, with representative $a$, expansion
gives $P(a+576T)\in P(a)+24T\mathbb Z[T]$.
Modulo seven, $F$ retains degree eight, $T^{7^8}\equiv T\bmod F$
and $\gcd(T^{7^4}-T,F)=1$. Thus $F$ is irreducible over the rationals
by the [same finite-field test](unequal-third.md#4-the-prime-values-question-and-one-certificate).

For each prime $\ell\ge5$ there are nonzero arguments at which
$P$ takes either nonzero quadratic sign. For $\ell\le71$ see
[the checker](check_unequal_parity.py). For $\ell\ge73$, a polynomial
of degree eight with zero coefficient in degree seven which is a
scalar times a square must satisfy $2F_8F_3=F_6F_5$ by comparing
the coefficients of the quartic square root. Here
$2F_8F_3-F_6F_5=-2^8\cdot3\cdot13^3$. Thus the
[Weil bound for quadratic character sums, Theorem 3.7](https://people.cs.uchicago.edu/~laci/papers/span1.pdf#page=14)
bounds the absolute complete sum by $7\sqrt\ell$. If one sign
were missing at nonzero arguments this sum would have absolute value
at least $\ell-10>7\sqrt\ell$, allowing eight zeros and an adverse
sign at zero.

Combine the row modulo 576 with a nonzero input of the prescribed
sign at each specified prime, using the Chinese remainder theorem.
On the resulting progression the polynomials $r$ and $P(r)$ in
the progression variable are integral with positive leading coefficients
and irreducible over $\mathbb Q$. Their product has no fixed prime
divisor. At the primes of the modulus this follows from the choices
and the table. At all others the argument ranges over the whole
residue field and the sign calculation applies.

Hypothesis H for these polynomials yields infinitely many prime pairs,
so Section 3 gives the asserted constrained lower limit. To obtain
(2), use $a=233$ and require positive signs at successively longer
finite initial lists of primes starting at five. At each step take
a larger prime than before. The sign criterion cited above gives
$B(p)/p\to1/6$ along this very sequence.

## 5. Checks and scope

[DelayParity.lean](../../../lean/GrossCrossings/Directional/DelayParity.lean)
checks the determinant congruence, the optimization in (6), and the
equality parameters of that two-term maximum. The asymptotic reduction,
construction, sign argument and passage to the unrestricted slope
are on paper.

From the repository root run

~~~sh
python -B -O paper/directional/pairs/check_unequal_parity.py
~~~

For $r=16361$ the checker proves primality of
$p=18076911062157657939803513926784881$ and obtains minima
310499906266100156 and 310499906266100155. The first excess of $X$
is 83115335579584558941821920, with counts two and zero.
The finite check concerns this pair. Identifying the maximum at this
particular prime would require more than the eventual assertion above.
