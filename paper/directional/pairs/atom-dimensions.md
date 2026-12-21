# Why the mean atomic mass is twice its typical size in dimension two

Consider a random flat torus of dimension $d\ge 2$. What fraction
of the distribution of a distance ratio consists of point masses?
For a random multiplier modulo a large prime, the answer depends
strongly on the dimension. In the plane half of the mean comes from
exceptional multipliers with unusually short integer relations.
In higher dimensions these exceptional multipliers account for
asymptotically all of the mean.

This is a theorem about marked Euclidean lattices. Its prime modulus
varies independently of any quaternion discriminant. No simultaneous
equidistribution of Gross planes with growing level is assumed or
claimed. For the fixed-level plane calculation see
[the classification of atoms](marked-atoms.md).

## 1. Results

Write $X_d$ for the space of covolume-one lattices in $\mathbb R^d$,
with Haar probability. Let $P$ be an odd prime and
$a\in\mathbb F_P^\times$. Draw $\Lambda\in X_d$, then choose $Q$
uniformly among the $P^d-1$ nonzero points of order $P$ on
$\mathbb R^d/\Lambda$. Use Euclidean distance to the origin on the
torus. Define

$$
 R=\frac{\max(\operatorname{dist}(Q,0)^2,\operatorname{dist}(aQ,0)^2)}
          {\min(\operatorname{dist}(Q,0)^2,\operatorname{dist}(aQ,0)^2)},
 \qquad
 A_d(P,a)=\sum_{r:\Pr(R=r)>0}\Pr(R=r).
$$

The probability in this definition includes the choice of lattice.
For one fixed lattice the law over $Q$ alone is always discrete.

**Theorem 1 (mean and typical mass).** In the following limits $a$ is
uniform in $\mathbb F_P^\times$ and $P$ tends to infinity through odd
primes. All logarithms are natural. In dimension two,

$$
 \mathbb E_a A_2(P,a)=\frac{24}{\pi^2}\frac{\log P}{P}+O(P^{-1}),
 \qquad
 \frac{P}{\log P} A_2(P,a)
 \ \xrightarrow{\Pr}\ \frac{12}{\pi^2}.
 \tag{1}
$$

In particular the mass divided by its mean tends to $1/2$ in
probability. For $d\ge3$ put $c(s)=4\zeta(s-1)/\zeta(s)-2$
for $s>2$. Then

$$
 \mathbb E_a A_d(P,a)\sim\frac{c(d)}P,\qquad
 P^{d/2}A_d(P,a)\ \Longrightarrow\
 Z_d=\frac12\sum_{z\in L_{\rm prim}}\|z\|_\infty^{-d},
 \qquad L\sim X_2 .
 \tag{2}
$$

The lattice $L$ in this law is always **two-dimensional**. It records
relations between two points, even if the points live on a torus of
much higher dimension. Here $L_{\rm prim}$ denotes the nonzero vectors
indivisible in $L$.

**Theorem 2 (fluctuations and tails).** Put

$$
 W_{d,P}=P^{d/2} A_d(P,a)-
       \mathbf 1_{d=2}\frac{2}{\zeta(2)}\log P .
$$

There is also a limit law $W_{2,P}\Longrightarrow Z_2$, given by a
regularized sum on $X_2$ in (13) below. For every $d\ge2$,

$$
 \Pr(Z_d>t)\sim \frac{2}{\zeta(2)}t^{-2/d}
 \quad(t\to\infty).
 \tag{3}
$$

The same asymptotic holds for $\Pr_a(W_{d,P}>t)$ whenever
$t=t(P)\to\infty$ and $t=o(P^{d/2})$.

The proofs of the two mean estimates and the convergence in
probability in (1) use only elementary lattice counting. The Hecke
equidistribution theorem enters in the distributional limits.

## 2. An exact formula using a planar lattice of relations

Use the closed origin-centered Voronoi cell $V_\Lambda$ of $\Lambda$.
For $u>0$ define

$$
 B_d(u)=\int_{X_d}\#\big((\Lambda\setminus\{0\})\cap uV_\Lambda\big)
             \,d\mu_d(\Lambda).
$$

This function vanishes for $u<2$, since a nonzero vector $w\in\Lambda$
cuts its own ray at $w/2$ or earlier. For $u\ge1$ we have uniformly
in $\Lambda$

$$
 (u-1)^d\le\#(\Lambda\cap uV_\Lambda)\le(u+1)^d.
$$

Indeed, the union of the Voronoi cells centered at the indicated
points contains $(u-1)V_\Lambda$ and lies in $(u+1)V_\Lambda$, by
central symmetry and convexity. The cells tile up to sets of volume
zero. Thus $B_d$ is finite, nondecreasing and

$$
 B_d(u)=u^d+O_d(u^{d-1})\qquad(u\ge1).
 \tag{4}
$$

Let

$$
 \mathcal L=\mathcal L_{P,a}
   =\{(b,c)\in\mathbb Z^2:c\equiv ab\bmod P\},\qquad
 h(b,c)=\max(|b|,|c|).
$$

It has index $P$. In sums below take the set $\mathcal D$ of
$(b,c)\in\mathcal L$ with $b>0$, $\gcd(b,c)=1$ and $h<P/2$.
Then $c\ne0$. The **whole atomic part** of the ratio law is

$$
 \frac1{P^d-1}\sum_{(b,c)\in\mathcal D} B_d(P/h)\,
          \delta_{\left(h/\min(b,|c|)\right)^2}.
 \tag{5}
$$

Equal ratios are added, including those arising from interchanging
the sizes. Write $w_d(h)=B_d(P/h)/(P^d-1)$, suppressing $P$.

**Proof.** Write $Q=x/P$ and $aQ=y/P$ modulo $\Lambda$ with the
shortest representatives $x,y\in\Lambda\cap PV_\Lambda$. These
representatives are unique almost surely. In integer coordinates
an equality of lengths of two different candidates is a nontrivial
equation on the positive definite Gram matrix, unless they are
negatives. Negatives cannot represent the same nonzero residue as
$P$ is odd. The exceptional hypersurfaces are null and there are
countably many. One may work locally with all positive definite
matrices, since scaling changes neither an equality nor the ratio.

When $x,y$ are independent, the squared length ratio has absolutely
continuous law on this part. Indeed for fixed independent integer
vectors their two quadratic evaluations are independent linear
functionals on symmetric matrices. Their quotient has nonzero
differential on the positive cone, also after restricting to determinant
one by scale invariance. Haar measure on shapes has a smooth local
density. Restriction to the measurable sets selecting representatives,
folding at one and summation over countably many choices preserve
absolute continuity.

For parallel $x,y$ write $x=bw$, $y=cw$ with relatively prime
coefficients, $b>0$ and $0\ne w\in\Lambda$. The coefficients and $w$
are unique. In particular $w$ need not be primitive. The class of $w$
modulo $P\Lambda$ is nonzero, giving $c\equiv ab\bmod P$. Shifting
by $Pw$ shows $h<P/2$. Both representatives lie in $PV_\Lambda$
exactly when $w\in(P/h)V_\Lambda$, by convexity and symmetry.
Conversely every nonzero such $w$ yields a valid pair, since
$PV_\Lambda$ contains no nonzero point of $P\Lambda$. Uniqueness
prevents overcounting. Averaging over $\Lambda$ proves (5).

For a **fixed** $\Lambda$ with unique representatives the same count
with the integrand of $B_d$ gives the fraction of parallel pairs. It
does not count additional length coincidences due to a special shape.

## 3. The mean over multipliers

A coprime pair with $b>0$, $c\ne0$, $h<P/2$ occurs at exactly one
multiplier. At height $h$ there are

$$
 n_h=4\varphi(h)-2\mathbf1_{h=1}
$$

such pairs. For $h>1$ either coordinate can have absolute value $h$,
the smaller magnitude has $\varphi(h)$ choices and the second coordinate
has two signs. Thus, writing $H=P/2$,

$$
 (P-1)\mathbb E_a A_d=\sum_{h<H} n_h w_d(h),
 \qquad
 w_d(h)=h^{-d}+O_d\left(\frac1{P h^{d-1}}\right).
 \tag{6}
$$

For $d>2$ dominated convergence gives $c(d)$ for the limit of this
sum. We use $\sum \varphi(h)h^{-s}=\zeta(s-1)/\zeta(s)$, obtained by
inserting $\varphi(h)=h\sum_{e\mid h}\mu(e)/e$. At $d=2$ the same
identity for $\varphi$ and the harmonic sum give

$$
 \sum_{h<H}\frac{\varphi(h)}{h^2}
    =\frac{\log H}{\zeta(2)}+O(1).
$$

The sum of the errors in (6) is $O(1)$ in dimension two. This proves
both mean estimates.

## 4. A single short direction and all remaining directions

Let $M$ be the least nonzero height in $\mathcal L$ and fix a vector
$v$ of height $M$, up to sign. Pigeonholing the pairs of integers in
$[0,\lfloor\sqrt P\rfloor]^2$ by $c-ab$ modulo $P$ gives $M\le\sqrt P$.
Also $M<H$ by taking $b=1$ and centering $c$. For nonzero vectors of
height below $P$, primitivity in $\mathcal L$ is equivalent to
coprimality of the two coordinates. Any common divisor is prime to
$P$ and can be divided out in the congruence. In particular we may
take $v\in\mathcal D$.

Put $K=P/M$. Every vector independent of $v$ has height at least
$K/2$, since the absolute determinant with $v$ is a positive multiple
of $P$. Write $N(t)$ for the count in $\mathcal D$ independent of $v$
with height at most $t$, for $0<t\le H$. It vanishes for $t<K/2$ and
satisfies

$$
 N(t)=\frac{2t^2}{\zeta(2)P}
       +O\left(\frac{t}{M}\log(2+t/K)\right)
       \ll\frac{t^2}{P}
 \qquad(K/2\le t\le H).
 \tag{7}
$$

To prove this, complete $v$ to a basis $v,w$ of $\mathcal L$.
Subtract a multiple of $v$ from $w$ to make its coordinate in a
position where $|v_i|=M$ at most $M/2$ in absolute value. The other
coordinate has absolute value at most $K+M/2$ by the determinant.
Counting by fundamental parallelograms in the square $[-t,t]^2$
introduces an error $O((tK+K^2)/P)=O(t/M)$ from its boundary.
Removing the line of $v$ costs $O(1+t/M)$, and halving counts signs
once. No other vector has first coordinate zero at these heights.
The count before the coprimality restriction is therefore
$2t^2/P+O(t/M)$. Apply Möbius inversion through $e\le2t/K$ since
the count at $t/e$ vanishes beyond this point. Extending the main
series to infinity costs $O(tK/P)=O(t/M)$. This proves (7).

By partial summation,

$$
 \sum_{\mathcal D\setminus\{v\}}h^{-2}
  =\frac{N(H)}{H^2}+2\int_{K/2}^H\frac{N(t)}{t^3}\,dt
  =\frac4{\zeta(2)P}\log M+O(P^{-1}).
 \tag{8}
$$

In fact the error integral is
$O((MK)^{-1}\int_{1/2}^\infty u^{-2}\log(2+u)\,du)$.
The sum of $1/h$ on this set is $O(1)$ by (7), so (6) yields

$$
 \boxed{A_2(P,a)=M^{-2}+\frac4{\zeta(2)P}\log M+O(P^{-1}).}
 \tag{9}
$$

All errors are uniform in $a$. For $d>2$, (7) on dyadic intervals
starting at $K/2$ bounds the contribution of the other directions by
$O_d(K^{2-d}/P)=O_d(P^{-d/2})$. Hence

$$
 A_d(P,a)=M^{-d}(1+O_d(P^{-1/2}))+O_d(P^{-d/2})
 \qquad(d>2).
 \tag{10}
$$

The choice of shortest direction in case of a tie is immaterial.

There is also a uniform description of the **locations** of the
smaller atoms in dimension two. For $T\ge1$ let $A_2(P,a;T)$ denote
the mass in (5) up to and including $T$. Write $R_v$ for the squared
ratio attached to $v$. Then

$$
 A_2(P,a;T)=M^{-2}\mathbf1_{R_v\le T}
   +\frac{4\log M}{\zeta(2)P}(1-T^{-1/2})+O(P^{-1}).
$$

Indeed, the sector $\min(|b|,|c|)\ge h/\sqrt T$ occupies the indicated
fraction of every centered square. Its boundary has length $O(t)$
uniformly in $T$ inside the square of radius $t$. Thus the counting
proof of (7) and (8) applies with that fraction in the main term,
including the degenerate case $T=1$.

## 5. Typical multipliers, rare relations and tails

For $1\le x<\sqrt{P/2}$, distinct primitive directions of height
at most $x$ give distinct multipliers, by the determinant bound.
Consequently,

$$
 \Pr_a(M\le x)=\frac1{P-1}\sum_{h\le x}n_h
 =\frac{2x^2/\zeta(2)+O(x\log(2x))}{P-1}.
 \tag{11}
$$

The estimate follows by counting coprime pairs in a square by
Möbius inversion. In particular $M\ge\sqrt P/(\log P)^{1/4}$ with
probability tending to one. On that event the first term of (9) is
$o(\log P/P)$ and $\log M\sim\frac12\log P$, proving (1).
The bounded variable $\log M/\log P$ also converges in mean to
$1/2$. Thus the $M^{-2}$ term supplies half the mean to leading order,
despite disappearing in probability on that scale.

For the finer tail put $Y=\sqrt P/M\ge1$. Equations (9) and (10) give

$$
 W_{2,P}=Y^2-\frac4{\zeta(2)}\log Y+O(1),\qquad
 W_{d,P}=Y^d(1+O_d(P^{-1/2}))+O_d(1)\quad(d\ge3).
$$

For any $0<\epsilon<1$, at all sufficiently large $t,P$ the event
$W_{d,P}>t$ lies between $Y^d>(1+\epsilon)t$ and
$Y^d>(1-\epsilon)t$, in order of inclusion. If $t=o(P^{d/2})$ the
corresponding thresholds for $M$ tend to infinity and are
$o(\sqrt P)$. Equation (11) gives the asserted finite-prime tail
after sending $\epsilon$ to zero. Strict inequalities make the same
asymptotic contribution since each height contributes $O(x/P)$.
The same squeeze with $P\to\infty$ first at continuity points of
the limit law gives (3), using monotonicity to pass to all $t$.
It remains to justify those limit laws.

## 6. The two-dimensional lattice behind every dimension

Use row lattices and put $L_P=P^{-1/2}\mathcal L$. As $a$ varies
uniformly, $L_P\Longrightarrow L\sim X_2$. Indeed the $P+1$ lines
modulo $P$ give all index-$P$ sublattices of $\mathbb Z^2$, and
our sample deletes only the two coordinate axes. The full set after
scaling is the Hecke orbit of the identity for
$P^{-1/2}\operatorname{diag}(1,P)$, by Smith normal form. The
unimodular matrices in the decomposition may both be taken of
determinant one by changing both signs of a corresponding basis
axis if needed. Apply [Eskin and Oh, Theorem 1.2](https://arxiv.org/pdf/math/0409507#page=2)
to $G=\mathrm{SL}_2(\mathbb R)$ and
$\Gamma=\mathrm{SL}_2(\mathbb Z)$. The matrix commensurates
$\Gamma$ since conjugation is that by a rational diagonal matrix,
and its degree $P+1$ tends to infinity.

For $L\in X_2$, write $\sum^\pm$ for summation over primitive
vectors modulo sign and $r(z)=\|z\|_\infty$. On each compact
$\mathcal K\subset X_2$ there is a common positive lower bound on
nonzero lengths and a common upper bound on the diameter of a
suitable fundamental parallelogram, by local bases and a finite cover.
The boundary estimate and Möbius inversion of Section 4 now give

$$
 N_L(t)=\sum_{r(z)\le t}^{\pm}1
   =\frac{2t^2}{\zeta(2)}+O_{\mathcal K}(t\log(2t))\quad(t\ge1).
 \tag{12}
$$

We use the fact that $N_L(t)\ll_{\mathcal K}t^2$ also for $t<1$.
In (5) the directions correspond exactly to the primitive sign
classes of $L_P$ with $r<\sqrt P/2$. On $L_P\in\mathcal K$, (6)
gives the contribution of each to $P^{d/2}A_d$ as
$r^{-d}+O_d(P^{-1/2}r^{1-d})$. For $d>2$, summing the error using
(12) costs $O_{d,\mathcal K}(P^{-1/2}\log(2P))$, and the omitted
tail of $\sum^\pm r^{-d}$ is $O_{d,\mathcal K}(P^{(2-d)/2})$.
The full sum is continuous by locally uniform convergence with
a continuous cutoff. Hecke equidistribution and tightness therefore
give (2). This argument uses weak convergence only for bounded
continuous tests of the statistic. The first moment was computed
separately in Section 3.

## 7. The centered limit in dimension two

Put $C=4/\zeta(2)$ and define

$$
 \begin{aligned}
 G_2(L)&=\lim_{T\to\infty}
      \left(\sum_{r(z)\le T}^{\pm}r(z)^{-2}-C\log T\right),\\
 g(x)&=\mathbf1_{0<\|x\|_\infty<1/2}
     \left(B_2(1/\|x\|_\infty)-\|x\|_\infty^{-2}\right),\\
 \kappa&=\frac1{2\zeta(2)}\int_{\mathbb R^2}g(x)\,dx,\qquad
 Z_2=G_2(L)-C\log 2+\kappa,\quad L\sim X_2 .
 \end{aligned}
 \tag{13}
$$

Set $g(0)=0$ and read $g$ as zero outside the indicated square.
By (12) and partial summation, the limit defining $G_2$ exists
with error $O_{\mathcal K}(\log(2T)/T)$ on compact sets. For
continuity at any fixed lattice one can take the cutoffs $T$ away
from its vector lengths. Each such finite sum is continuous at that
lattice. The uniform error on a compact neighborhood proves continuity
of $G_2$ there. By (4), $|g(x)|\ll\|x\|_\infty^{-1}$ on its support,
so the integral converges.

For $L\in\mathcal K$ and $R\to\infty$,

$$
 R^{-2}\sum_{z}^{\pm}g(z/R)=\kappa+o_{\mathcal K}(1).
 \tag{14}
$$

First remove $\|x\|_\infty<\delta$. Both the sum and integral lost
are $O_{\mathcal K}(\delta)$ by the preceding bound and (12), summing
over dyadic shells. On the rest of the square the function is bounded
and Riemann integrable as a function of the radius, since $B_2$ is
monotone. Approximate from above and below by step functions of the
radius and use (12) on each fixed square. The normalized number on a
fixed boundary tends uniformly to zero by enclosing it in a thin shell.
This proves (14).

For $R=\sqrt P$ the exact formula (5) gives

$$
 (1-P^{-2})P A_2
   =\sum_{r(z)<R/2}^{\pm}r(z)^{-2}
       +R^{-2}\sum_{z}^{\pm}g(z/R),\qquad z\in L_P .
$$

There is no vector on $r=R/2$ since $P$ is odd. Use (13) and (14)
on compacts, noting $C\log(R/2)=(C/2)\log P-C\log 2$. As in
Section 6 this proves $W_{2,P}\Longrightarrow Z_2$, completing
Theorem 2.

The same constant $\kappa$ occurs in the second term of the mean.
With $\gamma$ Euler's constant,

$$
 P\mathbb E_a A_2=C\log P+C(\gamma-\log 2)
 -\frac{4\zeta'(2)}{\zeta(2)^2}-2+\kappa+o(1).
$$

Indeed $(P-1)(1-P^{-2})\mathbb E_a A_2$ is the sum of
$n_h/h^2$ for $h<P/2$ plus the left side of (14) at
$R=P$, $L=\mathbb Z^2$, with the two axis classes deleted.
The removed correction is $O(P^{-1})$. In the first sum expand
$\varphi(h)$ as in Section 3 and use
$\sum_{n\le x}1/n=\log x+\gamma+O(1/x)$. The constant from
$-\sum_e\mu(e)\log e/e^2$ equals $-\zeta'(2)/\zeta(2)^2$.
Changing the prefactor to $P$ costs $o(1)$.

## 8. Moment transition

**Corollary.** For $d\ge3$ and $s>0$,

$$
 \mathbb E_a A_d(P,a)^s\sim
 \begin{cases}
 P^{-ds/2}\mathbb E Z_d^s & ds<2,\\
 \dfrac{2\log P}{\zeta(2)P} & ds=2,\\
 c(ds)/P & ds>2 .
 \end{cases}
$$

For $d=2$ the three corresponding asymptotics are
$(2\log P/(\zeta(2)P))^s$ for $s<1$, twice the typical value at
$s=1$ as in (1), and $c(2s)/P$ for $s>1$.

**Proof.** When $d>2$, (10) gives $P^{d/2}A_d\ll_d Y^d$. The
union bound over all primitive directions of height at most $x$
gives $\Pr(M\le x)\ll x^2/P$ for $1\le x\le\sqrt P$. Thus
$\Pr(Y>t)\ll t^{-2}$ for $t\ge1$. This gives uniform integrability
of the scaled powers when $ds<2$. In the plane, bounded first moments
of $PA_2/\log P$ imply uniform integrability of its powers below one.
The two subcritical conclusions follow.

At $d>2$, $s=2/d$, use $|u^s-v^s|\le|u-v|^s$ for $u,v\ge0$
on the additive error in (10). This gives
$A_d^s=M^{-2}(1+O_d(P^{-1/2}))+O_d(P^{-1})$.
Up to height $\sqrt P/2$, the distinct directions counted in (11)
contribute $(2\log P)/(\zeta(2)P)+O(P^{-1})$ to $\mathbb E M^{-2}$,
and the rest contribute $O(P^{-1})$.

Finally for $ds>2$, any fixed height $h$ occurs as $M$ at exactly
$n_h$ multipliers for sufficiently large $P$, and $A_d\to h^{-d}$
uniformly on those multipliers. For all heights the multiplicity is
at most $n_h$. By (10) we have $A_d\ll_d M^{-d}$ in dimension
$d>2$. By (9) we have $A_2\ll M^{-2}+(\log P)/P$, where the extra
term raised to the power $s>1$ and summed over all multipliers is
$o(1)$. The convergent majorant $\sum_h n_h h^{-ds}$ gives the last
conclusion in all dimensions.

## 9. Comparison and scope

[Marklof and Strömbergsson, Theorem 2.1](https://arxiv.org/pdf/0706.4395#page=7)
use congruence spaces for lattice counts with rational shifts.
[Han and Lee, Theorem 1.2](https://arxiv.org/pdf/2507.05905#page=3)
obtain moment formulas for primitive planar lattice points subject to
a congruence. In (5) primitivity is imposed on the **two coefficients**
of the common direction, while the lattice vector they multiply may
be imprimitive.

The short relation in (9) has a precedent in
[Blomer and Michel, (1.1) and Theorem 1.1](https://arxiv.org/pdf/2305.02287#page=2)
and [Assing, Theorem 1.5](https://arxiv.org/pdf/2411.04518#page=4),
where growth of the shortest relation controls joint equidistribution
of pairs of points on a modular surface. Here both torus points lie on
the same real torus. We evaluate the mass of exact distance-ratio
equalities, including its decay and the contribution of rare
multipliers to moments. No claim of priority is needed for the proofs.

The measure arguments, the asymptotic estimates and the application
of Hecke equidistribution above are paper arguments.


## 10. A shape-independent centering for the parallel fraction

Fix $\Lambda$ and suppose that for each odd prime under consideration,
every nonzero point of order $P$ has a unique shortest representative.
This holds simultaneously for almost every $\Lambda$, by countability.
It also holds for the cubic lattice, by oddness. Write $F_\Lambda(P,a)$
for the fraction of these points giving parallel shortest
representatives. Theorem 1 and the moment corollary apply to
$F_\Lambda$ with exactly the same leading constants and, for $d>2$,
the same limit law. In fact the proof after (5) uses only (4) and
monotonicity for the count in place of $B_d$.

For $d=2$, both second terms in Section 7 use the same replacement
$\kappa_\Lambda$ of $\kappa$. Subtraction therefore gives

$$
 P\big(F_\Lambda(P,a)-\mathbb E_a F_\Lambda(P,a)\big)
      +\frac{2}{\zeta(2)}\log P
 \ \Longrightarrow\
 G_2(L)-\frac{4\gamma}{\zeta(2)}
          +\frac{4\zeta'(2)}{\zeta(2)^2}+2 .
$$

The same statement holds with $A_2$ in place of $F_\Lambda$.
In particular no integral over the torus shapes is needed for this
centering.

For the square lattice the nonzero count is
$(2\lfloor u/2\rfloor+1)^2-1$. In (13), integrating on the radial
intervals $(1/(2j+2),1/(2j)]$ gives

$$
 \kappa_{\mathbb Z^2}
  =\frac4{\zeta(2)}\sum_{j\ge1}
  \left(\frac1{2j}+\frac1{2(j+1)}-\log(1+1/j)\right)
  =\frac4{\zeta(2)}(\gamma-1/2).
$$

For example the resulting limit of
$P\mathbb E_a F_{\mathbb Z^2}-(4/\zeta(2))\log P$ is about
$-0.70817$. At $P=1000003$ the finite sum in (6), using this
square-lattice count, gives about $-0.70795$.
[Direct checks of the parallel fraction](check_atom_dimensions.py)
also compare individual multipliers against shortest representatives.
