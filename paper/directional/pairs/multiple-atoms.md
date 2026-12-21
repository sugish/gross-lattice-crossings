# Atomic mass for several multiples of one torsion point

On a random flat torus of dimension $d$, measure the squared distances
of $r$ multiples of one point of prime order $P$. Divide by the first
squared distance and keep **all** $r-1$ ratios. For fixed multipliers
the resulting distribution can have atoms. How much of the mean
atomic mass is typical of a uniformly chosen multiplier tuple?

The answer is $1$ for $d<r$, $1/r$ for $d=r$ and $0$ for $d>r$.
In the critical case we can also describe the experiment **after
observing an atom**. With limiting probability $(r-1)/r$ it comes
from one selected shortest integer relation. In the complementary
case the conditional law of the multipliers returns to the original
uniform law in total variation. The two cases have different
logarithmic scales.

This extends the [two-point calculation](atom-dimensions.md). The
proof of this decomposition is independent of Hecke equidistribution.
The model concerns Euclidean tori, with no claim about a simultaneous
limit for Gross lattices. The limit arguments are paper proofs.

## 1. The experiment and the three regimes

Fix integers $r\ge 2$ and $d\ge 1$. Throughout, $P$ tends to infinity
through odd primes. Logarithms without a base are natural.
Take $a=(1,a_2,\ldots,a_r)$ with the last $r-1$
entries independent and uniform in $\mathbb F_P^\times$. Repetitions
and opposite signs are allowed. Independently draw a lattice $\Lambda$
of covolume one in $\mathbb R^d$ with Haar probability and then a point
$Q$ uniformly among the $P^d-1$ points of order $P$ in
$\mathbb R^d/\Lambda$. Use Euclidean distance to the origin and set

$$
 D_i=\operatorname{dist}(a_iQ,0)^2,\qquad
 R=(D_i/D_1)_{i=2}^r,\qquad
 A=A_{d,r}(P,a)=\sum_{z:\Pr(R=z\mid a)>0}\Pr(R=z\mid a).
$$

In defining $A$ we average over both $\Lambda$ and $Q$. At a fixed
lattice the law over $Q$ alone is discrete. For $r>2$ retaining only
the ratio of the largest and smallest distances would change the
problem, since the two extreme lifts could be parallel while other
lifts are not.

Use the notation

$$
 \alpha=\frac{r-1}{r},\qquad F=P^\alpha,\qquad
 L=F^r=P^{r-1},\qquad c_r=\frac{2^{r-1}}{\zeta(r)}.
$$

The number of multiplier tuples is $n=(P-1)^{r-1}$, so $n/L=1+O_r(P^{-1})$.
Let $V_\Lambda$ be the closed Voronoi cell about zero and put

$$
 B_d(u)=\mathbb E_\Lambda
 \#\big((\Lambda\setminus\{0\})\cap uV_\Lambda\big).
$$

Call $b\in\mathbb Z^r$ a label if $b_1>0$, all entries are nonzero
and their greatest common divisor is $1$. Write $h(b)=\|b\|_\infty$.
Define the positive finite constants in the indicated ranges by

$$
 K_{d,r}=r c_r\int_0^{1/2} x^{r-1} B_d(1/x)\,dx \quad(d<r),
 \qquad
 C_{d,r}=\sum_{b\ \mathrm{label}}h(b)^{-d}\quad(d>r).
$$

**Theorem 1.** With expectation and probability over the multipliers,

$$
 \mathbb E_a A\sim
 \begin{cases}
 K_{d,r}P^{1-d}&d<r,\\
 r c_r(\log P)/L&d=r,\\
 C_{d,r}/L&d>r,
 \end{cases}
 \qquad
 \frac A{\mathbb E_a A}\ \xrightarrow{\Pr}
 \begin{cases}
 1&d<r,\\
 1/r&d=r,\\
 0&d>r .
 \end{cases} \tag{1}
$$

For $d<r$ the convergence also holds in $L^1$. For $d>r$ the variables
$F^d A$ are tight and bounded below by $1-o(1)$ uniformly in $a$.
When $d=1$, $A=1$ exactly. The case $r=1$ is excluded because the
empty ratio vector would always have mass one.

To state the critical refinement define the relation lattice

$$
 \mathcal L_a=\{b\in\mathbb Z^r:b_i\equiv a_i b_1\pmod P
                         \text{ for every }i\}.
$$

For each $a$ choose one shortest nonzero vector in the sup norm, by
taking the lexicographically first with positive first entry among
ties. Write it as $v(a)$, and put $M=h(v(a))$. It is a label and
$M<P/2$, as verified in Section 3. Set $w_d(h)=B_d(P/h)/(P^d-1)$.

**Theorem 2 (critical decomposition).** For $d=r$,

$$
 \mathbb E_a\left|L\big(A-w_r(M)\big)-c_r\log P\right|=O_r(1),
 \qquad
 L\mathbb E_a w_r(M)=(r-1)c_r\log P+O_r(1). \tag{2}
$$

Let $\mathcal E$ be the event that $R$ hits an atom of its law for
the sampled $a$. On $\mathcal E$ there is almost surely a unique
observed label $b\in\mathcal L_a$ of height below $P/2$
with $R=((b_i/b_1)^2)_{i=2}^r$. Let $S$ denote
the event $b=v(a)$ within $\mathcal E$. Then

$$
 \Pr(S\mid\mathcal E)=\alpha+O_r(1/\log P),\qquad
 d_{\mathrm{TV}}\big(\mathcal L(a\mid\mathcal E,S^c),
                        \operatorname{Unif}(a)\big)=O_r(1/\log P).
 \tag{3}
$$

Here $\mathcal L(\cdot)$ denotes probability law. Conditional on
$\mathcal E,S$, the share $w_r(M)/A$ tends to $1$ in probability.
Conditional only on $\mathcal E$, we have the joint limit

$$
 \left(\log_P h(b),\ \frac{b}{h(b)},\ \mathbf1_S,
                     \log_P(1/A)\right)
 \quad\Longrightarrow\quad
 \left(U,\ \Theta,\ \mathbf1_{\{U<\alpha\}},
                      \min(rU,r-1)\right). \tag{4}
$$

Here $U$ is uniform on $[0,1]$ and independent of $\Theta$, which has
the cone probability on the sup sphere with positive first coordinate. Explicitly, draw
$X$ uniformly from $(0,1]\times[-1,1]^{r-1}$ and take
$\Theta=X/\|X\|_\infty$. Thus the last coordinate in (4) has density
$1/r$ on $(0,r-1)$ and a point mass $1/r$ at $r-1$.
The weight in (3) comes from the observed label under the joint
experiment. Choosing $a$ uniformly and then forcing an atom
separately at each $a$ would give a different sampling law.

## 2. Exact accounting of atoms

For fixed $a$, let $\mathcal D_a$ consist of the labels in
$\mathcal L_a$ with $h(b)<P/2$. The atomic part of the law is exactly

$$
 \sum_{b\in\mathcal D_a} w_d(h(b))\,
           \delta_{((b_i/b_1)^2)_{i=2}^r}. \tag{5}
$$

In particular the masses in this sum add to $A$.

**Proof.** Let $x_i/P$ be a shortest lift of $a_i Q$, with
$x_i\in\Lambda\cap PV_\Lambda$. Almost surely they are unique.
In a lattice basis two distinct lifts of the same nonzero residue
cannot be negatives since $P$ is odd. Equality of their squared
lengths therefore gives a nonzero linear equation on the Gram
matrix. Its zero set is null for Haar shape measure. Indeed the
positive definite cone has smooth local volume, and by homogeneity
the same nullity holds on its determinant-one slice with the
smooth invariant measure. There are only countably many candidate
pairs in coordinates.

If the $x_i$ are not collinear, some $x_i$ is independent of $x_1$.
For each prescribed ratio $t$, the equation
$\|x_i\|^2=t\|x_1\|^2$ is again a nonzero linear equation on the Gram
matrix for these fixed coordinates. Thus this case contributes no
point mass. This does not rule out mass on lower-dimensional sets.
For $d=1$ the noncollinear case is empty.

For collinear lifts there is a unique writing $x_i=b_i w$ with a
label $b$ and $0\ne w\in\Lambda$. To see this, express all the
$x_i$ in a generator of the rank-one lattice on their line, choose
its sign using $x_1$, and absorb the common divisor of the
coefficients into $w$. In particular **$w$ need not be primitive**.
Reducing modulo $P\Lambda$ now gives $b\in\mathcal L_a$ because
$w$ is nonzero modulo $P\Lambda$. Shifting $b_iw$ by $\pm Pw$
shows $|b_i|<P/2$. By convexity and central symmetry,
$x_i\in PV_\Lambda$ for all $i$ exactly when
$w\in(P/h(b))V_\Lambda$.

Conversely any nonzero $w$ in that dilate gives such lifts.
Indeed $PV_\Lambda$ contains no nonzero point of $P\Lambda$,
so $Q=b_1w/P\bmod\Lambda$ has order $P$. Uniqueness of shortest
lifts and of the factorization prevents double counting. Moreover
the ratios recover the absolute entries of $b$ by taking square
roots and clearing denominators primitively. Knowing $b_1>0$,
the congruences and the strict cutoff $P/2$ then determine every
signed entry. Averaging over $\Lambda$ proves (5).

For $u\ge1$ the Voronoi cells centered at $\Lambda\cap uV_\Lambda$
cover $(u-1)V_\Lambda$ and lie in $(u+1)V_\Lambda$. They tile up
to null boundaries, so

$$
 (u-1)^d\le\#(\Lambda\cap uV_\Lambda)\le(u+1)^d.
$$

The count excluding the origin vanishes for $u<2$, since a lattice
vector cuts its own ray at its midpoint or earlier. For $u\ge2$
it is positive since a shortest nonzero lattice vector has its
midpoint in $V_\Lambda$. Thus $B_d$ is monotone and, uniformly for
$1\le h<P/2$,

$$
 B_d(u)=u^d+O_d(u^{d-1})\quad(u\ge1),\qquad
 w_d(h)=h^{-d}+O_d(P^{-1}h^{1-d}). \tag{6}
$$

The same estimates hold before averaging the counts over shapes.

## 3. Counting primitive directions

The homomorphism $b\mapsto(b_i-a_i b_1)_{i=2}^r\bmod P$ is onto,
so $\mathcal L_a$ has covolume $L$. Its minimum $M$ satisfies both

$$
 M\le(P-1)/2,\qquad M\le F.
$$

For the first inequality take $b_1=1$ and center the other residues.
For the second, the integer points of $[0,\lfloor F\rfloor]^r$
outnumber the $L$ images. Subtract two with the same image. Every
nonzero lattice vector of height less than $P$ has all entries
nonzero. Any common divisor of its coordinates is prime to $P$
and can be divided out within $\mathcal L_a$. Thus at these heights
primitivity in $\mathcal L_a$ is precisely ordinary coprimality.
This also proves the assertions about $v(a)$.

Write $\Gamma=F^{-1}\mathcal L_a$ and $\lambda=M/F\le1$ for its
minimum. This auxiliary unimodular lattice has dimension $r$ even
when the torus has dimension $d$. For $0<x\le1$ a union bound gives

$$
 \Pr_a(\lambda\le x)\ll_r x^r,\qquad
 \mathbb E_a\log(1/\lambda)\ll_r1. \tag{7}
$$

Indeed there are $O_r((xF)^r)$ possible nonzero vectors when
$xF\ge1$ and none when $xF<1$. Each eligible vector fixes $a$
uniquely. Integrate the first bound with $x=e^{-t}$ for the second.

For any unimodular $\Gamma$ with sup minimum $\lambda\le1$, let
$N_\Gamma(T)$ count its nonzero primitive vectors of sup norm
at most $T$ modulo overall sign. For $T\ge1$ we will use

$$
 N_\Gamma(T)=c_r T^r+
 O_r\left(\lambda^{1-2r}T^{r-1}\log(2T/\lambda)\right).
 \tag{8}
$$

Here is a proof keeping track of the dependence on $\lambda$.
The Euclidean covering radius is $O_r(\lambda^{1-r})$. Indeed,
on the volume-one torus a minimizing segment from zero to a
farthest point has each subsegment minimizing. Along it take
points spaced $\lambda$ apart. Their radius-$\lambda/3$ balls are
embedded and disjoint since the Euclidean minimum is at least
$\lambda$. Their total volume is at most one, giving the bound.

Write $\rho\ge1$ for the larger of this radius and $1$. At $t\ge\rho$,
tiling with the Euclidean Voronoi cells compares the total lattice
count in the sup cube of radius $t$ to volumes of cubes of radii
$t\pm\rho$. After deleting zero the error from $(2t)^r$ is
$O_r(\rho t^{r-1})$. For $\lambda\le t<\rho$, packing sup cubes
of radius $\lambda/2$ gives an upper bound $O_r((t/\lambda)^r)$.
The error throughout $t\ge\lambda$ is thus
$O_r(\lambda^{1-2r}t^{r-1})$. Apply Möbius inversion with divisors
$m\le T/\lambda$ to the nonzero count at radius $T/m$ and halve for
signs. The error sum introduces at most a factor $\ll\log(2T/\lambda)$.
Extending the main series $\sum_m\mu(m)/m^r$ to infinity costs
$O_r(T\lambda^{r-1})$, proving (8).

For ordinary labels the corresponding count is

$$
 N_0(T)=\#\{b\text{ label}:h(b)\le T\}
        =c_r T^r+O_r(T^{r-1}\log(2T))\quad(T\ge1). \tag{9}
$$

Indeed take $\Gamma=\mathbb Z^r$ in (8) and remove all coordinate
hyperplanes, costing $O_r(T^{r-1})$.

## 4. Proof of Theorem 1

**The mean.** Each label with $h<P/2$ occurs in exactly one
$\mathcal D_a$, whence

$$
 n\mathbb E_a A=\sum_{h(b)<P/2,\ b\ \mathrm{label}} w_d(h(b)).
 \tag{10}
$$

For $d>r$ the number of labels at height $h$ is $O_r(h^{r-1})$
by the cube shell count, so (6) gives convergence of (10) to
$C_{d,r}$ by domination. For $d=r$ the total error in replacing
$w_r(h)$ by $h^{-r}$ is $O_r(1)$. Partial summation in (9) gives

$$
 \sum_{h(b)\le T,\ b\ \mathrm{label}} h(b)^{-r}
     =r c_r\log T+O_r(1). \tag{11}
$$

This yields $L\mathbb E_a A=r c_r\log P+O_r(1)$.
For $d<r$ one must keep the exact weight at heights proportional
to $P$. In fact

$$
 P^{-r}\sum_{h(b)<P/2,\ b\ \mathrm{label}} B_d(P/h(b))
   \ \longrightarrow\ K_{d,r}. \tag{12}
$$

On $\delta\le h/P<1/2$, approximate the monotone function
$x\mapsto B_d(1/x)$ by upper and lower step functions and apply
(9) on each interval. The limiting radial measure has density
$r c_r x^{r-1}$, so fixed interval endpoints have zero mass.
On $h/P<\delta$, (6) and the shell bound give a contribution
$O_{d,r}(\delta^{r-d})$ to (12), and the same bound for the
corresponding integral. This proves (12) and the remaining mean
formula using $w_d(h)=B_d(P/h)/(P^d-1)$.

**Typical multipliers.** Put $J=P/F=P^{1/r}$. By Section 3, the
labels for $a$ correspond exactly to primitive sign classes
$z\in\Gamma$ with $t=\|z\|_\infty<J/2$, via $b=\pm Fz$.
There is no boundary vector at $J/2$ because $P$ is odd.
First restrict to $\lambda\ge\epsilon>0$, with a uniformly small
exceptional probability as $\epsilon\downarrow0$ by (7).

When $d<r$ the argument of (12), with (8) and spatial scale $J$,
gives uniformly on this set

$$
 (1-P^{-d})P^{d-1}A
  =J^{-r}\sum_{t<J/2}^{\pm} B_d(J/t)
  =K_{d,r}+o_{\epsilon,d,r}(1).
$$

The sum is over the indicated primitive sign classes. For the
small-radius truncation use $N_\Gamma(u)\ll_{\epsilon,r}u^r$
for every $u>0$ by packing and sum dyadically below $\delta J$.
Letting $\epsilon\downarrow0$ gives convergence in probability.
The normalized variables are nonnegative with mean tending to
the same constant, which also gives $L^1$ convergence by taking
the minimum with that constant.

When $d=r$, (6) gives
$Lw_r(Ft)=t^{-r}+O_r(J^{-1}t^{1-r})$. The errors sum to
$O_{\epsilon,r}(1)$ by packing on dyadic intervals. Partial
summation of (8) gives
$LA=r c_r\log J+O_{\epsilon,r}(1)=c_r\log P+O_{\epsilon,r}(1)$.
This proves the middle case of (1).

Finally for $d>r$, on the same set,
$F^d A\ll_d\sum_{t<J/2}^{\pm} t^{-d}\ll_{\epsilon,d,r}1$
by packing. For every $a$ the single term $F^d w_d(M)$ is at least
$1-O_d(J^{-1})$ by (6) and $M\le F$. This proves tightness and
the claimed lower bound. Since $L/F^d=F^{r-d}\to0$, the last
case of (1) follows.

## 5. The shortest label and the rest at criticality

Assume $d=r$ for the remainder of the proof. In particular $r\ge2$.
It suffices to consider $P$ large enough that $F<P/2$.

**Two different labels.** For $1\le H,K<P/2$, the number of ordered
pairs of distinct labels $b,c$ having the same multiplier tuple
and satisfying $h(b)\le H,\ h(c)\le K$ is

$$
 \ll_r (HK)^r/L. \tag{13}
$$

Indeed the columns $b,c$ are linearly independent over $\mathbb R$
by primitivity and the sign convention. Modulo $P$ the second is a
unique nonzero scalar multiple $\xi$ of the first. All $r$ rows
$(b_i,c_i)$ belong to

$$
 \{(x,y)\in\mathbb Z^2:y\equiv \xi x\pmod P\}
                 \cap([-H,H]\times[-K,K]).
$$

If this set does not span the plane it contributes nothing.
Otherwise it contains $O(HK/P)$ points, **including** any
imprimitive rows. To see this, rescale the two coordinates by
$1/H,1/K$. The rescaled lattice has covolume $P/(HK)$ and
contains two independent vectors in the unit sup cube. Rounding
real coefficients in those vectors gives Euclidean covering radius
at most $\sqrt2$, even if the vectors generate a proper sublattice.
Voronoi cells centered in the unit cube then lie in a fixed bounded
box. Comparing volumes proves the count. Allowing every choice
of the $r$ rows and summing over $\xi$ proves (13).
The full-rank rectangle estimate is classical, see
[Bourgain and Garaev, Section 4, (2)](https://www.impan.pl/shop/en/publication/transaction/download/product/83636#page=6)
and the [proof of Lemma 2 of Cilleruelo and Garaev](https://arxiv.org/pdf/1404.5070#page=6).
The row pairs themselves need not have coprime coordinates here.

Let $T_a$ be the contribution to $A$ from $h\le F$ after removing
$v(a)$. Each remaining label $b$ in a shell $H/2<h\le H$ is paired
with the different label $v(a)$ of height at most $H$, even in a
tie. By (6) and (13), the total weight on this shell over all $a$ is
$O_r(H^r/L)$. Summing over $H=F,F/2,\ldots$ down to $H\ge1$ gives

$$
 \sum_a T_a=O_r(1). \tag{14}
$$

By (6) and (11) the full sum over $h\le F$ is
$r c_r\log F+O_r(1)$. Subtracting (14) proves the second part of (2).

**A bound uniform in the lattice shape.** Write $U_a$ for the
contribution from $F<h<P/2$. The mean already gives
$\mathbb E_a L U_a=c_r\log P+O_r(1)$. We claim the pointwise bound

$$
 L U_a\ \ge\ c_r\log P-O_r\big(1+\log(1/\lambda)\big). \tag{15}
$$

To prove it, set $T_0=\lambda^{-2r}$. For $t\ge T_0$, (8) gives
$N_\Gamma(t)\ll_r t^r$, since the relative error is bounded by a
constant times
$\lambda^{1-2r}t^{-1}\log(2t/\lambda)$.
On $T_0<t<J/2$ replace the weights $Lw_r(Ft)$ by $t^{-r}$
at total cost $O_r(1)$, summing $O_r(J^{-1}t^{1-r})$ on dyadic
intervals. If the interval is nonempty, partial summation of (8)
gives

$$
 \sum_{T_0<t<J/2}^{\pm}t^{-r}
   =r c_r\log\big(J/(2T_0)\big)+O_r(1).
$$

The endpoint errors and integrated error are bounded by a constant
times
$\lambda^{1-2r}T_0^{-1}(1+\log(2T_0/\lambda))=O_r(1)$.
Dropping the nonnegative contributions at $1<t\le T_0$ proves
(15). If $J/2\le T_0$, the same lower bound follows from $U_a\ge0$.

By (7) the expected negative part of $LU_a-c_r\log P$ is bounded.
Its signed expectation is bounded as well, so the positive part
has bounded expectation. Since $A-w_r(M)=U_a+T_a$, (14) yields
the first part of (2). The uniform estimate matters here because
convergence in probability alone would miss the contribution of
rare multiplier tuples.

## 6. Sampling after an atom has been observed

Write $W_a=w_r(M)$ and $V_a=A-W_a$. Conditional on $\mathcal E$,
a labelled outcome $(a,b)$ has probability
$w_r(h(b))/\sum_{a'} A(P,a')$, with $A(P,a')=A_{r,r}(P,a')$.
Consequently $\Pr(S\mid\mathcal E)=\mathbb E_a W_a/\mathbb E_a A$.
Conditional on $\mathcal E,S^c$, the density of $a$ relative to
the uniform law is $V_a/\mathbb E_a V_a$. Thus (2) gives (3),
since the total variation distance is

$$
 \frac{\mathbb E_a|LV_a-\mathbb E_a LV_a|}
      {2\mathbb E_a LV_a}\ll_r\frac1{\log P}.
$$

For the shortest case, the conditional density is
$W_a/\mathbb E_a W_a$. Hence

$$
 \mathbb E[1-W_a/A\mid\mathcal E,S]
 \le \frac{\mathbb E_a\min(LW_a,LV_a)}{\mathbb E_a LW_a}
 \ll_r \frac{1+\log\log P}{\log P}. \tag{16}
$$

Indeed replacing $LV_a$ inside the minimum by $c_r\log P$ costs
$O_r(1)$ in expectation by (2). The remaining expectation is
$O_r(1+\log\log P)$ because $LW_a\ll_r\lambda^{-r}$ and
$\Pr_a(\lambda^{-r}>t)\ll_r 1/t$ for $t\ge1$ by (7).
This proves the share assertion. The reciprocal $A/W_a$ also tends
to one in conditional probability, although its conditional mean
tends to $r/(r-1)$ by (2).

**Height and direction.** Under $\mathcal E$ each label with
$h<P/2$ occurs exactly once in the sum before normalization. Its
weight can be replaced by $h^{-r}$ at total cost $O_r(1)$ by
(6). Thus the normalized distributions before and after replacement
are within $O_r(1/\log P)$ in total variation. For every continuity
set $E$ of the cone probability $\nu$ in (4),

$$
 \#\{b\text{ label}:h(b)\le T,\ b/h(b)\in E\}
       =c_r\nu(E)T^r+o(T^r).
$$

To verify this, count integer points in the corresponding sector
of the half cube by Riemann sums. Its volume is $2^{r-1}\nu(E)$,
and the boundary is null by the continuity-set assumption.
Removing the coordinate hyperplanes has lower order. Apply
Möbius inversion, bounding the normalized contribution of divisors
$m>D$ by $O_r(\sum_{m>D}m^{-r})$ before letting $D$ grow.
Partial summation up to $P^u$ for $0<u<1$, followed by division by
$r c_r\log P+O_r(1)$, gives the limit $u\nu(E)$. This proves the
joint limit of the first two coordinates in (4).

As $M\le F$, (14) implies that $S$ and $\{h(b)\le F\}$ differ on
a set of conditional probability $O_r(1/\log P)$. The limiting
height exponent has no mass at $\alpha$, giving the third coordinate.
On $S$, (6) gives $W_a=M^{-r}(1+O_r(J^{-1}))$ and (16) yields
$\log_P(1/A)-r\log_P h(b)\to0$ in conditional probability.
On $S^c$, (3) and the typical estimate of Section 4 give
$LA/\log P\to c_r$ in conditional probability, hence
$\log_P(1/A)\to r-1$. This proves (4).

**Two further consequences.** First, conditioning on $\mathcal E$
changes the joint law of $(\Lambda,b)$ by $O_r(1/\log P)$ in total
variation from the product of Haar measure and the conditional
label law. Indeed the replacement by $h^{-r}$ above has the same
$O_r(1)$ total error uniformly before averaging over $\Lambda$,
by the Voronoi estimate. Normalize and use the triangle inequality
also on the label marginal.

Second, for any $x\ge1$,

$$
 \Pr\left(\max_i D_i/\min_i D_i\le x\mid\mathcal E\right)
       \ \longrightarrow\ (1-x^{-1/2})^{r-1}. \tag{17}
$$

The absolute coordinates of $X$ in Theorem 2 are independent uniforms
on $[0,1]$. Given their maximum and its almost surely unique position,
the other coordinates are independent uniforms between zero and the
maximum. The boundary of the event in (17) has zero limiting measure.
The conditioning is still on an atom of the **full** ratio vector.

## 7. Additional distributional limits using Hecke equidistribution

For $d\ge r$ set

$$
 W_{d,r,P}=F^d A-\mathbf1_{\{d=r\}}c_r\log P .
$$

Theorems 1 and 2 do not require the external result in this section.
We use it to give a limiting law for $W_{d,r,P}$ and, in Section 9,
the constants in moments of relatively low order when $d>r$.

**Theorem 3.** Let $\Gamma_\infty$ have Haar probability on the space
of covolume-one lattices in $\mathbb R^r$. Then
$W_{d,r,P}\Longrightarrow Z_{d,r}(\Gamma_\infty)$, where primitive
vectors modulo sign in the lattice argument are indexed by
$t=\|z\|_\infty$, and

$$
 \begin{aligned}
 Z_{d,r}(\Gamma)&=\sum_z^\pm t^{-d} &&(d>r),\\
 G_r(\Gamma)&=\lim_{T\to\infty}
 \left(\sum_{t\le T}^\pm t^{-r}-r c_r\log T\right),\\
 Z_{r,r}(\Gamma)&=G_r(\Gamma)-r c_r\log 2+\kappa_r,\\
 \kappa_r&=r c_r\int_0^{1/2}x^{r-1}
                    \left(B_r(1/x)-x^{-r}\right)\,dx .
 \end{aligned} \tag{18}
$$

**External input.** We use
[Eskin and Oh, Theorem 1.2](https://arxiv.org/pdf/math/0409507#page=2)
at the identity coset for the connected noncompact $\mathbb Q$-simple
group $\mathrm{SL}_r(\mathbb R)$ and its arithmetic subgroup
$\mathrm{SL}_r(\mathbb Z)$. Use row lattices. The matrix

$$
 F^{-1}\operatorname{diag}(1,P,\ldots,P)
$$

has determinant one and commensurates the arithmetic subgroup,
since conjugation is by a rational diagonal matrix. Its Hecke orbit
consists of the rescaled inverse images of all lines in
$\mathbb F_P^r$. Indeed the unscaled lattice for the first coordinate
line has that diagonal basis, and the right action of
$\mathrm{SL}_r(\mathbb Z)$ is transitive on the lines modulo $P$
by the elementary generators of $\mathrm{SL}_r(\mathbb F_P)$.
Different lines have different inverse images. The degree is
$(P^r-1)/(P-1)\to\infty$. The sample of $\Gamma=F^{-1}\mathcal L_a$
omits only the lines meeting a coordinate hyperplane nontrivially,
a proportion $O_r(P^{-1})$. Thus $\Gamma\Longrightarrow\Gamma_\infty$
against bounded continuous tests.

**Passage to (18).** On compact sets of lattices the minimum is
bounded away from zero. The counting proof of (8) applies throughout,
replacing $\lambda$ by any common lower bound in $(0,1]$.
For $d>r$, packing gives locally uniform convergence of the series,
with tail $O(T^{r-d})$. It is continuous by using continuous cutoffs.
By (6), the errors on replacing $F^d w_d(Ft)$ by $t^{-d}$ for
$t<J/2$ total $O(J^{-1}\log(2J))$ there by dyadic summation.

For $d=r$, partial summation in (8) gives existence of $G_r$ with
error $O(\log(2T)/T)$ locally uniformly. At any given lattice choose
cutoffs tending to infinity away from its vector lengths. The
corresponding finite sums are continuous there in local lattice
bases. The locally uniform error then gives continuity of $G_r$.
With $g(x)=B_r(1/x)-x^{-r}$ for $0<x<1/2$, the exact identity is

$$
 (1-P^{-r})LA=\sum_{t<J/2}^\pm t^{-r}
                  +J^{-r}\sum_{t<J/2}^\pm g(t/J).
$$

Here $|g(x)|\ll_r x^{1-r}$ by (6). The second term tends to
$\kappa_r$ uniformly on compact sets, by the step-function argument
of (12) away from zero and a dyadic bound $O(\delta)$ below
$t/J=\delta$. Subtracting $c_r\log P=r c_r\log J$ yields (18).
In each case compact uniform approximation and tightness justify
passage to the distributional limit. No unbounded moment is
transferred by the equidistribution theorem alone.

## 8. Upper tails and a second short relation

For $d\ge r$ the following moving-threshold estimate is elementary.

$$
 \Pr_a(W_{d,r,P}>u)\sim c_r u^{-r/d}
 \qquad\big(u\to\infty,\quad u=o(F^d)\big). \tag{19}
$$

Consequently $\Pr(Z_{d,r}>u)\sim c_r u^{-r/d}$ as $u\to\infty$.

**Proof.** For $x\to\infty$ and $x=o(F)$, (9) counts the labels up to
height $x$, and (13) bounds the excess over the number of represented
multiplier tuples by $O_r(x^{2r}/L)$. Thus

$$
 \Pr_a(M\le x)\sim c_r(x/F)^r . \tag{20}
$$

Let $\eta\ge\lambda$ be the second successive minimum of $\Gamma$
in the sup norm. The event $\eta\le x/F$ requires two independent
labels of height at most $x$ after division by their contents, so
its probability is $O_r((x/F)^{2r})$ by (13).

We record how $\eta$ controls all terms apart from the selected
shortest one. In the sup cube of radius $T$ let the vectors of
$\Gamma$ span dimension $j\ge2$. Project orthogonally away from
$v(a)/F$. Different projections are separated in Euclidean norm
by at least $\eta/2$. Indeed, subtract an integer multiple of
$v(a)/F$ from the difference to make its parallel component have
sup norm at most $\lambda/2$. The resulting vector is independent
of $v(a)/F$, so its sup norm is at least $\eta$. Packing the
projections in dimension $j-1$ and then the points in each fibre
bounds the count by

$$
 \#\{z\in\Gamma:\|z\|_\infty\le T\}\ll_r (T/\eta)^{j-1}T/\lambda .
$$

If $j=1$ there is no other primitive sign class. For $j=r$ we can
also use $O_r(T^r)$ by rounding in $r$ independent vectors of
height at most $T$ and comparing Voronoi volumes as in (13).

Consider shells $T/2<t\le T$ after removing $v(a)/F$ up to sign.
For $2\le j<d$ the contribution to $F^d A$ is
$O_{d,r}(T^{j-d}/(\lambda\eta^{j-1}))$ by (6).
Summing geometrically for $T\ge\eta$ gives
$O_{d,r}(1/(\lambda\eta^{d-1}))$. This covers all shells for $d>r$.
For $d=r$ use it only up to $T_0=\lambda^{-2r}$ and use $O_r(1)$
per full-rank shell there. There are $O_r(1+\log(1/\lambda))$
such shells. The sum above $T_0$ is
$c_r\log P+O_r(1+\log(1/\lambda))$ by the calculation of (15),
including when $T_0\ge J/2$. Hence

$$
 W_{d,r,P}=\lambda^{-d}(1+O_d(J^{-1}))
 +O_{d,r}\left(\frac1{\lambda\eta^{d-1}}+
       \mathbf1_{\{d=r\}}(1+\log(1/\lambda))\right).
$$

For a lower bound the term $1/(\lambda\eta^{d-1})$ can be omitted
since the other low shells have nonnegative weights.

Take $x=Fu^{-1/d}$. For fixed $0<\delta<1$, $M\le(1-\delta)x$
implies $W_{d,r,P}>u$ for large $P$ and $u$, since
$1+\log(1/\lambda)=o(\lambda^{-d})$ as $\lambda\to0$.
If $M>(1+\delta)x$ and $\eta>Kx/F$, the displayed upper estimate
is less than $u$ for a sufficiently large fixed $K=K(d,r,\delta)$.
The exceptional probability $\Pr(\eta\le Kx/F)$ is
$O_{r,K}(u^{-2r/d})$. Apply (20) at the two thresholds and let
$\delta\downarrow0$. This proves (19). For the limiting tail choose,
at each of a sequence of continuity points tending to infinity,
a prime large enough to approximate the limiting probability to
$o(u^{-r/d})$ by Theorem 3 while keeping $u=o(F^d)$. Monotonicity
extends the conclusion to all thresholds.

### How much does observing an atom change the multiplier law?

Let $\Delta$ be the total variation distance between the law of $a$
given $\mathcal E$ and the uniform law. The conditional density is
$A/\mathbb E_a A$. Hence

$$
 \Delta=\mathbb E_a(1-A/\mathbb E_a A)_+
  \quad\longrightarrow\quad
 \begin{cases}
 0&d<r,\\
 (r-1)/r&d=r,\\
 1&d>r
 \end{cases}
$$

by (1) and boundedness of the positive part on nonnegative arguments.
The two nonzero limits admit the following refinements.

For $d=r$ let $\Delta_S$ denote the corresponding distance conditional
on $\mathcal E,S$. Then

$$
 \begin{aligned}
 \Delta&=\frac{r-1}{r}-\frac{\log\log P}{r\log P}
                         +O_r(1/\log P),\\
 \Delta_S&=1-\frac{\log\log P}{(r-1)\log P}
                         +O_r(1/\log P).
 \end{aligned}
$$

In fact for every $1\le B\le L$ the selected weight satisfies

$$
 \mathbb E_a\min(LW_a,B)=c_r\log B+O_r(1).
$$

By (6) we can replace $LW_a$ by $\lambda^{-r}$ at average cost
$O_r((\log P)/J)$, since (7) and $\lambda^{-r}\le L$ give
$\mathbb E_a\lambda^{-r}\ll_r\log P$. Put $x=F B^{-1/r}$. The
clipped expectation on $M\le x$ costs $O_r(1)$ by (7).
On $x<M\le F$ there is no clipping. Adding the contributions of
all unselected labels in $x<h\le F$ costs $O_r(1)$ by (14) and
$w_r(h)\asymp_r h^{-r}$ there. By (11) the resulting expectation
is $(L/n)r c_r\log(F/x)+O_r(1)$, as required.

Now $1-\Delta_S$ equals this clipped expectation at $B=L\mathbb E_a W_a$
divided by $B$. For $1-\Delta$ use
$\mathbb E_a\min(LW_a+LV_a,L\mathbb E_a A)/(L\mathbb E_a A)$.
Replacing $LV_a$ inside the minimum by $c_r\log P$ costs $O_r(1)$
in the numerator by (2). Subtract that constant from both arguments
of the minimum, use the clipping formula, and then add it back.
This proves both expansions.

For $d>r$ we have

$$
 1-\Delta\sim\frac{d c_r}{d-r} C_{d,r}^{-r/d}L^{r/d-1}.
$$

Indeed let $y=F^d\mathbb E_a A\sim C_{d,r}F^{d-r}$.
Then $1-\Delta=\int_0^1\Pr_a(F^d A>uy)\,du$.
After multiplication by $y^{r/d}$ the integrand converges to
$c_r u^{-r/d}$ for $u>0$ by (19). It is dominated by
$O_{d,r}(u^{-r/d})$ by (7) and $A\ll_{d,r}M^{-d}$ from packing on
shells. Integration gives the claim.

## 9. Moments on both sides of the transition

Assume $d\ge2$ and extend $C_{\sigma,r}$ in Section 1 to real
$\sigma>r$ by the same series. Put

$$
 q_*=\max\left\{\frac rd,\frac{r-1}{d-1}\right\}.
$$

For every fixed real $q<q_*$,

$$
 \mathbb E_a A^q\sim
 \begin{cases}
 (K_{d,r}P^{1-d})^q & d<r,\\
 (c_r\log P/L)^q & d=r,\\
 F^{-dq}\mathbb E Z_{d,r}^q & d>r .
 \end{cases} \tag{21}
$$

For every fixed $q>q_*$,

$$
 \sum_a A^q\ \longrightarrow\ C_{dq,r}. \tag{22}
$$

In the transition window $q_P=q_*+s/\log P$ for fixed real $s$,

$$
 \begin{aligned}
 \sum_a A^{q_P}
    &\longrightarrow C_{dq_*,r}+K_{d,r}^{q_*}e^{-(d-1)s}
       &&(d<r),\\
 \frac1{\log P}\sum_a A^{q_P}
    &\longrightarrow c_r\left(r\int_0^\alpha e^{-rsx}\,dx
                         +e^{-(r-1)s}\right)
       &&(d=r),\\
 \frac1{\log P}\sum_a A^{q_P}
    &\longrightarrow r c_r\int_0^\alpha e^{-dsx}\,dx
       &&(d>r).
 \end{aligned} \tag{23}
$$

Only the last case of (21) uses the Hecke input.
All sums in (22) and (23) are **unnormalized**, with $n$ terms.

**Fixed short labels.** Distinct labels $b,c$ for the same tuple
satisfy $2h(b)h(c)\ge P$. Indeed a nonzero two-row minor exists
by independence and is divisible by $P$. For each fixed height $h$
and all sufficiently large $P$, every label of this height therefore
gives its own tuple with $M=h$. Every other label there has height
at least $P/(2h)$. There are at most $(P-1)/2$ labels at any tuple
because $b_1$ determines all centered coordinates. By (6) the
other labels at such a tuple contribute $O_{d,h}(P^{1-d})$, so
$A\to h^{-d}$ uniformly for fixed $h$.

**The case $d>r$.** Packing on shells starting at $M$ gives
$A\ll_{d,r} M^{-d}$. Thus the multiplicity bound (9), or the
individual shell bound $O_r(h^{r-1})$ for $M=h$, gives (22)
by domination. Equation (7) gives uniform integrability of
$(F^d A)^q$ for $0<q<r/d$. For $q<0$ use the lower bound in
Theorem 1. Theorem 3 now gives (21), with $q=0$ immediate.

For (23), $0<q_P<1$ eventually. The part $A_{>F}$ of $A$ above
height $F$ satisfies

$$
 \sum_a A_{>F}^{q_P}\le
 n^{1-q_P}\left(\sum_a A_{>F}\right)^{q_P}
 \ll_{d,r,s} F^{r-dq_P}=O_{d,r,s}(1)
$$

by the ordinary shell bound on labels. By subadditivity, deleting
this part changes the sum by $O_{d,r,s}(1)$. Up to height $F$,
the error in taking the powers of the weights separately in
each tuple is bounded by the sum of the powered weights except
the selected shortest one. Since $w_d(h)^{q_P}\ll_{d,r,s}h^{-r}$
here, (13) gives a total error $O_{d,r,s}(1)$ exactly as in (14).
Finally (6) allows replacement of the powered weights by
$h^{-r}\exp(-ds\log_P h)$ with relative error $O_{d,r,s}(1/J)$.
Partial summation in (11) gives the last limit of (23).

**The case $d=r$.** For $0<q<1$ use uniform integrability of
$(LA/\log P)^q$ from the bounded first moments of $LA/\log P$.
For $q<0$, (15) gives $LA\ge(c_r/2)\log P$ on
$\lambda\ge P^{-\delta}$ if $\delta>0$ is small enough and $P$
large. The complementary probability is $O_r(P^{-r\delta})$
by (7), and $LA\gg_r1$ everywhere by the shortest term. These
bounds and Theorem 1 prove (21).

For $q>1$ truncate at $H=P^{1/3}$. Each tuple has at most one
label below this cutoff for $P$ large by the minor bound.
The mass above the cutoff satisfies, uniformly in $a$,

$$
 A_{>H}\ll_r\sum_{j\ge1}\max(j,H)^{-r}\ll_r H^{1-r}
$$

by using $j=b_1$. Since $\sum_a A=O_r(\log P)$, we get
$\sum_a A_{>H}^q=o(1)$. The truncated sum of powers tends to
$C_{rq,r}$ by domination over labels. The triangle inequality in
$\ell^q$ proves (22).

For (23) use $q_*=1$ and the identity

$$
 \frac{\sum_a A^{1+s/\log P}}{\sum_a A}
     =\mathbb E\left[\exp(-s\log_P(1/A))\mid\mathcal E\right].
$$

The exponent $\log_P(1/A)$ lies between zero and $r-1+o(1)$ by
the shortest term. Apply (4) and the mean in Section 4.

**The case $d<r$.** We first establish two bounds uniform in $a$,

$$
 P^{1-d}\ll_{d,r} A\ll_{d,r} M^{-d}+P^{1-d}\log P. \tag{24}
$$

For the lower bound, before imposing primitivity there are
$(P-1)/2$ centered vectors with positive first coordinate below
$P/2$, obtained by specifying that coordinate. Their total weight
$h^{-d}$ is $\gg_d P^{1-d}$. Dividing each by its content stays in
the same lattice and costs at most the factor $\sum_{m\ge1}m^{-d}$
in this weighted count. Moreover $w_d(h)\gg_d h^{-d}$ throughout
by the Voronoi lower bound for large $P/h$ and positivity from
a shortest vector for bounded $P/h$.

For the upper bound, in a dyadic shell $H/2<h\le H$ let $j$
be the rank spanned by the points of $\mathcal L_a$ up to $H$.
For $1\le j<d$ packing in that span gives $O_r((H/M)^j)$
points. Summing the weights on these shells costs $O_{d,r}(M^{-d})$.
For $j\ge d$, project to $j$ coordinates injectively on that
span. The images belong to the inverse image of a line modulo
$P$ in $\mathbb Z^j$, of covolume $P^{j-1}$, and include $j$
independent vectors of sup norm at most $H$. Rounding coefficients
and comparing Voronoi volumes as in (13) gives $O_r(H^j/P^{j-1})$
points. In particular, every nonzero $j$-row minor of $j$ such
columns is divisible by $P^{j-1}$, since one may subtract multiples
of the first column from the others to make them zero modulo $P$.
The shell contribution is $O_{d,r}(P^{1-d}(H/P)^{j-d})$, giving
the upper bound in (24). Empty shells contribute zero.

We also need uniformity of the typical estimate on a growing set.
Choose a fixed $\delta>0$ so small that

$$
 r\delta+(2r\delta-1/r)(r-d)<0.
$$

On $\lambda\ge P^{-\delta}$ we have $P^{d-1}A=K_{d,r}+o(1)$
uniformly. Indeed set $T_*=P^{2r\delta}=o(J)$. Below $T_*$,
packing gives a contribution
$O_{d,r}(P^{r\delta}(T_*/J)^{r-d})=o(1)$ in the normalized sum
of Section 4. For $t\ge T_*$, (8) has relative error
$O_r(P^{-\delta}\log P)$ for $t\le J$, so the step-function
argument on fixed radial intervals applies uniformly. Between
$T_*$ and $\epsilon J$ the normalized contribution is
$O_{d,r}(\epsilon^{r-d})$ by the same dyadic estimate as before.

On this growing set the sum of the $q_P$-th powers therefore
tends to $K_{d,r}^{q_*} e^{-(d-1)s}$, since
$(d-1)q_*=r-1$ and the set has proportion $1-o(1)$.
For a fixed $q>q_*$ its contribution tends to zero.
On the complementary set there are $O_r(L P^{-r\delta})$ tuples
by (7). For either exponent $q'=q_P$ or $q'=q>q_*$ the second
term in the upper bound (24), raised to $q'$, has total
$O_{d,r,s,q}(L P^{-r\delta}(P^{1-d}\log P)^{q'})=o(1)$ there.
Choose $q_0$ strictly between $r/d$ and $q_*$. The first powered
term at $M>H$ has total $O_{d,r,q_0,q,s}(\sum_{h>H} h^{r-1-dq_0})$,
which vanishes as $H\to\infty$. Every fixed short label falls
in the complementary set eventually. The fixed-height calculation
now gives $C_{dq_*,r}$ or $C_{dq,r}$ as appropriate, proving
(22) and (23). Taking $s=0$ supplies a bounded $q_*$-th moment
of $P^{d-1}A$. This yields uniform integrability of its positive
powers below $q_*$. Negative powers are bounded by (24).
Theorem 1 gives (21).

## 10. A finite check and scope

On the cubic torus the centered integer representatives are unique
and $B_d(P/h)$ for this fixed shape is replaced by
$(2\lfloor P/(2h)\rfloor+1)^d-1$. The following Python 3.10+
check compares the shortest lifts directly against the label formula
at $P=11$, $d=r=3$. It checks each of the $100$ multiplier tuples
and each signed label. The output gives the number of labels, the
number of collinear outcomes and the number accounted for by the
selected shortest label at each tuple, summed over the tuples.

```python
from collections import Counter
from itertools import product
from math import gcd

P, d, r = 11, 3, 3
H = P // 2
def center(n):
    return (n + H) % P - H

observed = Counter()
expected = {}
for a in product(range(1, P), repeat=r-1):
    for v in product(range(-H, H+1), repeat=d):
        if not any(v):
            continue
        j = next(i for i, x in enumerate(v) if x)
        cols = [v] + [tuple(center(k*x) for x in v) for k in a]
        if all(v[j]*y == u[j]*x for u in cols for x, y in zip(v, u)):
            row = tuple(u[j] for u in cols)
            g = gcd(*row) * (1 if v[j] > 0 else -1)
            observed[a, tuple(x//g for x in row)] += 1
    for k in range(1, H+1):
        b = (k,) + tuple(center(k*t) for t in a)
        if gcd(*b) == 1:
            h = max(map(abs, b))
            expected[a, b] = (2*(H//h)+1)**d - 1

assert dict(observed) == expected
chosen = {}
for a, b in expected:
    key = max(map(abs, b)), b
    chosen[a] = min(key, chosen.get(a, key))
print(len(expected), sum(expected.values()),
      sum(expected[a, b] for a, (_, b) in chosen.items()))
```

```text
460 19528 10168
```

The finite check verifies the collinearity count at a fixed shape.
It cannot test the null-set argument for a random shape or the
asymptotic distribution of the multipliers. For related congruence
counts see [Han and Lee](https://doi.org/10.1016/j.indag.2025.10.003)
on moment formulas for primitive planar points. A different use
of short relations appears in
[Assing, Theorem 1.5](https://arxiv.org/pdf/2411.04518#page=4)
for equidistribution of pairs on the modular surface. The present
experiment keeps the points on one torus and conditions on a
point mass of the joint distance ratios. No priority claim is made.
