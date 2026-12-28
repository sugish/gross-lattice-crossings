# A shifted square collision bound and iterated gap differences

We give two estimates for [distinct minors](diagonal-v20.md#6-what-remains).
The first treats both vector sums before taking absolute values and
includes every reduced denominator. It also gives a lower bound showing
what one-sided Cauchy–Schwarz can lose. The second keeps the signed
Jacobi phase at a factorable gap and permits any fixed number of
differences. Neither estimate proves the required signed average.

## 1. A bound on all near pairs

Use the [box and coefficients](diagonal-v20.md#1-parameters-and-coefficients).
Thus $1/2\le\beta<1$, $h\asymp R^{-\beta}$, $H=Rh$, $U=R\sqrt h$,
$T=H^2U$, $N=RU^2$ and $\Delta=1/(8N)$. Write $\lesssim$ for a bound
allowing $R^{o(1)}$. For a primitive block $C$ of determinant $D$ put
$$
 a_C(j)=D^{-1}\sum_{v\equiv\epsilon\ (2)}
      \phi(v/U)e_D(j\overline2 Q_C(v)),\qquad j\bmod D.
$$
Here $\phi$ is smooth and compactly supported. The full grid includes
every denominator dividing $D$, exactly once. Let $E$ be the determinant
of another block $C'$ and $G=(D,E)$. The determinants need not be
squarefree. We prove
$$
 \sum_{\substack{j\bmod D,\ j'\bmod E\\
          \|j/D-j'/E\|\le\Delta}}
     |a_C(j)a_{C'}(j')|\ \lesssim\ \frac{\sqrt G}{R}.
 \tag{1}
$$
The double bars denote distance to the nearest integer. The bound
holds also for any subset of these pairs, with arbitrary extra weights
of modulus at most one. In particular it applies after removing the low
denominators and all coincidences.

For $1/2\le\beta<1$, the total over all ordered block pairs
with $D\ne E$ is $\lesssim T^2/R$. After division by $(Th)^2$ this is
$\lesssim R^{2\beta-1}$. Thus a cancellation problem remains already
for $\beta>1/2$. The estimates below concern the actual coefficients
and do not allow termwise absolute values inside the vector sums.

## 2. A shifted congruence at one determinant

Define
$$
 B_C(t)=\sum_{j\bmod D}|a_C(j)|^2 e_D(jt).
$$
We use the two bounds
$$
 B_C(0)\lesssim h,\qquad
 |B_C(t)|\lesssim R^{-1}\sqrt{(t,D)}.
 \tag{2}
$$
The first is [the full-grid bound (3)](diagonal-v20.md#2-square-collisions-without-a-squarefree-restriction)
by orthogonality, including $j=0$. For the second fix $e\in\mathbb Z^2$
with $A=Q_C(e)$ a unit modulo $D$ as in that proof. Write
$L=(\operatorname{adj}C)e$, $s(x)=L^t x$. The identity
$$
 A\,x^t(\operatorname{adj} C)y\equiv s(x)s(y)\pmod D
$$
follows by polarization, since $D$ is odd. Put $x=v-v'$ and $y=v+v'$.
By orthogonality $B_C(t)$ is $D^{-1}$ times the weighted count
$$
 s(x)s(y)\equiv b=-2At\pmod D,\qquad
 x+y\equiv y-x\equiv2\epsilon\pmod4 .
$$
The weight is $\Phi(x/U,y/U)$, with
$\Phi(z,z')=\phi((z+z')/2)\overline{\phi((z'-z)/2)}$.
The congruences modulo four enforce integrality and the required
parities of both original vectors.

**Complete sum.** Write
$$
 \mathcal H_b(m,n)=\sum_{X Y\equiv b\ (D)}e_D(mX+nY)
$$
where both variables run modulo $D$. With
$S(m,n;c)=\sum_{z\bmod c}^{*}e_c(mz+n\bar z)$ and $S(m,n;1)=1$,
$$
 \mathcal H_b(m,n)
   =\sum_{a\mid(D,b,n)}a\,S(m,(n/a)(b/a);D/a).
 \tag{3}
$$
Indeed $a=(X,D)$ leaves $X/a$ a unit modulo $D/a$, and the $a$ lifts
of $Y$ sum to zero unless $a\mid n$. The case $a=D$ includes $X=0$.
The [classical Weil bound, as stated in Blomer–Risager–Shparlinski (1.4)](https://doi.org/10.1112/jlms.70291)
gives $|S(m,n;c)|\le\tau(c)\sqrt{c(m,n,c)}$. This also holds for
zero arguments by the Ramanujan sum or the trivial bound if both vanish.
Since
$$
 a(m,(n/a)(b/a),D/a)
 \le a(b/a,D/a)(m,n/a,D/a)
 \le (b,D)(m,n,D),
$$
we obtain
$$
 |\mathcal H_b(m,n)|\lesssim\sqrt D\,\sqrt{(t,D)}\,\sqrt{(m,n,D)}.
 \tag{4}
$$

**A weighted Fourier bound.** For a fixed allowable class of
$(x,y)\bmod4$ let
$$
 P(m,n)=\sum_{x,y\ \text{in the class}}\Phi(x/U,y/U)
                      e_D(-ms(x)-ns(y)).
$$
We claim
$$
 \sum_{m,n\bmod D}|P(m,n)|\sqrt{(m,n,D)}\lesssim D^2.
 \tag{5}
$$
Put $V=R/U=h^{-1/2}$. By Poisson summation on the class, for any fixed
$J>0$ the absolute value of $P(m,n)$ is bounded by a constant times
$$
 U^4\!\!\sum_{\substack{z\equiv4mL\ (D)\\ z'\equiv4nL\ (D)}}
      (1+|z|/(RV))^{-J}(1+|z'|/(RV))^{-J}
$$
with $z,z'\in\mathbb Z^2$. Indeed the Fourier arguments have the
form $Uz/(4D),Uz'/(4D)$ up to sign. Each $z$ determines at most one
$m\bmod D$ by $e^t L=A$. Also $z=(\operatorname{adj} C)w$ for
a unique integral $w$, because $(\operatorname{adj} C)C=D I_2$.
We have $|z|\asymp R|w|$, and $d\mid m$, for $d\mid D$, implies
$d\mid (\operatorname{adj} C)w$ in both coordinates.

For $d\mid D$, the lattice of these $w$ has index $d$. It equals
$\{w:s(w)\equiv0\bmod d\}$ by the polarized identity and the fact
that $A$ is a unit. Its shortest length is $\gg\max(1,d/R)$ since
a nonzero adjugate image divisible by $d$ has length at least $d$.
Consequently the number of vectors of length at most $Z$ is
$$
 \ll 1+Z^2/d+Z\min(1,R/d).
$$
To see this, take a shortest vector of length $\ell$. If $\ell\le Z$,
the determinant with it takes $O(1+Z\ell/d)$ values and each line
contains $O(1+Z/\ell)$ vectors. Otherwise there is only the origin.

Sum the rapidly decreasing weights in dyadic shells starting at $V$,
and majorize $\sqrt{(m,n,D)}$ by the sum of $\sqrt d$ over common
divisors of $m,n,D$. The left side of (5) is
$$
 \lesssim U^4\sum_{d\mid D}\sqrt d
      \big(1+V^2/d+V\min(1,R/d)\big)^2
 \lesssim U^4(R+V^4+V^2\sqrt R)\ll D^2.
$$
Here $\sqrt d\min(1,R/d)^2\le\sqrt R$, and $\beta\ge1/2$ gives
$V^2\gg\sqrt R$. This includes both zero frequencies. Finally,
finite Fourier inversion gives $B_C(t)=D^{-3}\sum_{m,n}
\mathcal H_b(m,n)P(m,n)$ summed over the bounded number of parity
classes. Equations (4) and (5) prove (2).

## 3. From a row to pairs

Since $E\Delta\asymp1/H=o(1)$, a fixed $j$ has at most one neighbour
$j'$ on the second grid. It is enough by Cauchy–Schwarz to bound
$$
 \sum_{\|Ej/D\|\le E\Delta}|a_C(j)|^2
 \ \lesssim\ \sqrt G/R
 \tag{6}
$$
and the reverse row. Majorize the indicator by twice the periodic tent
$(1-\|x\|/(2E\Delta))_+$. The absolute Fourier coefficients of the
majorant are $O(H^{-1}(1+|\ell|/H)^{-2})$ by the squared sinc formula.
The constant term costs $\lesssim h/H=1/R$ by (2). For nonzero
$\ell$ use $(E\ell,D)\le G(\ell,D)$ and
$$
 \sum_{1\le\ell\le X}\sqrt{(\ell,D)}
 \le X\sum_{d\mid D}d^{-1/2}\lesssim X.
$$
Summing dyadically proves (6) and (1).

For clarity, when $(D,E)=1$ this is also a bound on the joint dual
sums of [the full-denominator Poisson expansion](smooth-gap-v20.md#the-actual-full-denominator-weights).
At unit gaps $g$ use $j=g\bar E\bmod D$, $j'=-g\bar D\bmod E$.
If $\mathcal A_C(g)=\sqrt D\,a_C(g\bar E)$, keeping its unit phase,
then
$$
 \sum_{\substack{0<|g|\le DE\Delta\\ (g,DE)=1}}
      |\mathcal A_C(g)|^2\lesssim R .
$$
The analogous bound holds on the other side. On the scale $|g|\asymp R/h$
the normalized product of the two dual sums therefore saves a factor
$h$ over counting gaps with bounded summands. Equation (6) avoids
any unit-coordinate assumption on $C$ beyond primitivity.

**Average of the common factor.** Write $m_D$ for the number of blocks
with determinant $D$, with $\sum_D m_D\ll T$. When $D\ne E$
we have $G\le|D-E|\ll U^2$. For any odd $d\ll U^2$, the number
of blocks with $d\mid E$ is $\lesssim T/\sqrt d$. To see this, fix
the second diagonal pair $a',b'$ and solve $u'^2\equiv a'b'\bmod d$.
For each $p^j\Vert d$ the zero right side modulo $p^j$ gives one
class modulo $p^{\lceil j/2\rceil}$. If the valuation is $2i<j$,
divide out $p^{2i}$ to obtain at most two unit roots modulo
$p^{j-2i}$, hence at most two classes for $u'$ modulo $p^{j-i}$.
An odd valuation below $j$ gives none. By CRT there are at most
$2^{\omega(d)}$ classes for a modulus at least $\sqrt d$.
Each gives $O(1+U/\sqrt d)=O(U/\sqrt d)$ entries in the box.
There are $O(H^2)$ diagonal pairs. Therefore, summing over the
possible values $d\mid D$ of the common factor,
$$
 \sum_{D\ne E}m_Dm_E\sqrt{(D,E)}
 \lesssim \sum_D m_D
       \sum_{\substack{d\mid D\\d\ll U^2}}\sqrt d\, T/\sqrt d
 \lesssim T^2
 \quad(1/2\le\beta<1).
 \tag{7}
$$
This proves the aggregate claim without a multiplicity bound on
the determinants.

**A limitation of the row bound.** Suppose $\phi$ is nonnegative,
smooth, and nonzero. The row in (6) is $\gg 1/R$ even without imposing
coprimality of $D,E$. Indeed $B_C(t)\ge0$ at every integer by
orthogonality, and the equal vectors give $B_C(0)\gg U^2/D\asymp h$
by a Riemann sum on the parity class. Minorize the indicator by the
periodic tent of radius $E\Delta$. All its Fourier coefficients are
nonnegative and the constant one equals $E\Delta$. Retaining that one
term proves the lower bound.

If $(D,E)=1$ and $\beta>1/2$, deleting the only coincidence $j=0$
costs $O(h^2)=o(1/R)$. More generally take $D\ne E$ and the
[cutoff $Q=U^2H^\tau$](diagonal-v20.md#5-removing-every-repeated-fraction).
Deleting every $j$ of reduced denominator $d\le Q$ on the **first**
side costs $\lesssim h^2 U H^\tau$ by (4) of that note and the divisor
bound. This is $o(1/R)$ for $\beta>(2+\tau)/(5/2+\tau)$. It includes
all coincidences since $(D,E)\le |D-E|\ll U^2$. This lower bound still
allows every denominator on the second grid. It gives no lower bound
on the absolute products in (1) or on the signed correlation.

## 4. Any fixed number of arithmetic differences

This complementary estimate preserves the sign at a **fixed** factorable
gap. Use exactly the [notation and hypotheses of the two-difference
estimate](smooth-gap-v20.md#statement), with $1/2<\beta<1$,
$K=R/h$, odd $k\asymp K$, $(k,ABE)=1$, and replace the splitting there
by
$$
 k=r_1\cdots r_J q,\qquad r_i\le U\le q,\qquad J\ge1.
$$
The factors are pairwise coprime, $q$ is squarefree, and $J$ is fixed.
For the same moving-entry sum with the same weight $W$ and function $F$,
the bound is
$$
 \left|\sum_u W(u)F(u)\right|
 \lesssim U\|W\|_{\rm BV}
 \left(\sum_{i=1}^J(r_i/U)^{1/2^i}
                    +(\sqrt q/U)^{1/2^J}\right).
 \tag{8}
$$
The implicit constants may depend on $J$. In particular, $x,y$ in
the moving half norm may both vanish modulo any prime factor.
The [Poisson and variation calculation](smooth-gap-v20.md#the-actual-full-denominator-weights)
applies unchanged to (8).

**Proof.** Partial summation and the two Möbius inversions of the
two-difference proof leave $R^{o(1)}$ progressions $u=u_0+Pn$ of
length $O(U)$ with $(P,k)=1$. The CRT gives one bounded periodic
function for each factor, including the inverses of the complementary
factors in the additive characters. Apply the residue-class
[A-process of Wu–Xi, Lemma 3.1](https://arxiv.org/pdf/1603.07060v5#page=16)
successively. In detail at step $i$, group by $n\bmod r_i$ and apply
Cauchy–Schwarz to discard the function at $r_i$. Expanding the squares
gives a diagonal cost $O(r_i U)$ and a sum of correlations with new
shift $\ell_i r_i$, $1\le\ell_i\le c_0 U/r_i$, multiplied by $O(r_i)$.
The constant $c_0$ can be fixed large enough to include all interval
lengths, also on the shorter progressions. All subsequent intervals
are intersections of translates. Let $Z_i$ denote the mean absolute
value of these depth-$i$ sums divided by $U$, averaged over the
rectangular range of the first $i$ shift indices, taking missing sums
as zero. Thus $Z_0$ is the initial absolute value divided by $U$.
Cauchy–Schwarz over the preceding indices yields
$$
 Z_{i-1}^2\ll r_i/U+Z_i.
$$

For a prime $p\mid q$ not dividing $\prod_i\ell_i$, the last complete
Fourier sums have a quadratic character with argument the product
of the $2^J$ translates of $4AB-X^2$ by the subset sums of
$a_i=P\ell_i r_i\bmod p$, **with all repetitions**. Fix
$\rho^2=4AB$ over the algebraic closure. The two roots are simple.
On its translate $\rho+\mathbb F_p$ the original multiplicity parity
$f$ is nonconstant, since there is at least one root and at most two
and $p$ is odd. The product's multiplicity parity on this translate
is the result of applying $f(x)\mapsto f(x+a_i)-f(x)$ for each $i$
over $\mathbb F_2$. A nonzero shift preserves nonconstancy. Indeed,
if the difference were constant then summing it over the odd orbit
would force that constant to be zero, and the shift generates the
whole orbit. Consequently the product has a root of odd multiplicity.

The signed differences of the rational additive phase have at most
simple finite poles. After at least one difference their polynomial
part, including the completion twist, has degree at most one.
A nonconstant phase therefore has a simple pole, possibly at infinity,
and cannot be of the form $v^p-v$. For a constant phase the nonsquare
test just proved suffices. [Fu–Wan, Theorems 4.5 and 4.6, degree
one extension](https://arxiv.org/pdf/1303.3650v3#page=15), give
$O_J(\sqrt p)$ in the two cases, with all zeros of the product
excluded. At the remaining primes use $p$. The CRT and ordinary
interval completion at $q\ge U$ now cost at most
$\lesssim\sqrt q\sqrt{(q,\prod_i\ell_i)}$. The gcd factor has mean
at most $(\sum_{d\mid q} d^{-1/2})^J=R^{o(1)}$ by bounding it by
the product of the single-index factors. Thus $Z_J\lesssim\sqrt q/U$,
which proves (8) by iteration.

**Optimal exponents within (8).** Write $\nu=1-\beta/2$ and
$\kappa=1+\beta$, so $U\asymp R^\nu$ and $K\asymp R^\kappa$.
For continuous choices of factor exponents the largest saving over
the length bound is
$$
 \delta_J=\min\left\{\frac{\nu}{2^{J+1}},
               \frac{(J+2)\nu-\kappa}{2^{J+2}-2}\right\},
 \tag{9}
$$
when positive. Indeed a saving $R^{-\delta+o(1)}$ in (8) requires
the exponents of $r_i$ to be at most $\nu-2^i\delta$ and that of
$q$ to belong to $[\nu,2\nu-2^{J+1}\delta]$. The last interval must
be nonempty and the total capacity at least $\kappa$. These are
exactly (9), and a strictly positive saving is possible at the
exponent level precisely for $\beta<2(J+1)/(J+4)$ within our range.

For $0<\delta<\delta_J$, choose the exponent of $q$ strictly between
its bounds so the remainder of $\kappa$ is positive and strictly less
than the sum of the capacities of the $r_i$. This is possible since
$\kappa>\nu$. Split the remainder proportionally to those capacities.
For a sufficiently small fixed $\eta>0$, this works for every
squarefree admissible $k$ all of whose prime factors are at most
$R^\eta$. Multiply unused primes up to the target for each $r_i$
in turn. Each overshoot in the exponent is at most $\eta$. The slack
in the exponent of $q$ absorbs the $J$ overshoots and the $o(1)$ error
in the exponent of $k$. This proves the claimed saving with ordinary
integer factors on that family. No such splitting is asserted for all
$k$.

For $J=3$ and $34/41<\beta<1$ the second bound in (9) is active.
It gives $\delta_3=(8-7\beta)/60$, in particular $1/30$ at
$\beta=6/7$ and a limit $1/60$ as $\beta$ tends to one. These
savings apply to sums at fixed gaps. They cannot simply be multiplied
by the saving in (1), which already took absolute values across gaps.

## 5. Checked scope

[IterateGap.lean](../../lean/GrossCrossings/Directional/IterateGap.lean)
builds on [GapParity](../../lean/GrossCrossings/Directional/GapParity.lean).
It proves nonconstancy under any list of nonzero shifts and expands
the parity sum over the full list of $2^J$ translates. Its theorem
*quadratic* finds an odd number of vanishing factors on the chosen
orbit, allowing the root in an extension field. Simplicity of the roots
converts this to the nonsquare condition on paper.
[IterateGapBounds.lean](../../lean/GrossCrossings/Directional/IterateGapBounds.lean)
checks the gcd divisibility behind (4), the elementary weighted square
inequality in (5), and the exact feasibility conditions on the real
exponents giving (9). The complete sums, Poisson argument, lattice
counts, analytic estimates and realization by integer factors are
paper arguments.
