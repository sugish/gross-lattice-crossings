# The Haar main term for a density-one family of primes

We give an extension of the [return theorem](return-v19.md), using
its notation and its estimates (7)–(10). It replaces the preliminary
roughness sieve by cancellation of the low frequencies. Keeping all
primitive binary blocks and their parity weights recovers the constant.

**Theorem.** Let $0<\alpha<4/21$ be fixed and $h_p^*=p^{-\alpha}$.
For every fixed $\varepsilon>0$ there is $\delta>0$ such that, apart
from $O_{\alpha,\varepsilon}(P^{1-\delta})$ primes $P<p\le2P$,
$$
 \left|\frac{\nu_p\{3\log\lambda_3\le h_p^*\}}{(h_p^*)^{7/2}}
      -\frac{64\sqrt2\,\pi}{105\zeta(3)}\right|\le\varepsilon .
 \tag{H1}
$$
Here $\nu_p$ is the probability on geometric supersingular classes,
either uniform or weighted by inverse automorphism order. In particular
the main term is the [Haar onset coefficient](window-density-v17.md).
The quantifier allows exceptions. This is a different assertion from
the [all-prime result for sufficiently slow windows](window-transfer-v17.md).

## 1. A box count

Use the same $R=P^{1/3}$ and $\beta=3\alpha$ as in the return theorem.
Fix $0<\rho<1$ and partition $(P,2P]$ into intervals $I$ of lengths
comparable to $\rho P^{1-\alpha}$, at most $2\rho P^{1-\alpha}$.
Write $t=(2\inf I)^{1/3}$, $h=(\inf I)^{-\alpha}$, $H=th$,
$U=t\sqrt h$, $T=H^2U$. We have $t\asymp R$, $h\asymp R^{-\beta}$.
The lengths are comparable to $R^3 h$ with constants allowed to depend
on $\rho$. The first three variables in
$$
 \left(\frac{a-t}{H},\frac{b-t}{H},\frac{u}{U},
             \frac{x}{U},\frac{y}{U}\right)
 \tag{H2}
$$
range over a fixed bounded box $\Omega$. Require $a,b$ even and $u$
odd of either sign, and fix the pair of parities of $v=(x,y)^t$.
Use a fixed smooth compactly supported weight $\phi(v/U)$.

As before, $C=\left(\begin{smallmatrix}a&u\\u&b\end{smallmatrix}\right)$,
$D=ab-u^2$, $Q_C(v)=v^t(\operatorname{adj} C)v$, and the remaining
diagonal is $\ell=(2p+Q_C(v))/D$. We count only integral $\ell$, in
which case it is even. Let $F(p)$ count these matrices with the
specified weights. We prove, with some $\delta>0$,
$$
 F(p)=\frac{Th}{28\zeta(3)}\,|\Omega|\int_{\mathbb R^2}\phi
       +O(Th R^{-\delta})
 \tag{H3}
$$
outside $O(|I|R^{-\delta})$ exceptions per interval. We may decrease
$\delta$ between estimates. Constants can depend on $\rho$, the box
and the test.

Only primitive $C$, meaning $(a,b,u)=1$, can contribute, since their
content divides $2p$ and $u$ is odd with $0<|u|<p$. We impose this
condition from the start, also when considering arbitrary integers
$n$ instead of primes. Among the three binary entries the density of
the specified primitive blocks is
$$
 \frac18\sum_{r\ {\rm odd}}\frac{\mu(r)}{r^3}
   =\frac1{7\zeta(3)}.
$$
Here and below $\mu$ in a sum over integers is the Möbius function.
For clarity, truncation to odd $r\le Y$ in the content sieve costs at
most
$$
 \sum_{Y<r\ll U} O\big((1+H/r)^2 U/r\big)
 \ll T/Y^2+ HU/Y+ U\log R .
 \tag{H4}
$$
The absence of $u=0$ permits $O(U/r)$ throughout. For $r\le Y$ one
counts complete residue boxes with relative boundary cost $O(Y/H)$
on the full scale $T$ after summing the $r^{-3}$ densities.
Take $Y$ a small fixed power of $R$. Since $D=t^2(1+O(h))$ on the
box, $U^2/t^2=h$, and each parity of $v$ has density $1/4$, the
constant coefficient in (4) of the return theorem equals the right
side of (H3), up to a power-saving error.

## 2. The low frequencies cancel at primes

Use the expansion (4) with the congruence
$n+\overline{2}Q_C(v)\equiv0\bmod D$ and with all primitive blocks.
Set
$$
 Y=R^\eta,\qquad z=R^{\eta/10},\qquad
 0<\eta<\frac1{100}\min(\beta,\ 1-\beta,\ 2-7\beta/2).
$$
For $1<d\le z$, $d\mid D$ and $(j,d)=1$, write
$$
 B_C(j,d)=d^{-2}\sum_{v\bmod d}e_d(j\overline2 Q_C(v)).
$$
The contribution of this block to $A_D(j/d)$ is
$$
 \frac{h}4\left(\int\phi\right)B_C(j,d)
       +O\big(h(h+d/U)\big).
 \tag{H5}
$$
Indeed each class modulo $d$ inside the chosen parity is a translate
of $(2d)\mathbb Z^2$, and summation of the smooth weight gives this
bound. The error after summing is $\ll Th z^2(h+z/U)$.

For every odd $d\mid D$ one can choose $e\in\mathbb Z^2$ with
$A=Q_C(e)$ a unit modulo $D$. At each prime dividing $D$ the form is
nonzero by primitivity, so choose locally and use CRT. Write
$s(v)=e^t(\operatorname{adj}C)v$. Then
$$
 A Q_C(v)=s(v)^2+D\det(e,v)^2 .
$$
Since $s(e)=A$, the map to residues is surjective. Thus $B_C(j,d)$
is a normalized quadratic Gauss sum with coefficient $j\overline{2A}$.
For any odd $d$, it has absolute value $d^{-1/2}$ and its dependence
on $j$ is the Jacobi symbol $\chi_d(j)$. To see this at prime powers
$q^l$, summing over the last digit forces the underlying variable to
be divisible by $q$, reducing the unnormalized sum for $l\ge2$ to
$q$ times the sum at $q^{l-2}$. The prime case and CRT give the claim.

If $d>1$ is a square, $B_C(j,d)$ is independent of $j$ and the
remaining sum $\sum_j^* e_d(jp)=\mu(d)=0$ since $p>d$. For nonsquare
$d$ we sum over $C$ instead. On complete residue classes modulo $d$
the sum of $B_C(j,d)$ over $D=0\bmod d$ with $(a,b,u,d)=1$ vanishes.
Indeed multiplication of all three entries by a unit $w$ with
$\chi_d(w)=-1$ permutes those classes and changes the sign. This
argument only needs primitivity at primes of $d$.

Impose the remaining primitivity by Möbius inversion on
$r\mid(a,b,u)$, $(r,2d)=1$, $r\le Y$, at cost (H4). For each $r$ the
complete boxes of period $2rd$ now contribute zero by CRT. In the
variables divided by $r$, incomplete boxes cost
$O((T/r^3)rd/H)$ points, including all residue classes, since
$2rd\ll H$. Thus the total error in (H5) from summing the leading
terms with $1<d\le z$ is
$$
 \ll h z^2\big(Tz/H+T/Y^2+HU/Y+U\log R\big).
$$
Both low-frequency errors save a power relative to $Th$.

## 3. The high frequencies, including nonsquarefree minors

First omit $D$ divisible by some $r^2$ with $r>Y$. By the argument
of (3), allowing signed $u$ and unrestricted primitive blocks, the
number of omitted blocks is
$$
 \lesssim T(Y^{-1}+R/B)^{1/2},\qquad B=R^2h .
$$
For these blocks taken together, the full count with $|\phi|$ has
average over $n\in I$ at most $O(h)$ per block: each $v$ admits one
residue modulo $D\ll |I|$. Their constant term costs the same and
their terms with $1<d\le z$ cost $O(hz^2)$ per block by the trivial
coefficient bound. Hence their high-frequency contribution has average
absolute value $\lesssim Th z^2(Y^{-1}+R/B)^{1/2}$. Markov's inequality
allows it to be discarded with a power saving in both the error and
the exceptional proportion, even counting *all* integers in $I$.

For remaining $D$, let $m_D$ count the retained blocks. We still have
$\sum m_D\ll T$ and $\sum m_D^2\lesssim T^2/B$. We give the changes
to (5)–(6) of the return theorem.

* For $d\le J=\lfloor c_0 Rh\rfloor$, the bound
  $|A_D(j/d)|\ll m_D h/\sqrt d$ follows by summing the smooth weight
  on each residue class of $v$ as in (H5), keeping the factor $t^2/D$
  exactly. The relative error on the $h$ scale is
  $O_L((d/U)^L)$ for every fixed $L$, by Poisson summation with
  modulus $2d$. Since $J/U\ll R^{-\beta/2}$, this gives (6) without
  any root-count loss.
* For all $d\mid D$ use $A,s$ above in place of $a,s_C$. In the
  Poisson formula (7) the dual vectors are now
  $(\operatorname{adj}C)w\equiv 2r(\operatorname{adj}C)e\bmod D$,
  equivalently $s(w)\equiv 2rA\bmod D$. This follows since
  $\ker(s\bmod D)=C\mathbb Z^2$. The factor $U^2/D$ becomes $U^2/(4D)$
  and the Fourier transform is evaluated at
  $U(\operatorname{adj}C)w/(2D)$, with an additional sign from the
  chosen parity. Indeed twisting by $e_D(-rs(v))$ on that parity
  class and applying Poisson gives the dual vectors
  $2r(\operatorname{adj}C)e+D\mathbb Z^2$. More explicitly, for parity
  $\epsilon\in\{0,1\}^2$ the sign is $(-1)^{l\cdot\epsilon}$ with
  $l=((\operatorname{adj}C)w-2r(\operatorname{adj}C)e)/D$. It is
  independent of $j$, as required in the grouped Parseval step.
  Each $w$ still occurs once
  and the absolute summability estimates are unchanged.
* Write $D=kd$. Only $k\mid r$ contributes. The translated phase is
  $e_d(-\overline{2j}\, A(r/k)^2)$, with the same size and common
  $j$-dependence of the Gauss factor as before. We do **not** invert
  $k$ modulo $d$. If two residues $A(r/k)^2$ agree modulo $d$, then
  $4Ar^2$ agrees modulo $D$ since $D\mid k^2d$. But
  $Q_C(w)\equiv4Ar^2\bmod D$. The same truncation as before gives
  $0\le Q_C(w)<D$, so the integer norms coincide. In the marked-form
  argument after (8), the roots of $b_0^2\equiv-D\bmod m$ now number
  $\lesssim Y$. Indeed at each prime $q$ the extra factor is at most
  $q^{\lfloor v_q(D)/2\rfloor}$ by removing common squares (if
  $q^l\mid D$, the zero square modulo $q^l$ has
  $q^{\lfloor l/2\rfloor}$ roots). The product is at most $Y$.
  Consequently the pointwise estimate in (5) still holds and its
  energy estimate becomes $\lesssim m_D^2h^2+Y m_Dh$.

Apply (9)–(10) with constants depending on $\rho$, taking $c_0$ small
enough for this interval length. The normalized second moment of the
remaining terms with $d>z$, on dividing by $(Th)^2$, is
$$
 \lesssim z^{-1}+\frac1{Rh}
            +\frac{Y}{R^2 h^{7/2}}+\frac1{R^2 h^3}.
$$
This saves a power by the choice of $\eta$. Chebyshev's inequality,
the omitted-block estimate, the low-frequency cancellation at primes
and the constant coefficient prove (H3).

## 4. Which matrices are in the window?

Put $r=(2p)^{1/3}$ and $s=h_p^*$. A triple of independent vectors
satisfying the bound has covolume at most $e^s<2$ in the normalized
lattice, hence is a basis. If $G$ is its unnormalized Gram matrix,
$G/r^2$ has determinant one and diagonal at most $e^{2s/3}$.
Hadamard's inequality on each diagonal and on each two-vector subblock
gives diagonal $1+O(s)$ and off-diagonal $O(\sqrt s)$. The inverse has
the same estimates by taking cofactors. Thus $M=2pG^{-1}$ is in the
bounded range of the following coordinates:
$$
 a=r(1+sA),\qquad b=r(1+sB_1),\qquad
 (u,x,y)=r\sqrt s\,(X,Y_1,Z).
$$
It is integral and even on the diagonal by the [Clifford correspondence
in Section 1](return-v19.md). Conversely a positive definite even
integral $M$ with determinant $2p$ and the desired cofactor bounds
gives such a basis.

On a bounded set of coordinates (1) yields
$\ell/r=1+s(-A-B_1+X^2+Y_1^2+Z^2)+O(s^{3/2})$.
The three inequalities on the diagonal of $(\operatorname{adj}M)/r^2$
are therefore, up to $O(\sqrt s)$ in the rescaled inequalities,
$$
 A\ge X^2+Y_1^2-2/3,\qquad
 B_1\ge X^2+Z^2-2/3,\qquad
 A+B_1\le X^2+2/3 .
 \tag{H6}
$$
The limiting domain has null boundary and volume
$$
 V=\int_{|w|\le\sqrt2}\tfrac12(2-|w|^2)^2\,dw
   =\frac{128\sqrt2\,\pi}{105},\qquad w=(X,Y_1,Z).
$$

The coordinates (H2) differ from these by $O(\rho)$ on bounded sets,
since $r/t=1+O(\rho h)$ and $s/h=1+O(\rho h)$. For any fixed error
tolerance one can first take $\rho$ small, then bracket the true event
by finite unions of boxes in (H2) inside and outside the limiting
domain, with an arbitrarily small difference in volume. Explicitly,
include the $O(\rho+\sqrt s)$ boundary strips in the upper cover and
avoid them in the lower one, using disjoint grid boxes in each cover.
Bracket the last two coordinates on each box by smooth nonnegative
tests with arbitrarily close integrals. These tests and the number of
boxes are fixed independently of $P$. Also
$Th=t^3 h^{7/2}=(1+O(\rho h))\,2p s^{7/2}$.
Summing (H3) over the finitely many tests and all intervals proves
the window count for each parity with main term
$2p s^{7/2}V/(28\zeta(3))$, within any fixed relative tolerance and
with a power-saving exceptional set.

## 5. Parity, bases and classes

All matrices counted below are positive definite, as required in Section 4.
An upper bound on diagonal cofactors alone would not suffice for indefinite
matrices.

In a symmetric integral matrix with even diagonal and determinant
$2p$, at least one of the three off-diagonal entries is odd.
By permutation symmetry, summing over all such matrices satisfying
the cofactor window equals summing over those with $u$ odd with weight
$$
 \frac{3}{1+1_{x\ {\rm odd}}+1_{y\ {\rm odd}}}.
$$
Indeed each of the three positions gives the same sum, and the
average of the three weighted indicators is identically one. The four
parity weights sum to $3+3/2+3/2+1=7$. Consequently the total matrix
count has main term
$$
 \frac{2p s^{7/2}}{4\zeta(3)}V
     =p s^{7/2}\frac{64\sqrt2\,\pi}{105\zeta(3)}.
 \tag{H7}
$$

We detail the exact conversion for large $p$.

1. All short bases of a fixed lattice are signed permutations of one
   another by the estimate of Section 1 of the return theorem. The
   stabilizer of $G$ among them is precisely $\{\pm I\}$. In fact
   $G$ has rank one modulo $p$ and at most one modulo two, since
   $G=\operatorname{adj}M$, $\det M=2p$. Its diagonal entries are
   positive and below $p$. Thus every off-diagonal is nonzero modulo
   $p$. If two diagonals equal $d$, their mutual entry is $\pm d$
   modulo $p$ and has the parity of $d$, hence is $\pm d$ modulo
   $2p$, impossible since its absolute value is less than $d<p$.
   Therefore the diagonals are distinct and only the two global
   signs fix $G$. The number of distinct matrices is $48/2=24$
   per order type. For the [formal orbit count](../../lean/GrossCrossings/Directional/CubicBoxOrbit.lean)
   one can instead use the fact that every two-column principal minor
   of $G$ is a multiple of $4p$, since $\operatorname{adj}G=2p M$
   and $M$ has even diagonal. Two types cannot give the same matrix since $G$
   determines $M$ and its even Clifford order.
2. Each such type has exactly two geometric classes. Here is one
   verification using the [Deuring ideal-class bijection and right
   orders, (2.2)–(2.4)](https://sxzz.whu.edu.cn/html/2022/2/20220203.htm).
   Choose the order $\mathcal O$ of the given type as base. Its
   normalizer in the rational algebra is central. Indeed conjugation
   induces an orientation-preserving isometry of the Gross lattice,
   hence the identity by step 1. It is orientation-preserving because
   the real Hamilton quaternion group of units is connected, and
   an element fixing the pure subspace is central. Thus ideals with
   right order of this type, after right multiplication making the
   right order exactly $\mathcal O$, are two-sided fractional ideals
   up to rational scalars. At split primes the local two-sided ideals
   of the maximal matrix order are scalar (use matrix units). At $p$
   they are powers of the unique maximal ideal of the local division
   order by its discrete valuation, with its square equal to $p$
   times the order. This leaves two choices modulo scalar ideals.
   Both occur by taking the order and its two-sided prime above $p$,
   distinct by the parity of that valuation.
3. The unit group of each such order is $\{\pm1\}$ by the normalizer
   calculation. The total inverse-automorphism mass is $(p-1)/24$
   by the Deuring mass formula and the number of geometric classes
   is $p/12+O(1)$, since at most two exceptional $j$-invariants can
   have extra automorphisms for $p>3$.

The number of geometric classes is thus the matrix count divided by
12, and their total mass is that count divided by 24. With (H7)
this proves (H1). In particular the main coefficient includes the
local factors at two and at every odd prime. No model of independent
Gross shapes has entered the count.

### The conditional lengths and angles

**Corollary.** The same statement with fixed positive tolerance and
a power-saving exceptional set applies to the conditional box
discrepancy in [the moving-window law (4)](window-transfer-v17.md).
Condition on $3\log\lambda_3\le s=p^{-\alpha}$. Randomly order the
three short lines and choose both signs with equal probability and
independently. If their normalized lengths are $l_i$, put
$$
 x_i=\frac13-\frac{\log l_i}{s},\qquad
 z_{ij}=\frac{\cos\theta_{ij}}{\sqrt{2s}}.
$$
The reference law is uniform in $x_1,x_2,z$ on
$x_1,x_2\ge0$, $x_1+x_2+|z|^2\le1$, with
$x_3=1-x_1-x_2-|z|^2$.

To see this, average each box indicator over the signed permutations
of the tested basis. This makes the test invariant under the permutations
needed for the parity correction. The 24 distinct matrices per type give
the same average as the 48 labelled signed bases, because simultaneous
negation fixes the Gram matrix. There are exactly three short lines:
a vector with integer coordinate vector of squared length at least two
in such a basis cannot be short for large $p$. By the cofactor calculation
of Section 4, up to errors $O(\sqrt s)$ in the scaled coordinates,
$$
 \begin{aligned}
 x_1&=(A-X^2-Y_1^2+2/3)/2,&
 x_2&=(B_1-X^2-Z^2+2/3)/2,\\
 x_3&=(2/3-A-B_1+X^2)/2,&
 (z_{12},z_{13},z_{23})&=-(X,Y_1,Z)/\sqrt2 .
 \end{aligned}
$$
The transformation to the five free coordinates has constant nonzero
Jacobian on (H6). Each coordinate level is null, including the levels
of $x_3$. Thus the same inner and outer box approximation, followed by
division by (H7), proves the result for each fixed box. For uniformity
use a finite grid on the common compact range with each marginal strip
of reference mass smaller than any prescribed positive tolerance.
Include all grid boxes in the finite list and sandwich an arbitrary box
between its grid approximations. The resulting exceptional set still
has a power saving.

## 6. Finite checks

Run `python -I -B paper/gross-minima/check_return_v19.py` from the
repository root. The [standard-library script](check_return_v19.py)
uses exact cyclotomic division at eight odd moduli from 3 through 27
and checks 4,338 completed quadratic sums, including cases where
$(d,D/d)>1$. It also enumerates matrices without the odd-$u$ filter and
verifies the parity correction. The expected matrix counts at
$(p,\max G_{ii}\text{ allowed})=(10007,860),(20011,1300)$ are 192
and 48 respectively. These finite caps test matrix counts only. They
are not used as substitutes for the asymptotic or for its eventual
basis-multiplicity argument.

## 7. Formal scope

[ReturnArithmetic](../../lean/GrossCrossings/Directional/ReturnArithmetic.lean)
proves the binary Gram identity, the equivalence between determinant
completion with even last entry and the rank-one square congruence
given a unit form value, and the dual-phase implication
(`dual_phase`, `common_norm`) without a squarefreeness hypothesis.
`parity_total` proves the parity correction for a finite family given
the symmetry of the three weighted counts.

[ReturnEnergy](../../lean/GrossCrossings/Directional/ReturnEnergy.lean)
proves Parseval on $\mathbb Z/d\mathbb Z$, the grouped energy bound
from coefficient masses and a nonzero-fibre multiplicity bound
(`energy_of_multiplicity`), and the combination of the mean and
exceptional spacing terms (`weighted_spacing`). The lattice
correspondence, arithmetic multiplicity estimates, Poisson and Gauss
transformations, rational spacing count and asymptotic conclusions of
these two notes still use paper proofs.

The [low-frequency theorem](../../lean/GrossCrossings/Directional/ArrivalLow.lean)
also proves the complete cancellation in Section 2 for every odd $d>1$
and every unit $p$ modulo $d$. The formal proof uses unit actions and
orthogonality. The [exponent check](../../lean/GrossCrossings/Directional/ReturnExponent.lean)
checks the strict choice of $\eta$, including its dependence on $\beta$,
and the passage from the stated error budgets to a power saving.
See the [guide](shape-guide-v19.md) for the independent arithmetic replay.
