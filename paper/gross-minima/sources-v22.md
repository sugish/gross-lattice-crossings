# Short reciprocal sums with one or two moving poles

Checked 28 December 2026. This supplements the
[earlier comparisons](literature-v21.md). We give a moment estimate
adapted from a recent preprint, apply it to the nonzero shifts in
[(G)](gap-covariance-v21.md#1-one-condition), and quantify the loss.
The saving is over counting the **expanded dual terms** separately.
It does not prove (G) or improve the best bound for the recombined
coefficients. No claim of priority is intended.

## 1. A moment on a common short range

The closest input is [Pouly, *Short sums of modular inverses and primes
in arbitrary residue classes*, Theorem 2.1 and proof of (2.3)–(2.7)](https://hexagonmath.org/pdf/2612.09326v1#page=4)
(Hexagon preprint, v1). There the modulus is squarefree, the
multiplier is a unit, the local inverse phases allow small constant
terms, and the centers can be spread over the entire residue circle.
For a moment of order $2k$, let $j=k$ with zero twist or $j=k-1$
with a linear twist fixed for each multiplier. For $j\ge2$ the length
there can range from $q^{1/j}$ to $q^{1/2+1/(2j)}$.

We use a shorter common range for all the centers. This removes the
need for the large sieve in counting collisions of dilates. We allow
Dirichlet character factors, unrestricted multipliers and a second
reciprocal with a moving shift. Here is a proof, independent of the
validity of other results in the preprint.

**Proposition.** Let $q\ge 2$, $1\le L\le X=o(\sqrt q)$ with $L$ an
integer, and let $\nu=1$ or $2$. Take fixed Dirichlet characters
$\chi_i\bmod q$, including possibly the principal character, extended
by zero. Put $r_1=0$ and for $\nu=2$ let $r_2$ run modulo $q$.
For each label $\lambda=(x_1,\ldots,x_\nu,r_2,\ldots,r_\nu)$ with
all coordinates modulo $q$, take integer centers $s\in[-CX,CX]$
separated by at least $L$ for that label. Here $C$ is fixed. Define
$$
 E_{\lambda,s}=\frac1L\max_{I\subset(s,s+L]}
 \left|\sum_{n\in I}e(\theta_{\lambda,s} n)
 \prod_{i=1}^{\nu}\chi_i(n+r_i)
 e_q\!\left(\sum_{i=1}^{\nu} x_i\overline{n+r_i}\right)\right|.
$$
The maximum is over intervals, $e(t)=\exp(2\pi it)$, $e_q(t)=e(t/q)$,
and the summand vanishes if any inverse is undefined. The twists may
be arbitrary if $\sigma=1$ and must vanish if $\sigma=0$. For fixed
integers $j\ge2$, $k=j+\sigma$, write $V=\lceil q^{\nu/j}\rceil$.
If $V\le L$, then
$$
 \sum_{\lambda,s} E_{\lambda,s}^{2k}
 \lesssim \left(\frac q{\operatorname{rad}q}\right)^\nu
             \frac{q^\nu V}{L^2}. \tag{1}
$$
Here $\lesssim$ allows $q^{o(1)}$ with $j,C$ fixed. Arbitrary subsets
of labels are permitted. In particular the two multipliers can be
nonunits, and the shift need not be invertible.

**Complete moment.** For $b,z\in(\mathbb Z/q)^\nu$ let $F(b,z)$
be the maximum absolute sum on subintervals of $[1,V]$ with summand
$$
 e(v\theta)\prod_i\chi_i(z_i+v)
 e_q\!\left(\sum_i b_i\overline{z_i+v}\right).
$$
Also maximize over $\theta$ if $\sigma=1$, and take zero otherwise.
Writing $P=q/\operatorname{rad}q$, we have
$$
 \sum_{b,z}F(b,z)^{2k}\lesssim P^\nu q^\nu V^{2k}. \tag{2}
$$
First keep a fixed subinterval. When $\sigma=1$ the maximum of the
nonnegative trigonometric polynomial given by the $2k$-th power
is at most $O_k(V)$ times its integral, by the bound on each Fourier
coefficient by the constant term. The integral imposes equality of
the two sums of the $k$ indices as integers.

For two $k$-tuples of indices $v,w$, the average over $b$ requires
$$
 \sum_a(z_i+v_a)^{-1}=\sum_a(z_i+w_a)^{-1}\pmod q
 \quad\text{for every }i
$$
away from the poles. Let $t$ be the product of the primes $p\mid q$,
$p>k$, at which the two multisets of indices agree modulo $p$.
At every other $p>k$ dividing $q$, the difference is a nonzero rational
function modulo $p$, since a pole has nonzero signed multiplicity.
There are at most $2k$ admissible roots. Reducing the conditions to
the distinct primes and using the independence of the $\nu$ coordinates
of $z$ bounds the absolute complete average by
$q^{o(1)}(Pt/q)^\nu$. All character factors are bounded by one.

For each such squarefree $t\mid\operatorname{rad}q$ and each $w$ there are at most
$(k!)^{\omega(t)}(1+V/t)^{k-\sigma}$ choices of $v$. Choose one
matching permutation per prime, then use CRT. With a twist the final
coordinate is fixed by the equality of sums. Enlarging the resulting
numerical sum to all divisors of $q$ and including the
maximum over the twist, the cost before the factor $(P/q)^\nu$ is
at most
$$
 q^{o(1)} V^{k+\sigma}\sum_{t\mid q} t^\nu (1+V/t)^j
 \lesssim V^{2k},
$$
since $j\ge\nu$ for $t\le V$ and $q^\nu\le V^j$ for $t>V$. This
also counts equal multisets. To include the interval maximum, use a
dyadic decomposition and Hölder with logarithmic cost. At each scale
the boxes of index tuples for the separate intervals are disjoint, so
the same majorant for absolute complete averages applies to their sum.
Multiplication by $q^{2\nu}$ proves (2).

**Dilation.** Put $A=\lfloor L/V\rfloor$ and use all units $1\le a\le A$.
There are $\ge A q^{-o(1)}$ of these, by elementary inclusion-exclusion
when $A\ge q^\epsilon$, and by retaining $a=1$ otherwise, for every
fixed $\epsilon>0$. Write $n=u+av$ using all $1\le v\le V$.
For $s<n\le s+L$ all $V$ representations have $|u-s|\le L$.
For fixed $a,u$ the interval condition on $n$ is an interval in $v$.
Factoring out the characters of $a$ and the constant twist gives
the complete-moment coordinates
$$
 b_i=x_i/a,\qquad z_i=(u+r_i)/a\pmod q .
$$

Restrict to $M$ pairs $(\lambda,s)$ with $Y<E_{\lambda,s}\le2Y$.
Let $\rho(b,z)$ count the tuples $(\lambda,s,a,u)$ on this level
with $|u-s|\le L$ yielding these coordinates. Then
$$
 \sum\rho\ll MAL,\qquad \sum\rho^2\lesssim MAL . \tag{3}
$$
Indeed, for a collision fix the first label and center, and $a,a'$.
Equality of the first $z$ coordinates forces $a'u=au'$ over the
integers, since $AX= o(q)$. In the range $|u-s|\le L$ this gives
$O(1+L(a,a')/a)$ choices for $u,u'$. The other label is fixed by
$x'_i=a'x_i/a$ and $r'_i=a'r_i/a\bmod q$. Its center has $O(1)$
choices by spacing. Now sum using
$\sum_{a'\le A}(a,a')\le A\tau(a)$ and $A\le L$.

Averaging the representations and applying Hölder gives
$$
 MY\lesssim \frac{\sum\rho F}{ALV}
 \le \frac{(\sum\rho)^{1-1/k}(\sum\rho^2)^{1/(2k)}
                (\sum F^{2k})^{1/(2k)}}{ALV}.
$$
Using (2) and (3) gives $MY^{2k}\lesssim P^\nu q^\nu/(AL)$,
as desired. The number of labels and centers is polynomial in $q$,
so a logarithmic number of levels suffices after discarding a
negligible tail. This proves (1).

## 2. Application before combining dual vectors

Take the notation of [(G)](gap-covariance-v21.md#1-one-condition)
and restrict to coprime full denominators with $q=DE$ squarefree.
Thus $q\asymp R^4$, $X=R/h\asymp R^{1+\beta}$,
$J\asymp R^{3\beta-1+\varepsilon}$, $0<\varepsilon<2-2\beta$.
Both $J=o(X)$ and $X=o(\sqrt q)$ hold. Fix one block at each
determinant. The [parity Poisson expansion](complete-sums-v21.md#2-the-two-inputs-about-individual-coefficients)
gives, after the normalization $R^2$ and before averaging blocks,
a sum of terms
$$
 c_{w,w'}\, (1-8N|g|/q)_+\, e(n_0g/q)\,K_x(g),\qquad
 K_x(g)=\chi_q(g)e_q(x\bar g),\quad
 x=-\overline4\,(mE^2+m'D^2)\pmod q. \tag{4}
$$
Here $m=Q_C(w)/2$, $m'=Q_{C'}(w')/2$, and $\chi_q$ is the Jacobi
symbol. Indeed the two numerator residues are $g/E\bmod D$ and
$-g/D\bmod E$. At a full denominator the Poisson parameter satisfies
$4M\equiv Q_C(w)\bmod D$, with phase $e_D(-M\bar j/2)$.
This yields (4) also without an invertible diagonal entry.
The sign of $g$ is unrestricted and the unit condition kills $g=0$.

After a Schwartz truncation at $|w|,|w'|\le h^{-1/2}R^\eta$ for
arbitrarily small fixed $\eta>0$, we have $m,m'=o(R^2)$ provided
$2\eta<1-\beta$. The residue $x$ determines both integers by CRT.
Each integer has at most $R^{o(1)}$ representations per fixed block.
For a positive value first divide by the square of the vector content.
Complete the resulting primitive vector to a unimodular basis.
The middle coefficient of the resulting integral binary form of
leading coefficient $m_0$ solves $b^2\equiv-D\bmod 4m_0$, and a
change of second basis vector normalizes $b\bmod 2m_0$. There are
$R^{o(1)}$ such classes by the root count at odd primes for squarefree
$D$ and the bounded root count at two for odd $D$. The discriminant
then fixes the last coefficient. Two bases with the same form differ
by an isometry of the original positive binary form, whose group has
order at most twelve. A shortest vector has at most six possible
images by angular separation, and its stabilizer has order at most two.
The zero value
has just one representation.

Combining the coefficients of (4) for each $x$ gives absolute weights
$u_x$ with $\sum_x u_x\ll1$ and $\max_x u_x\lesssim h^2$, by the
Schwartz bounds $|c_{w,w'}|\ll_A h^2(1+\sqrt h |w|)^{-A}
(1+\sqrt h |w'|)^{-A}$. One may also take the sum of their absolute
values. The discarded tail costs any prescribed negative power of $R$.

### A. Nonzero shifts

For $1\le r<J$ put
$$
 P_{x,y,r}=\frac1X\max_{I\subset[-CX,CX]}
  \left|\sum_{g\in I} K_x(g+r)\overline{K_y(g)}\right|.
$$
The center phase in the product of (4) at $g+r$ and $g$ is constant
in $g$. The two triangular cutoffs cost a bounded factor by partial
summation, including shifts across zero. Use (1) with $\nu=2$,
$\sigma=0$, $k=j$, $L\asymp X$ and a bounded number of intervals
of length $L$ covering $[-CX,CX]$. Allowing weights
from different pairs of blocks at the same $D,E$, Hölder gives
$$
 \frac1J\sum_{1\le r<J}\sum_{x,y}u_x u'_y P_{x,y,r}
 \lesssim \left(\frac{h^4q^{2+2/k}}{JX^2}\right)^{1/(2k)}
 \asymp R^{-(9\beta-7-8/k+\varepsilon)/(2k)} . \tag{5}
$$
The condition $V\le L$ holds for $8/k<1+\beta$. At $\beta=6/7$,
$k=22$ the saving is at least $R^{-27/3388}$ up to subpowers.
This is a bound for moving, distinct reciprocal poles, with both
multipliers summed using the actual norm weights. The complete moment
allows $r$ divisible by some factors of $q$.

### B. The short moving sums

Instead take $\nu=1$, $\sigma=1$, $L=J$, $k=j+1$, with $4/j<3\beta-1+\varepsilon$. Use $E_{x,s}$ from (1) with twist $n_0/q$.
Partition all starts $|s|\ll X$ into $J$ residue classes modulo $J$.
Hölder and (1) give
$$
 \frac1X\sum_{|s|\ll X}\sum_x u_x E_{x,s}^2
 \lesssim\left(\frac{h^2q^{1+1/j}}{JX}\right)^{1/(j+1)}
 \asymp R^{-(6\beta-4-4/j+\varepsilon)/(j+1)} . \tag{6}
$$
The triangular factor again costs a bounded factor. At $\beta=6/7$,
$j=7$ the right side is $\lesssim R^{-1/14}$. For every fixed
$\beta>2/3$ a sufficiently large fixed $j$ gives a power saving.

**Cost of the expansion.** For either (5) or (6) call the upper
bound $R^{-\lambda+o(1)}$. Each normalized block pair contributes
at most $X R^{-\lambda+o(1)}$ to the upper bound for $\mathcal V_J/J$
at this stage. For (6) use Cauchy with the weights $u_x$, then the
[exact moving-sum identity](gap-covariance-v21.md#3-subtracting-the-shift-diagonal)
and discard the subtracted diagonal. For fixed $D,E$ the normalization
by $m_E$ leaves a factor $m_D^2$ after squaring. Summing costs at
most $T^2 R^{o(1)}$ by (1) of the same note. In contrast, the
unconditional bound there from the zero-shift mass and Cauchy is
$\lesssim R^2h^2T^2$. At $6/7$, the stronger of the two displayed
savings still leaves $R^{25/14}T^2$ if the extra $\varepsilon$ in
(6) is ignored, versus $R^{2/7}T^2$ from Cauchy. The target is
$R^{-9/7-\delta}T^2$. Thus the gain must be retained **after**
the dual terms interact, or a different reduction is needed.
Proper denominators, nonsquarefree determinants and shared factors
are outside this application.

## 3. Other routes and the sizes they require

These are comparisons of hypotheses. No result in this section is
needed for (1).

**Complete correlations.** For squarefree odd $q$, a fixed $r$ and
any integer $c$, the complete Fourier sum of
$K_x(g+r)\overline{K_y(g)}e_q(cg)$ is
$\lesssim\sqrt{q(q,r)}$. Indeed, at a prime $p\nmid r$ the quadratic
character has argument $g(g+r)$ with two simple roots. A nonconstant
additive phase has only simple poles, including a possible one at
infinity. Use [Fu–Wan, Theorems 4.5 and 4.6](https://arxiv.org/pdf/1303.3650v3#page=15)
with extension degree one, allowing a constant additive phase by the
multiplicative bound. At $p\mid r$ use $p$, and multiply by CRT.
Interval completion costs a logarithm. Even with $(r,q)=1$ this
gives $R^{2+o(1)}$ against length $X$, a loss of $R^{1-\beta}$,
which is $R^{1/7}$ at the upper endpoint.
[The short trace sum estimate of Fouvry et al., Theorem 1.1](https://arxiv.org/pdf/1508.00512#page=2)
requires length above $\sqrt q$ for the bounded function with bounded
normalized Fourier transform. The two poles do give local independence,
but the incomplete sum is shorter.

* [Fouvry–Kowalski–Michel, Definition 1.2 and Corollary 1.6](https://arxiv.org/pdf/1405.2293#page=4)
  cover complete products of projective translates of a bountiful
  trace function, subject to their normality or additive twist
  conditions. Their sheaf has rank at least two, geometric group
  $\mathrm{SL}$ or $\mathrm{Sp}$ and trivial projective automorphism
  group. Our local inverse phase times the quadratic character has
  rank one. In the related [Fouvry–Kowalski–Michel–Sawin, Theorem 1.1](https://arxiv.org/pdf/2511.09459#page=2)
  on $K(mn)$ at a prime $p$, both lengths must exceed $p^\delta$
  and their product must be at least $p^{3/4+\delta}$. Irreducibility
  and infinite or finite nonsolvable geometric monodromy rule out
  the local rank-one kernel even when the sizes fit.
* [Perret-Gentil, Theorem 2.14](https://arxiv.org/pdf/1609.09334#page=7)
  gives a Gaussian limit for translates of compatible sets in a
  coherent family over finite fields with $\log |I|=o(\log q)$
  and the origin uniform in the field. Here the starts run over a
  proper short part of a composite ring, and at $6/7$ the window
  length is $q^{11/28+\varepsilon/4+o(1)}$.
* [Lin–Michel, Definition 1.1 and Theorem 1.2](https://arxiv.org/pdf/2605.06363#page=2)
  allow $q=q_0q_1$, $q_0$ prime, $(q_0,q_1)=1$, a good
  bounded-complexity trace function at $q_0$ and a bounded normalized
  Fourier transform at $q_1$. The twisted coefficients are those of
  a fixed level-one $\mathrm{GL}_3$ Hecke–Maass cusp form. With
  smoothness parameter $Z\ge1$ their summation length must be at
  least $Z^4 q^2/q_0^2$. For two comparable primes this is already
  $\gg q$, even before identifying the coefficients.

**Large sieves and moving moduli.**

* [Pascadi, Theorem 3, (1.8)–(1.9)](https://arxiv.org/pdf/2404.04239#page=5)
  is a close structural match. The dispersion coefficients group
  $h_1\ell_1-h_2\ell_2=n$ with smooth factors at scale $H_0$ and
  linear twists. The factors $\ell_i$ are coprime of size $L_0$,
  and the level $q_0$ is $\gg L_0^2$. At $H_0\asymp L_0\asymp R^2$,
  $q_0=DE$, $n\asymp X$ and scalar one, the right side of (1.8)
  is $\lesssim\|a_n\|_2^2+X$. The allowed spectral weight parameter
  in (1.9) has scale $q_0/X\asymp R^{3-\beta}$ because $X/L_0=o(1)$.
  This bounds projections onto exceptional Maass forms. To use it
  one would still need a spectral expression for the autocorrelation
  and control of the superposition of linear twists in $A_D,A_E$.
  Simply inserting a single pair of smooth phases loses that dependence.
* [Pascadi, Theorem 1.1 on non-abelian amplification](https://arxiv.org/pdf/2511.08445#page=3)
  treats complete classical Kloosterman sums $S(am,n;c)$ with unit
  $a$, $(m,n,c)=1$, two independent coefficient sequences and lengths
  $M,N\ll c^{1/2+o(1)}$. Its first bound is
  $c^{1-1/700+o(1)}$ times the two Euclidean norms. Testing
  $c=DE$, $M=X$, $N=J$ at $6/7$ gives the full-interval scale
  $\sqrt{cMN}\asymp R^{26/7+\varepsilon/2}$ from Weil and Cauchy
  for individually coprime variables, below $R^{4-1/175}$ since
  $\varepsilon<2/7$. Moreover the kernel in (5) is incomplete.
* [Drappeau, Theorem 2.1](https://arxiv.org/pdf/1504.05549#page=6)
  averages a Kloosterman fraction with a general three-index array
  and two smoothly weighted variables restricted to progressions.
  Its phase contains one inverse. In (5) both inverse arguments must
  differ by the given $r$, and the weights are coupled to the
  determinants defining the modulus.
* [Pouly, *Kloosterman fractions with shifted weights*, Theorem 1.2](https://hexagonmath.org/pdf/2612.08941v1#page=3)
  (Hexagon preprint) allows a reduced class chosen per modulus and
  subinterval maxima. The sampled sequence is common to the moduli
  $q_0\asymp Q_0$, with $J_0=N_0/Q_0\ge1$ and
  $1\le Q_0/M_0\le J_0^s$ for fixed $s\ge2$, subject to the
  further size and location restrictions in (1.3)–(1.4). Taking
  $N_0=X$ and $Q_0\asymp DE$ gives $J_0\asymp R^{\beta-3}=o(1)$.
  The weights in (4) also change with the modulus.
* [Li–Zhong, Theorem 1.1](https://arxiv.org/pdf/2612.05087#page=2)
  obtains oscillation in the **absolute values** of normalized
  complete Kloosterman sums at semiprime moduli $p_1p_2$ for
  almost all primes $p_2\asymp Q$ and primes $p_1\asymp P$ with
  $Q^{b_0}\le P\le Q^{b_1}$, $1/2<b_0\le b_1<1$, subject to (1.1).
  Comparable prime determinants are outside this range.

The next useful test would estimate the moment **with the norm sums
still inside the square**. For example, the diagonal estimate of
[(G)](gap-covariance-v21.md#2-two-unconditional-bounds) already uses
the four-norm energy at one denominator. Moving that energy through
the dilations in (3), instead of taking absolute values in (4), would
address a different loss from the complete correlation estimate.

## Two comparisons for the geometric reductions

The new [short-arc estimate](deep-arcs-v22.md) averages over blocks
with the particular finite Gaussian factors of this problem.
For comparison, Baier, Corrigan, Lynch and Zhao
[(1.1), Corollary 3 and Theorem 4](https://arxiv.org/pdf/2611.38704#page=2)
study a large sieve for moduli given by a fixed integral polynomial
with positive leading coefficient. For quadratics of nonzero
discriminant, the scale up to subpowers is
$Q^3+N+Q^2\sqrt N$ in their notation. Here the obvious polynomial
in the off-diagonal entry would be $ab-u^2$. Its constant term
varies with the diagonals and the scale, and its leading coefficient
has the opposite sign. A bound with a constant depending on the
polynomial would need further uniformity. Moreover the common
input sequence of (1.1) does not encode our two block-dependent
coefficients. The clustering of fractions alone does not determine
the sign of their contribution.

For [repeated characteristic polynomials](edge-v22.md), compare
[Browning, Gundlach and Sawin, Theorem 1.1](https://arxiv.org/pdf/2610.18226#page=2)
and [Habegger, Theorem 1](https://arxiv.org/pdf/2610.34973#page=1).
Both count integral matrices of bounded height with one prescribed
monic polynomial. Habegger's cubic bound is uniform in that polynomial
and gives $O(U^3\log^6 U)$ possible partners at height $O(U)$.
Applying this directly to each source would cost
$O(XU^3\log^6 U)$ with $X=H^3U^3$ as in the edge note. The comparison
there is $XM$ with $M=H^4/U$, so even before logarithms the loss is
$(U/H)^4$. The arguments for (E1) exploit symmetry, shorter
diagonals and a restriction on the difference of the two matrices.
They leave the unrestricted nonsingular case in the critical range
open.
