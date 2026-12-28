# Literature check on moving determinants and moving norms

Checked 28 December 2026. This supplements [the earlier comparison](comparison-v20.md).
The links identify the statements examined. A preprint is cited as a
reported result with its hypotheses. None of the bounds below is an
input to the proof in [the two-coordinate Fourier note](folded-v21.md).
This search does not establish priority.

## 1. A direct application at fixed norms

After reciprocity for coprime full determinants the finite part, up to
separate characters and signs, has kernel on units
$$
 K(D,E)=e_q(mE\overline D+m'D\overline E),\qquad q=4|g|.
$$
Here $g$ is the lifted gap, $m,m'$ are the dual half norms, and the
factor four is for a parity class. The two other phases and the
conditions on $D,E$ are described in [§3 of the Fourier note](folded-v21.md#3-reciprocity-and-separation-of-the-real-phase).

**Fixed-norm bound.** With counting measure on the unit group,
$$
 \|K\|_{2\to2}\ll_\epsilon q^{2/3+\epsilon}(q,m,m')^{1/3}.
$$
For squarefree $q$ the exponents $2/3,1/3$ may both be replaced by
$1/2$ in the corresponding bound. This latter version applies to the
odd part when it is squarefree, with bounded factors at two if $v_2(q)$
is bounded.

Indeed, multiplicative characters diagonalize the kernel, giving
complete mixed sums with rational phase $f(x)=mx+m'/x$. By CRT it
suffices to treat $p^a\Vert q$, with an extra unit in both coefficients.
First divide out $p^b=(p^a,m,m')$. If $b=a$ use the trivial bound.
Otherwise the sum vanishes unless the character descends to $p^{a-b}$,
in which case multiply the descended sum by $p^b$. At least one
coefficient is now a unit. In
[Cochrane–Granville, (1.3)–(1.5) and Theorem 1.1(i)](https://arxiv.org/pdf/2604.02614#page=2)
take their multiplicative argument $x$ and the divided rational phase.
Its reduction is nonconstant, and their degree parameter is at most
three. This gives $O(p^{2(a-b)/3})$, including $p=2$ with a different
constant. At exponent one (1.4) gives $2\sqrt p$. Multiplying the local
bounds proves the claim. A Jacobi character of $E/D$ only permutes the
characters. The bound concerns the finite kernel on residue classes.
Repetitions in actual determinant intervals still have to be counted.

For an array indexed by $(D,m)$, applying this bound separately to
each norm pair can cost the number of admissible partner norms in a
row, by Cauchy–Schwarz. At top gap scale both the norm range and the
modulus can have order $R/h$. A square-root gain for a fixed pair
therefore need not survive summation. The [folded estimate](folded-v21.md#4-the-fourier-operator-and-the-cost-of-folding)
keeps both coordinates, with operator norm $q$ independent of that
row degree.

## 2. Which complete Kloosterman estimates might help?

Here is a diagnostic calculation. Fix $m'$ and take an inner product
of two rows $(D,m),(F,n)$ over **all** unit columns $E$. The sum is
$$
 \sum_{E\bmod q}^*
 e_q\big((m\overline D-n\overline F)E+m'(D-F)\overline E\big).
$$
When one coefficient is a unit, rescaling gives the classical
Kloosterman sum with product parameter
$m'(m+n-mF/D-nD/F)$ modulo $q$. For $m=n$ this becomes
$-m'm(D-F)^2/(DF)$. Completing in the column variable thus leaves a
rational function of the ratio, with two inverse directions, and a
special diagonal. A restricted-column norm may be bounded by the
corresponding complete-column norm, but individual incomplete sums
cannot simply be replaced by complete ones.

* [Pouly, *Kloosterman sums at ratios over long intervals*, Theorem 1.1](https://hexagonmath.org/pdf/2612.05086v2#page=2)
  (Hexagon v2, 20 December 2026) reports a power saving over the
  complete operator norm for the **normalized classical Kloosterman
  sum** at $ax/y$, $a$ a unit. Both intervals may be translated and
  have lengths at most $q^{5/8-\epsilon}$ at arbitrary modulus.
  [Theorem 2.1(1) of the companion preprint](https://hexagonmath.org/pdf/2612.05525v1#page=4)
  (21 December) gives $q^{2/3-\epsilon}$ when the product of exact
  prime-power factors with exponent at least two is
  $\le q^{1/3-\epsilon}$. For $q\asymp R/h$, the determinant length
  $B=R^2 h$ fits the first range when $\beta>11/13$, and the second
  when $\beta>4/5$, with sufficiently small $\epsilon$. The length
  fits near the proposed endpoint. The displayed product parameter
  above and the moving weights remain outside this substitution.
* [Dunn–Kerr–Shparlinski–Zaharescu, (1.6)–(1.7), Theorem 1.7](https://arxiv.org/pdf/1908.10143#page=8)
  treat two independently weighted dyadic variables of lengths
  $M,N\le q/2$ at a prime $q$, summing over roots $x^2=amn\bmod q$
  with a fixed nonzero additive frequency and $a$ a unit.
  This is a bilinear estimate for complete Salié kernels. The
  square-root parameterization is pertinent to [common-factor
  lifts](cross-v20.md#3-what-is-saved-unconditionally). One would
  still have to free the two arguments of that local kernel from
  the other CRT components and control their support mod $q$.
* [Shparlinski, Theorems 1.1–1.2](https://arxiv.org/pdf/1710.02777#page=2)
  treats three interval variables against a **double** Kloosterman
  sum in two complete unit variables. Only one interval carries
  arbitrary bounded coefficients, supported on units. The second
  theorem allows a modulus-dependent sequence for almost all moduli.
  In our row inner product the two entries $E$ and $\overline E$
  are coupled, so there are no two independent complete variables.

## 3. Fractions, local sums and the danger of averaging a square

The following comparisons distinguish free numerators from free
two-variable arrays.

* [Pouly, *Kloosterman fractions with a moving numerator*, Theorem 2.1](https://hexagonmath.org/pdf/2612.05557v2#page=4)
  (Hexagon v2, 21 December 2026) allows separated bounded weights,
  $X^{0.999}\le Q\le X^{1.0005}$,
  $X^{0.9995}\le N\le X^{1.0005}$, and numerator
  $a(\lfloor\xi q\rfloor+c)$ at modulus $q\sim Q$,
  $0\le\xi\le1$, $1\le|a|\le X^2$, $(q,a)=1$,
  $|c|\le X^{0.004}$. The reduced denominator of
  $(\lfloor\xi q\rfloor+c)/q$ must exceed $X^{0.00125}$.
  Neither $mE$ nor $m'D$ is confined to such a strip as the two
  blocks vary.
* [Pouly, *Kloosterman fractions with a free numerator*, Theorem 2.1](https://hexagonmath.org/pdf/2612.06619v2#page=4)
  (Hexagon v2, 23 December) is closer. For a common sequence on
  $n\sim N$ it bounds the root sum of squares over $q\sim Q$ of the
  maximal reciprocal sum $\sum_{n\in I,(n,q)=1}b_ne_q(a/n)$.
  The numerator and subinterval may depend on $q$. With reduced
  denominator at least $D_0$, the factor over
  $\sqrt{QN}\|b\|_2$ is, up to subpowers,
  $Q^{-1/80}(Q/N)^{1/5}+N^{-1/34}+D_0^{-1/2}$.
  Even for a single reciprocal term, using the ambient $N\asymp R^2$
  instead of a translated length $B$ can lose
  $\sqrt{N/B}=R^{\beta/2}$ relative to Cauchy on that short support.
  The displayed estimate itself contains $R^{-1/17}$. At $\beta>1/2$
  this direct use gives no saving over that comparison. The theorem
  also retains the same sequence across moduli.
* [Wright, *Trilinear Kloosterman fractions I*, Theorem 2.1](https://arxiv.org/pdf/2604.25177#page=4)
  keeps a common factor $R_0$ of denominators $nR_0$ in a trilinear
  estimate with three separate coefficient sequences, $M\ll N^2$
  and polynomially bounded $R_0$ in $M$. This is useful for the
  fixed-factor aspect of the lift problem. A second reciprocal
  direction and a norm attached to its own denominator are still
  present here.
* [Browning–Haynes, Theorem 2](https://arxiv.org/pdf/1204.6374#page=2)
  average squares of incomplete reciprocal sums with a fixed unit
  numerator, one prime modulus and disjoint intervals of comparable
  lengths. Here changing $D,E$ changes the modulus and the numerator.
  [Korolev, Theorem 1](https://arxiv.org/pdf/1604.02300#page=1)
  allows a linear twist on an interval of length at most $\sqrt q$
  with unit reciprocal coefficient, requiring length at least
  $\max(\operatorname{rad}(q)^{15},\exp(900(\log q)^{2/3}))$.
  This cannot cover even the squarefree case of the gap modulus, and
  there is no Jacobi factor in that sum.

**A specific resonance.** [Ding–Li–Zhang, Theorem 1.1 and (3)](https://hexagonmath.org/pdf/2612.05466v1#page=2)
(Hexagon v1, 21 December 2026) report a counterexample to the
Friedlander–Iwaniec *averaged* conjecture. For an odd prime $p$,
$H_0=\lfloor p^{1/3}\rfloor$, $K_0=\lfloor\sqrt p\rfloor$,
$$
 \sum_{t=1}^{H_0}\left(\frac t p\right)
       \sum_{k=0}^{K_0-1} e_p(4k^2\overline t)
 =\left(1-i\left(\frac{-1}p\right)\right)p^{2/3}+O(p^{1/2}).
$$
The scale is $K_0\sqrt{H_0}$. A dual ray $w=kw_0$ also contributes
a square $k^2$ in a reciprocal phase. This gives a concrete reason
to isolate resonances before asking for another square root by
averaging over that ray. The example has one prime modulus, a fixed
coefficient and different lengths. It neither contradicts
[(S) for one variable](cross-v20.md#5-conditional-estimate-for-separated-frequencies)
nor supplies a lower bound for the full Gross sum.

## 4. Two moving forms, determinants and inhomogeneous lattices

* [Matthiesen, Theorem 1.1](https://arxiv.org/pdf/1106.4690#page=4)
  handles correlations of representation functions of fixed primitive
  positive definite binary forms along affine linear forms with
  bounded linear coefficients and no pairwise affine dependence.
  Two evaluations at the same argument fail that independence test.
  In our norm comparison the discriminants also grow with $R$.
* [Leung–Young, Theorem 1.1](https://arxiv.org/pdf/2511.19303#page=2)
  estimates a shifted convolution over positive definite half-integral
  binary matrices $M_2=M_1+Q$ with a fixed nonzero shift and the
  normalized Fourier coefficients of a fixed degree-two Siegel cusp
  form. For the specified Poincaré-series test the bound is
  $O_{Q,F,\phi,\epsilon}(N^{5/2+\epsilon})$ on the $N^3$ scale.
  This suggests grouping by matrix difference. Here the shift can
  grow, the test shrinks anisotropically, and no such cusp-form
  realization of the coefficients in (F1) has been established.
* [Ganguly–Guria, Theorem 1.1](https://arxiv.org/pdf/2508.14793#page=2)
  counts $ad-bc=r\ne0$ with four independent variables and a fixed
  smooth weight on each variable scaled by $X$ in $[X,2X]$.
  Repeating one off-diagonal variable imposes a further equation.
  In the gap identity $jE-kD=g$ the varying multiplicities and phases
  also depend on both determinants.
* [Kim–Oh, Theorem 1.1 on determinant values](https://arxiv.org/pdf/2607.18038#page=2)
  requires an algebraic-entry lattice in the full matrix space whose
  determinant set lies in no multiple of $\mathbb Z$. Their
  [signature $(2,2)$ result, Theorem 1.1](https://arxiv.org/pdf/2607.18037#page=2)
  likewise requires a Diophantine lattice that is not determinant-rational.
  The integral symmetric family here lies on the arithmetic side of
  precisely this exclusion. The intervals there are fixed.
* [Marklof, Theorem 1.8 and §1.12](https://arxiv.org/pdf/math/0210197#page=2)
  treats shifted sums of two squares under rational independence of
  $1,\alpha,\beta$ and a Diophantine condition on $\alpha$, and
  describes failure for rational shifts. The parity shifts here
  are rational. [Ghosh–Kelmer–Yu, Theorems 1.2 and 1.4](https://arxiv.org/pdf/1911.04739#page=4)
  allow a fixed rational shift for almost every nondegenerate
  indefinite form in dimension $n\ge3$, with nested target measure
  $ct^{-\kappa}$, $0\le\kappa<n-2$. Their separate second-moment
  identity averages on a congruence cover with Haar measure. Such a
  generic statement gives no uniform estimate on this discrete family.

## 5. Next test

For the coprime full denominators the critical question in (F5) of
[the Fourier note](folded-v21.md#5-exponents-and-limits) is whether the
operator has smaller norm on the actual folded coefficient arrays.
The complete mixed-sum bound in §1 gives a control case with fixed
norms. A useful two-variable extension would retain a saving after
summing the norm pairs, with the quadratic-ray example in §3 tested
separately. Common factors, proper denominators and the aggregate over
the short prime intervals are additional requirements for the
[original asymptotic](diagonal-v20.md#6-what-remains).

## 6. A numerical test of the scale in a separated model

The [completion argument](complete-sums-v21.md) leaves small quotients
and large gaps at $\beta=4/7$. Write $M=R^2$ here. The determinants
are in intervals of length $B\asymp M^{5/7}$ at height $M$, and the
top gap has size $G\asymp M^{11/14}$. First try a simpler problem
with separated weights and a fixed integer $\vartheta$:
$$
 \sum_{(D,E)=1}\sum_{g\asymp G}
  \alpha_E \beta_D \nu_g\,e_D(\vartheta g\overline E),
 \qquad (D,\vartheta)=1.
$$
Here the elementary completion in
[Pascadi, Lemma 3.1, with $C=1$](https://arxiv.org/pdf/2611.34917#page=13)
gives an operator bound $M^{1+o(1)}$ times the three sequence norms
in $\ell^2$. One uses the second alternative of the minimum, since
$G<M$. Relative to the full interval Cauchy bound
$B\sqrt G=M^{31/28+o(1)}$ this saves a power. Smaller supports
could change that comparison. The first term alone in the bound of
[Wright II, Theorem 2.1](https://arxiv.org/pdf/2608.27732#page=2)
is at least of order $\sqrt G M^{7/8}$, larger than $B\sqrt G$.

At full coprime denominators the actual dual phase instead contains
$e_D(-\overline 4 m E\overline g)e_E(-\overline 4 m'D\overline g)$.
The two norms move with the two blocks. The inverses of the gap
are taken at two moduli, and the Jacobi factors also vary. The
comparison does not convert this expression into a separated sum
with controlled norms. Equations (C5)–(C7) do allow completion on
one side after squaring. The [two-square calculation](completion-barrier-v21.md)
quantifies the loss from separating the two sides.

## 7. Fractions in moving windows

[Jutila, Theorem 1](https://doi.org/10.1007/s11139-007-9031-y)
controls a mean square for rational numbers in short intervals by
integrating over a continuous center. Our [individual grid estimate](short-partners-v21.md)
samples the center at $j/D$ for a given $D$. At the largest gap the
interval length in the fraction coordinate is $O(X/R^4)=o(1/D)$.
Spacing alone does not transfer that integral estimate without loss.
We count nonzero products $t(E-D)$ modulo $D$ and then introduce
the source energy.

[Boca–Siskaki](https://arxiv.org/abs/2109.12744) compute limiting
pair correlations under coprimality or progression conditions on
the denominators. [Chahal–Chatterjee–Chaubey](https://arxiv.org/abs/2507.00228)
study denominators in progressions subject to a power-free condition.
The family here has multiplicity given by the number of primitive
blocks of a prescribed determinant in a shrinking relative interval.
The [critical-width argument](critical-width-v21.md) uses the full
source energy on subsets with specified small prime divisors.
These are distinctions in the questions and weights. They do not
establish priority for the estimates.
