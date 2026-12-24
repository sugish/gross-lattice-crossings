# How many independent marks force the transition at $2/e$?

A test of any $m-h$ coordinates can miss a change in the exponential
growth of the factorial moments. An explicit family moves the transition
from $2/e$ to $(2/e)e^{-\alpha}$ when $h\log m/m\to\alpha$. The law of
the lattice stays fixed, and every tested tuple has exactly the usual
independent uniform distribution conditional on that lattice.

## 1. Model and conclusions

Use the [three-dimensional experiment](three-guide.md) with zero translation.
Let $q_i$ be the odd primes in increasing order, $1\le i\le m$,
$M=2^{m-1}$, $\kappa_3=4\pi/3$, $u=(x/(\kappa_3 M))^{1/3}$ for fixed
$x>0$. The lattice $L$ has covolume one. The reference law given $L$
is uniform product measure on the points of exact orders $q_i$ in
$\mathbb R^3/L$. The number $Y$ of signed sums within distance $u$ of zero
counts opposite signs once. Put
$$
 F_r=\mathbb E (Y)_r,\qquad
 b_i=\frac{q_i^2-1}{q_i^3-1},\qquad B=\prod_{i=1}^m b_i,\qquad
 a_m=M^{-2}B,\qquad S_r=(M)_r a_m,
$$
where $(Y)_r$ is the falling factorial. Stars denote the reference law.
Take Haar lattices or either arithmetic shape sample of
[the transfer theorem, §§1 and 4](three-transfer.md), with its effective
equidistribution input and range (7) in the arithmetic case.
The arguments use the following facts from
[the joint minima law](three-minima.md), [the moment law](three-law.md),
[the critical expansion](three-window.md) and
[their transfer](three-transfer.md). Write $t=\lambda_2(L)$.
For $v=u$ times a fixed positive constant or $v=2q_m u$,
$$
 \Pr(t\le v)\sim v^6/(2\zeta(3)).
$$
For $2^{r-1}/(m\log m)\to\lambda\in(0,\infty)$ put
$g=\log(\lambda e/2)$. Then
$$
 m^{-1}\log F_r^*\to\max(0,g),\qquad m^{-1}\log S_r\to g. \tag{1}
$$
The second limit also follows from the prime number theorem as in
[the selection argument, §1](three-selection.md). Below $2/e$,
$F_r^*=x^r+O(e^{-cm})$ for some $c>0$. We use the critical expansion
at $2/e$ only to compare the coefficients there.

**Theorem.** Suppose $1\le h=h_m<m$ and
$h\log m/m\to\alpha\in[0,\infty)$. Require any $m-h$ marks to be
jointly independent and uniform given $L$. The joint law may vary with
$m$. We do not require consistency of different rows of this array.

1. If $\alpha=0$, every such law satisfies
   $\limsup m^{-1}\log F_r\le\max(0,g)$, interpreting $\log 0=-\infty$.
   Equality as a limit holds if the conditional law dominates
   $e^{-o(m)}$ times the reference law uniformly in $L$.
2. For every $\alpha$ there is a single rule, independent of $x,r$,
   dominating half of the reference law, with
   $$
        \lim m^{-1}\log F_r=\max(0,g+\alpha). \tag{2}
   $$
   For $x\ge1$ the same construction gives the finer formula
   $$
        F_r=(1+o(1))F_r^*+
        (1+o(1))\frac{h!\,S_r}{2\zeta(3)\kappa_3^2}. \tag{3}
   $$
   The cutoff $1$ is an arbitrary fixed calibration for the rule.
   For example, even $h=1$ changes the exceptional coefficient at
   $x=1$ when $S_r$ stays bounded away from zero.
3. For the perfect score the **largest** possible amplification at
   exponential scale is exactly $\alpha$. Every such law satisfies
   $$
       \limsup m^{-1}\log\big(\Pr(Y=M)/a_m\big)\le\alpha,
   $$
   and the rule of part 2 has limit $\alpha$.
   In fact for any fixed $x$ there is also a law with $h=1$
   and $\Pr(Y=M)=0$ for all sufficiently large $m$, if the lower
   domination condition is dropped.

Thus for laws with a fixed positive independent component the scale
$m/\log m$ is sharp for stability of the **rate**. Part 3 optimizes
the perfect score. Whether a different rule could produce faster
growth in (2) through intermediate scores is left open.
These are statements about random markings of arithmetic or Haar
lattices. A predetermined arithmetic section needs its own proof.

## 2. A finite construction with unequal probabilities

Choose a saturated plane $V$ in $L$, meaning a rational plane with
plane lattice $L\cap V$. Record the set $S$ of coordinates outside its
subtorus. The product law gives $S$ probability
$$
       B\prod_{i\in S}w_i,\qquad w_i=\frac{1-b_i}{b_i}
                  =\frac{q_i^2}{q_i+1}\ge 2i.
$$
Indeed the plane lattice extends to a basis. It contains $q_i^2-1$
nonzero residue vectors of the $q_i^3-1$ available. The inequality
uses $q_i\ge2i+1$.

For $h\ge1$ set $D_h(0)=1$ and
$$
      D_h(s)=(-1)^{s+h-1}\binom{s-1}{h-1}\quad(s\ge1).
$$
Replace the probability of $S$ by
$$
            B\left(\prod_{i\in S} w_i + h!\,D_h(|S|)\right). \tag{4}
$$
Keep the product conditional distribution within each pattern.

**Preservation of marginals.** Pascal's identity gives
$D_h(s)+D_h(s+1)=D_{h-1}(s)$ for $h\ge2$, including $s=0$, and
$D_1(s)+D_1(s+1)=0$. Each unobserved coordinate sums the two adjacent
entries. Thus the correction cancels on every cylinder leaving at
least $h$ coordinates unobserved. This includes normalization. Given
the pattern, the observed marks have a product law depending only on
the observed part of that pattern, so the same cancellation holds for
the actual point marginals.

**Positivity and size.** For $s=|S|\ge1$,
$$
 h!|D_h(s)|\le s!,\qquad \prod_{i\in S}w_i\ge 2^s s!.
$$
For $s\ge h$ the first ratio to $s!$ is $h/(s(s-h)!)$, and it vanishes
for $0<s<h$. The relative change on nonempty $S$ is at most $2^{-s}$.
The empty pattern gains $h!B$. This proves positivity and domination
by half the product law.

The special case $h=1$ uses the alternating direction characterized by
[Natarajan, Ramachandra and Tan, Theorem 9 (2022)](https://arxiv.org/pdf/2211.01596#page=6).
For related extremal questions with a **common** marginal, see
[Peled, Yadin and Yehudayoff (2007, revised 2011)](https://arxiv.org/abs/0801.0059)
and [Berend, Ernst, Kontorovich and Kumar (2024)](https://arxiv.org/abs/2407.18688).
Here the probabilities vary with the prime. The point of (4) is to
change the probability of a geometric incidence while retaining
control of **every other pattern** for a growing deficit.
For a larger finite gain see the separate
[sharper amplification](three-amplification-v17.md).

## 3. Proof of the rate and the coefficient

First, under any allowed law the conditional probability of an individual
tuple is bounded above by the reference probability of its projection
onto the last $m-h$ coordinates. The full density ratio is therefore
at most $\prod_{i\le h}(q_i^3-1)$. Its logarithm is $o(m)$ if
$\alpha=0$, by $q_m=O(m\log m)$. Integrating the nonnegative statistic
and applying (1) proves part 1, including its lower bound under
domination. More generally two-sided density bounds $e^{\pm o(m)}$
suffice for the rate without any independence hypothesis.

For the construction put $u_0=(\kappa_3 M)^{-1/3}$ and
$E=\{t\le u_0\}$. On $E$ use (4) with the plane spanned by two
independent vectors of length at most $u_0$. For large $m$ this
plane is unique since three independent vectors of such lengths
would have determinant less than one. Off $E$ use the product law.
Arbitrary initial rows may use the product law everywhere.

Whenever $t\le\min(u,u_0)$ all sums in the plane hit. Indeed rounding
the coefficients along two independent vectors of length at most $t$
leaves a remainder of length at most $t$. The plane need not be
generated integrally by these two vectors for this bound. It follows that
$$
 \tfrac12 F_r^*+ h! B (M)_r\Pr(t\le\min(u,u_0))
 \le F_r\le
 \tfrac32 F_r^* + h! B (M)_r\Pr(E). \tag{5}
$$
Both probabilities here are asymptotic to positive constants times
$M^{-2}$. Also $\log(h!)/m\to\alpha$. This follows from
$h\log h-h\le \log(h!)\le h\log h$ and
$(h/m)\log(h/m)\to0$. Equation (1) now gives (2).

For (3) observe that a nonempty outside pattern contributing even one
hit on $E$ must be large. Orthogonal projection onto the normal line
takes $L$ to a cyclic group of spacing $1/A$, where the plane covolume
$A$ is at most $u_0^2$. This spacing follows by completing a saturated
plane basis. Modulo the spacing, a signed sum in the normal direction
is a sum of nonzero fractions of distinct prime denominators $q_i$,
$i\in S$. Reducing at any of those primes shows it is nonzero and its
distance from zero in units of the spacing is at least $q_m^{-|S|}$.
Consequently
$$
 q_m^{-|S|}\le u A\le u u_0^2= x^{1/3}/(\kappa_3 M).
$$
Thus $|S|\gg m/\log m$. The entire contribution of the corrections on
nonempty patterns is $O(e^{-c'm/\log m}F_r^*)$ by §2. If $x\ge1$, the
empty pattern contributes the exact increment $h!B(M)_r\Pr(E)$. This
proves (3). In particular for $\alpha>0$ at the shifted critical ratio,
$x\ge1$, we have
$$
 F_r=(1+o(1))\left(x^r+\frac{h! S_r}{2\zeta(3)\kappa_3^2}\right),
$$
including sequences on which the two terms exchange dominance.
The joint total variation distance from the reference is at most
$\Pr(E)=O(M^{-2})$.

## 4. Sharp exponential bound for perfect scores

Put $R=2q_m u$. A strict majority permits two hits differing only at
coordinate $i$ for each $i$. Their difference gives a lift of the
doubled mark of length at most $2u$. Multiplication by $q_i$ and
oddness show that every mark lies in the subtorus of
$V=\operatorname{span}(L\cap\overline B_R)$, as in
[the majority lemma](poisson-plane-majority.md#1-a-finite-obstruction).
For large $m$ this span has dimension at most two. If its dimension is
two, the last $m-h$ marks belong to that plane with probability
$\prod_{i>h} b_i$ conditional on the lattice. The probability of the
shape event is $O(R^6)$. If its dimension is one, the corresponding
conditional probability is $\prod_{i>h} (b_i/(q_i+1))$. This product is
$e^{-(2+o(1))m\log m}=o(a_m)$ even without a shape factor. Dimension
zero is impossible for a hit majority. Therefore
$$
 \Pr(Y=M)\le\Pr(Y>M/2)
 \ll q_m^6 a_m\prod_{i\le h} b_i^{-1}+o(a_m).
$$
The logarithm of the product is at most
$h\log(q_m+1)=\alpha m+o(m)$. The event $t\le\min(u,u_0)$ in (5)
gives the matching lower bound $h! B\Pr(t\le\min(u,u_0))$ for the
constructed perfect-score probability.

For extinction at a fixed $x$ and $h=1$, whenever $V$ has dimension
one or two use (4) with a **minus** sign in front of the correction,
taking the actual subtorus inclusion probabilities in place of $b_i$.
For a line these probabilities are smaller, so all the positivity
bounds still hold. The empty pattern now has probability zero.
Keep the reference law if $\dim V=0$. The same cylinder calculation
applies. No strict majority survives. This does not by itself determine
the rate of all lower scores under this different marking rule.

## 5. An arithmetic test on short planes

Here is a different experiment where a moving congruence question
arises even on a region with a simple geometry. Work in the unscaled
integral Gross lattice for congruences and in the normalized lattice
for lengths. Assume $q_m<p$. At each odd $q_i$ sample independently
and uniformly from nonzero vectors with norm zero modulo $q_i$,
then divide by $q_i$ to obtain the point. This law has different
one-coordinate marginals from those in the theorem.

On $E_x=\{t\le u\}$, use the saturated short plane and let $D$ be
the determinant of its integral binary Gram matrix. For large $m$
the plane equals the span in §4 because $R<1$. Thus on $E_x$
a perfect score is **equivalent** to every mark lying in that plane.
The two directions follow from rounding and the coordinate flips.
With $\chi_q$ the quadratic character extended by $\chi_q(0)=0$,
the ratio of the two conditional perfect-score probabilities is
$$
 \frac{\Pr_{\rm cone}(Y=M\mid E_x)}{\Pr_*(Y=M\mid E_x)}
 =
 \mathbb E\left[
 \prod_{i=1}^m
  \frac{q_i^2+q_i+1}{(q_i+1)^2}
  (1+\chi_{q_i}(-D)) \ \middle|\ E_x\right]. \tag{6}
$$

Indeed the ternary determinant $4p^2$ is nonzero at $q_i$, and the
saturated plane reduces to a genuine plane. A nonsingular conic over
$\mathbb F_q$ for odd $q$ has $q+1$ projective points. For a direct
count, diagonalize to $aX^2+bY^2+cZ^2$. The sets of values of $aX^2$
and $-c-bY^2$ each have size $(q+1)/2$, giving a point with $Z=1$.
Of the $q+1$ lines through it exactly one is tangent and each other
line gives a different second point. The plane restriction has rank at
least one since a totally isotropic plane cannot fit inside its
one-dimensional orthogonal complement. In rank one there is a single
projective zero. In rank two diagonalization gives $1+\chi_q(-D)$
zeros, the same formula as in rank one. Dividing by $q+1$ and then
by $b_i$ proves (6). For background see the
[classical conic incidences](https://arxiv.org/abs/0911.2018).

For a uniform projective line at one prime, the mean local factor
in (6) equals one, since each of the $q+1$ points lies on $q+1$
of the $q^2+q+1$ lines. For the actual plane the same integer $D$
appears at every prime. With $P=\prod q_i$, $\chi_d=\prod_{q\mid d}\chi_q$
and $\rho_d=\prod_{q\mid d} q/(q^2+q+1)$, the ratio tends to one
**if and only if**
$$
  \sum_{1<d\mid P}
   \big(\mathbb E[\chi_d(-D)\mid E_x]-\rho_d\big)
   = o\left(\prod_{q\mid P}(1+\rho_q)\right).
$$
This follows by expanding both products, since the scalar in (6)
is $\prod_{q\mid P}(1+\rho_q)^{-1}$. This average is open here.
It concerns the selected short-plane region only. Further estimates
would be needed for the rest of the population and for intermediate
scores.

## 6. Checks and formal scope

From the repository root run the [finite checks](check_universality_v17.py)
using Python 3.9 or later.

~~~sh
python -B -O paper/directional/pairs/check_universality_v17.py
~~~

For the first $m=2,\ldots,9$ odd primes and $1\le h<m$ this checks all
7,172 patterns and 83,644 observed cylinders across 36 laws. It also
checks 16 extinction laws and the conic count for the sum of three
squares on 2,529 projective lines over nine prime fields. These finite
checks do not test an asymptotic law.

[WindowMarks.lean](../../../lean/GrossCrossings/Directional/WindowMarks.lean)
uses zero-based indices and $d=h-1$. Its finite results include
cylinder cancellation, nonnegativity, normalization and the bound
for the change of a nonnegative mean after subtracting the empty-pattern
increment. The factorial rate takes $h/m\to0$ and $h\log h/m\to\alpha$.
The theorem `shifted_rate` derives the new rate from the two rates (1)
and the constant-factor sandwich obtained from (5).

[WindowUniversality.lean](../../../lean/GrossCrossings/Directional/WindowUniversality.lean)
proves the comparison in part 1 for finite samples, including the
unchanged-marginal bound, under $q_i\le m^2$ for the omitted orders
and the given reference rate.
[WindowCoefficient.lean](../../../lean/GrossCrossings/Directional/WindowCoefficient.lean)
proves the finite estimate for scores vanishing on small nonempty
patterns. Given the integrated error bound with a diverging minimum
pattern size, the short-plane coefficient limit and the reference
inputs, it obtains the relative two-term equivalent and the
supercritical coefficient for positive displacement.

[WindowPerfect.lean](../../../lean/GrossCrossings/Directional/WindowPerfect.lean)
proves the upper bound in part 3 in a finite model. Its inputs include
the conditional box probabilities on the retained coordinates, the
implication from a perfect score to membership in these boxes, a bound
on the probability of the plane event and the growth of the last prime.
[WindowLift.lean](../../../lean/GrossCrossings/Directional/WindowLift.lean)
uses [the larger amplification](three-amplification-v17.md) and the
actual odd primes. It proves positivity, total mass one and the
uniform probabilities of specified tuples by summing over their
compatible patterns, with the stated within-cell counts.

The remaining paper arguments include the geometric identification of
the residue cells, the reference rates and arithmetic estimates, the
integration of the sparse error, attainment and extinction for actual
perfect scores, and the conic calculation. The upper bound for perfect
scores does not control every intermediate score.

For the Lean checks run `lake build` followed by
`lake env lean -DwarningAsError=true Audit.lean` in `lean/`.
