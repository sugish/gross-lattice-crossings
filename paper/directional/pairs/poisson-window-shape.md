# The critical window seen through a lattice shape

**Question.** If we sample one ordered tuple of distinct hits, how often does it come from a lattice with a short direction? Can the answer locate the transition in the growing moment?

In the [whole-surface experiment](poisson-fiber-law.md#1-result), write $H$ for the factorial moment in the unit window. The probability that the shortest length is at most **twice the test radius**, after weighting by the number of tuples, is
$$
                     1-H^{-1}+o(1).
$$
Thus a limiting moment of two splits the mass equally. There is also a smaller population just above twice the radius. In the two extremal prime lists its logarithmic distance from that endpoint has an exponential law on a scale $1/(r-3)$, even when the rounded moments oscillate.

If we keep **all** lengths above two, the ordinary contribution survives. The exponential component becomes visible there at a [second location](#removing-the-upper-cutoff-gives-a-second-transition), earlier by about $3.444\log r$ inputs to leading order.

The input on arithmetic and geometric errors is [specified below](#what-lean-checks). The results deal with the sampling of **planes** and the associated Haar model. They do not describe a uniformly chosen pair of maximal orders.

## One product and two scales

Choose an area-one planar lattice with Haar shape. In its torus take independent uniform points of exact, pairwise coprime orders $N_i\ge3$ and a common translation of order dividing two, independent of the points given the shape. Take the signed sums up to global reversal. Write
$$
 M=2^{m-1},\quad u=(\pi M)^{-1/2},\quad z=s/u,\quad
 Y=\#\{\text{labels with distance at most }u\}.
$$
Here $s$ is the shortest nonzero length. Write $H=\mathbb E(Y)_r$ and $B(a)=\mathbb E[(Y)_r\,;z\le a]$, using the falling factorial. Under the tuple-weighted law the CDF is $B(a)/H$. Sampling a lattice conditional on $Y\ge r$ would give different weights.

Put $w=2^{r-1}$ and $n_i=N_i/\gcd(2,N_i)$. The parameters are
$$
 \psi(n)=n\prod_{p\mid n}(1+1/p),\qquad
 T=\frac{1}{M}\prod_i\left(1+\frac{w-1}{\psi(n_i)}\right),\qquad
 Q=\frac{6}{\pi^2}T,\qquad D=\frac{r}{r-3}Q.
$$
A sign can be reversed without changing the vertical coordinate exactly when twice that coordinate vanishes. The [local probability](poisson-fiber-inputs.md#1-free-signs) is $1/\psi(n_i)$. Each such sign multiplies the count of unrestricted choices for the other $r-1$ rows by $w$. This gives the product, with the all-free case and collisions handled separately.

Take $m\to\infty$ with integer $r$ and
$$
 \frac{w}{m\log m}\to d_*,\qquad
 f(d_*)=\log 2,\qquad f(d)=(1+d)\log(1+d)-d\log d.
$$
The unique positive root is $d_*\simeq0.29381537334$. For the maximal lists $U=(4,3,5,\ldots,p_m)$ and $O=(3,5,\ldots,p_{m+1})$, each factor is $(p+w)/(p+1)$ with primes starting at 2 and 3, respectively. The prime number theorem gives the limit $f(d)-\log 2$ for $(\log D)/m$ when the ratio tends to $d>0$. The first term comes from $\int_0^1\log(1+d/x)\,dx$, the second from the sign count. This determines the leading position. **At equality the leading scale loses the size of the excess.** Retain the finite product.

For fixed $r\ge5$ let $\mu$ be the unique zero of the linear interpolation of $\log D$ between positive integer sample sizes. Each added prime multiplies $D$ by $(p+w)/(2(p+1))$. These factors decrease, and the factor near the crossing tends to
$$
 e^{-\theta}=(1+d_*)/2\simeq0.64691,\qquad
 \theta=\log2-\log(1+d_*)>0.
$$
Take $m=\lceil\mu\rceil+j$ with fixed integer $j$. Along any subsequence with $\lceil\mu\rceil-\mu\to b$,
$$
 D\to y=e^{-\theta(j+b)},\qquad H\to1+y,\qquad
 \Pr_{\rm tuple}(z\le2)\to\lambda=\frac{y}{1+y}.
$$
Indeed the log increment at every fixed offset tends to $-\theta$. The last incomplete step has length $\lceil\mu\rceil-\mu$. Summing the increments proves the first assertion. The [moment estimates](poisson-fiber-law.md) and the calculation below give the others. No equidistribution of the rounding phase is assumed. The [two-center calculation](poisson-fiber-score.md) gives the finer separation of $U$ and $O$.

| List at $r=12$ | Interpolated center | First integer with $D\le1$ | $D$ there | $D/(1+D)$ |
|---|---:|---:|---:|---:|
| $U$ | 1106.773252 | 1107 | 0.895679 | 0.472485 |
| $O$ | 1093.740920 | 1094 | 0.882225 | 0.468714 |

These are [product calculations](check_poisson_shape.py). The last column is the weight of the entire geometric contribution in the main term at finite order. Some of that contribution lies above two. Neither column of ratios is a measured frequency.

## From one observation to the shape law

The [fiber calculation, §§2–7](poisson-fiber-law.md#2-reduction-to-a-single-vertical-fiber) gives, with an absolute error $\varepsilon=O(e^{-cm})$ for some $c>0$,
$$
 |H-(1+D)|\le\varepsilon,\qquad
 |B(a)-Q K_r(a)|\le\varepsilon,\qquad
 K_r(a)=\frac1\pi\int_0^a z^2\int_{-1}^1
      \min(1,2\sqrt{1-v^2}/z)^r\,dv\,dz .
$$
The second estimate holds uniformly on each fixed compact interval of nonnegative cutoffs. The ordinary region contributes one to the total and vanishes on these cutoffs. The factor $z^2$ comes from the density $6s/\pi$ of shortest lengths in the cusp and the vertical test of length $2us$. At a fixed $v$ the minimum is the fraction of the horizontal circle covered by the disk.

Let $F(a)=\int_0^{\min(a,2)}g(z)\,dz$ for $a\ge0$, where
$$
 g(z)=\frac{2}{\pi}z^2\sqrt{1-z^2/4},\qquad 0\le z\le2.
$$
The fully covered sections give $F$, with $F(2)=1$. Integrating the other sections gives $0\le K_r(a)-F(a)\le3/(r-3)$. For $\varepsilon\le1/2$ this implies
$$
 \left|\frac{B(a)}H-\left(1-\frac1H\right)F(a)\right|
 \le 4\varepsilon+\frac3{r-3}.
$$
Indeed $H\ge Q+1/2$ and $K_r(a)-(1+3/(r-3))F(a)$ lies between $-3/(r-3)$ and $3/(r-3)$. The error estimate therefore survives even unbounded $Q$.

Consequently, for $0\le\lambda<1$,
$$
 \frac{B(2)}H\to\lambda
 \quad\Longleftrightarrow\quad H\to\frac1{1-\lambda}
 \quad\Longleftrightarrow\quad T\to\frac{\pi^2}{6}\frac{\lambda}{1-\lambda}.
$$
For $\lambda=1$ both limits on the right are $+\infty$. In all cases the weighted length on $[0,\infty]$ converges weakly to
$$
        (1-\lambda)\delta_\infty+\lambda\,g(z)\,dz .
$$
One obtains this by testing continuous functions with a finite limit at infinity. The atom records lengths large compared to $u$. Such lengths need not be large in the original units. Only the growing factorial moment and its biased shape are at issue. The count $Y$ itself can still have a Poisson weak limit.

## A thinner region just beyond two

The point $z=2$ is the last possible complete horizontal circle. What happens to tuples just beyond it? Define
$$
 R_r=\frac r{r-3}-K_r(2),\qquad p_r=(2/3)^{r-3}.
$$

**Finite geometry.** For $a>0$ and $r>3$,
$$
 \frac{r-3}{r}K_r(a)=
 \int_0^{\min(a,2)}g(z)\left[1-(z/a)^{r-3}\right]\,dz.
$$
Indeed for $h=2\sqrt{1-v^2}$ and $b=\min(a,h)$, integrating at fixed $v$ and multiplying by $(r-3)/r$ gives
$b^3/3-b^r/(r a^{r-3})$. Write this as the integral of $z^2[1-(z/a)^{r-3}]$ over $0\le z\le b$ and interchange the integrals. Thus the normalized geometric term has the law of $2\sqrt{V}\,W$, where $V$ has beta parameters $(3/2,3/2)$ and the independent variable $W$ has $\Pr(W>t)=t^{-(r-3)}$ for $t\ge1$. This representation is exact for the kernel. The observed moment includes an error and the ordinary contribution.

In particular, for $a\ge2$,
$$
 \frac{r}{r-3}-K_r(a)=R_r(2/a)^{r-3},\qquad
 R_r=\frac8{\pi(r-3)}\int_{-1}^1(1-v^2)^{r/2}\,dv
 \sim 8\sqrt{2/\pi}\ r^{-3/2}.
$$
For the asymptotic put $v=t/\sqrt r$ and extend the integrand by zero. It tends to $\exp(-t^2/2)$ with that same integrable majorant. A useful finite lower bound is $R_r\ge6/(\pi(r-3)\sqrt r)$, obtained on $|v|\le1/(2\sqrt r)$ by Bernoulli's inequality.

**An observable conditional limit.** Under the tuple law, condition further on $2<z\le3$. Assume the same error bound holds for **all** cutoffs in $[2,3]$ at once, with $\varepsilon/(Q R_r)\to0$. Then the unnormalized mass there is
$$
 B(3)-B(2)=Q R_r(1-p_r)+O(\varepsilon).
$$
It is eventually positive. If $D\to y\in(0,\infty)$ the probability of the interval under the tuple law is asymptotic to $8\sqrt{2/\pi}\,[y/(1+y)]r^{-3/2}$.

Let $t\ge0$, $a_t=2\exp(t/(r-3))$ and $S_r(t)$ be the conditional survival probability of $(r-3)\log(z/2)$. Use $(B(3)-B(a_t))/(B(3)-B(2))$ up to $a_t=3$, and zero thereafter. The upper cutoff excludes the ordinary region. Direct subtraction yields
$$
 S_r(t)=\frac{(e^{-t}-p_r)_+}{1-p_r}
             +O\!\left(\frac{\varepsilon}{Q R_r}\right)
 \quad\text{uniformly for }t\ge0.
$$
The limiting law is exponential with mean one. In fact, if $12\varepsilon\le Q R_r$ then
$$
 p_r\le\sup_{t\ge0}|S_r(t)-e^{-t}|
          \le p_r+\frac{24\varepsilon}{Q R_r}.
$$
At $t=(r-3)\log(3/2)$ the error equals $p_r$. For the upper bound, $p_r\le2/3$ and the observed denominator is at least $QR_r/6$. Both differences of cumulative masses have error at most $2\varepsilon$, so the ratio changes by at most $24\varepsilon/(QR_r)$. The truncated exponential survival function is within $p_r$ of the untruncated one.

For the two prime lists at any fixed integer offset $j$, one has eventually
$$
 Q>2^{-2-\max(j,0)} .
$$
At the crossing $D>1/2$, each further factor exceeds $1/2$, and before the crossing $D>1$. Also $Q=(r-3)D/r$. Thus the exponential error of the fiber calculation, together with $r=o(m)$, gives
$$
            \sup_{t\ge0}|S_r(t)-e^{-t}|\sim(2/3)^{r-3}.
$$
**No phase limit is required for this conclusion.** More generally $Q\ge e^{-cm/2}$ suffices when the error is at most $e^{-cm}$. An arbitrary pairwise coprime list at the leading critical ratio may have much smaller $Q$. The absolute estimate by itself then gives no conditional limit.

## Removing the upper cutoff gives a second transition

Here is a way to see why the conditioning matters. Keep the tuple weights but ask only for $z>2$. Put
$
 A_0=8\sqrt{2/\pi},\qquad \Lambda=Q R_r\sim A_0 Q/r^{3/2}.
$
For fixed $t\ge0$, the conditional CDF of $(r-3)\log(z/2)$ is now
$
 \frac{B(a_t)-B(2)}{H-B(2)}
   =\frac{\Lambda(1-e^{-t})+O(\varepsilon)}
          {1+\Lambda+O(\varepsilon)} .
$
This follows by subtracting the same two cumulative terms as above, using $a_t\le3$ eventually. The denominator retains the ordinary contribution **one**. Consequently if $\Lambda\to L$ the limit has exponential weight $L/(1+L)$ and mass $1/(1+L)$ at infinity, including the conventions at $L=0,\infty$. Absolute errors tending to zero suffice. No lower bound on $Q$ is needed for this version.

In particular, at the first center with any bounded shift, this new conditional law escapes to infinity. A nontrivial mixture requires $Q$ of order $r^{3/2}$. For either prime list define a second reference location
$
 \nu=\mu-\frac{\tfrac32\log r-\log A_0}{\theta}.
$
If the integer sample size satisfies $m-\nu\to d$, then $\Lambda\to e^{-\theta d}$. The finite part now has weight $1/(1+e^{\theta d})$. In this earlier window the full moment already grows on the scale $r^{3/2}$.

**Precision needed for the location.** Equation (5) of the [two-center calculation](poisson-fiber-score.md#3-the-integer-transition), subtracted at $\mu$ and at $m$, gives
$
 \log D(m,r)=-\kappa_0(m-\mu)+o(1).
$
Both arguments are in its uniform range since $\log r=o(\log m_0)$. Also $\kappa_0-\theta=O(1/\log m_0)$, so replacing $\kappa_0$ by $\theta$ costs $o(1)$ over these $O(\log r)$ steps. This proves the claim since $Q/D\to1$. Mere convergence of a fixed-step slope would not justify the substitution. As at the first center, the assertion is conditional on the indicated offset having a limit. It does not prescribe the distribution of the rounding phase.

At $r=12$ one can solve the two **finite** equations directly. Linear interpolation of $\log(Q R_r)$ crosses zero at $1102.791639$ for $U$ and $1089.741571$ for $O$. The distances to the corresponding roots of $\log D$ are $3.981613$ and $3.999349$. These calculations retain the integral $R_r$ before taking its asymptotic. They concern the main terms only.

## The other shape coordinate

In the Haar model write the reduced basis as $(s,0),(\beta s,1/s)$ with $-1/2\le\beta\le1/2$. Use the oriented modular domain, with any fixed boundary convention. Let $I$ be an interval in this range and $B_I(a)$ the same restricted moment with $\beta\in I$. For $0\le a\le3$ the [one-fiber proof](poisson-fiber-law.md#4-horizontal-concentration-inside-a-fiber) gives
$$
 B_I(a)=|I|QK_r(a)+O(e^{-cm})
$$
uniformly in the interval. Indeed $s\le3u$ is in the width-one region for large $m$. There the normalized area element is $(6s/\pi)\,ds\,d\beta$. In the horizontal test the shear changes only a translation. Its error is uniform in that translation. The nonnegative discarded contributions have small **integrated** mass, so restricting the shear cannot increase their absolute cost. The constants can be chosen in common by decreasing $c$ if necessary.

When the error is $o(QR_r)$ this gives the two joint limits
$$
 \frac{B_I(a)}{B(2)}\to |I|F(a)\quad(0\le a\le2),\qquad
 \frac{B_I(3)-B_I(a_t)}{B(3)-B(2)}\to |I|e^{-t}
 \quad(t\ge0\text{ fixed}).
$$
Thus the shear is asymptotically uniform and independent of the indicated length coordinate in each of these two conditional experiments. We make no corresponding claim about the mass at infinity. Nor do we transfer a discontinuous shear test to moving arithmetic levels. For the length statistic the [arithmetic transfer](poisson-fiber-law.md#6-moving-gross-planes) has its own hypotheses. A moving cutoff requires upper and lower smoothing of each cumulative term separately, as in [§7](poisson-fiber-law.md#7-the-shape-seen-by-a-tuple-of-hits).

## What Lean checks

For the extension to [selected primes](poisson-progression-fiber.md), see the [proof map and replay](window-verification.md). It includes the count-to-center inversion and both conditional laws.

Start with [SignFiberSynthesis.window](../../../lean/GrossCrossings/Directional/SignFiberSynthesis.lean). It gives the position and two implications for the **same** signed-hit experiment. Use [centers](../../../lean/GrossCrossings/Directional/SignFiberUnified.lean) at prime offsets 0 and 1. The location uses the [prime number theorem](../../../lean/GrossCrossings/Directional/SignFiberPNT.lean) as an explicit proposition. The log product, the crossing and the rounding argument are proved in [Window](../../../lean/GrossCrossings/Directional/SignFiberWindow.lean) and its imports. No numerical approximation to the root enters those statements.

* [Experiment](../../../lean/GrossCrossings/Directional/SignFiberExperiment.lean) defines the signed sums with the first sign fixed, integer translates, disk test, count and shortest length in a reduced basis. In the unit experiment $u^2=1/(\pi M)$. [GridMoment](../../../lean/GrossCrossings/Directional/SignFiberGridMoment.lean) uses the actual falling factorial and a push-forward measure. In the synthesis theorem positivity of the normalizing moment is only needed eventually and is **derived**. Replacing the finitely many bad indices for the proof of weak convergence leaves all limits unchanged.
* [AssemblyLink](../../../lean/GrossCrossings/Directional/SignFiberAssemblyLink.lean) derives the product weights from the prime input. Its `LocalRows` hypothesis requires a decomposition of the observed integrals with the ordinary, residual and conditional single-fiber estimates in [AssemblyRate](../../../lean/GrossCrossings/Directional/SignFiberAssemblyRate.lean). This input allows different constants at each fixed cutoff. [UniformRows.Local](../../../lean/GrossCrossings/Directional/SignFiberUniformRows.lean) requires common rates and a common starting index on $[2,3]$ for the sharp [boundary law](../../../lean/GrossCrossings/Directional/SignFiberBoundary.lean).
* [Observed](../../../lean/GrossCrossings/Directional/SignFiberObserved.lean), [Inverse](../../../lean/GrossCrossings/Directional/SignFiberInverse.lean) and [WindowLaw](../../../lean/GrossCrossings/Directional/SignFiberWindowLaw.lean) give the reverse implications and weak convergence from the cutoff at two. [Pareto](../../../lean/GrossCrossings/Directional/SignFiberPareto.lean) proves the integral identity. The independent random-variable interpretation is the change of variables above. [EdgeConstant](../../../lean/GrossCrossings/Directional/SignFiberEdgeConstant.lean) proves the leading constant by dominated convergence. [Outer](../../../lean/GrossCrossings/Directional/SignFiberOuter.lean) keeps the ordinary mass in the denominator. [EdgeScale](../../../lean/GrossCrossings/Directional/SignFiberEdgeScale.lean) relates its mixing parameter to the growing score. [SecondLocation](../../../lean/GrossCrossings/Directional/SignFiberSecondLocation.lean) uses the local logarithmic estimate and its rate as inputs. [SecondWindow.second_window](../../../lean/GrossCrossings/Directional/SignFiberSecondWindow.lean) combines them with three absolute error estimates to prove the second conditional CDF.
* [HaarDensity](../../../lean/GrossCrossings/Directional/SignFiberHaarDensity.lean) computes the domain area and the length density starting from hyperbolic area. [Shear](../../../lean/GrossCrossings/Directional/SignFiberShear.lean) derives both conditional limits from restricted moment estimates. The [arc counts](../../../lean/GrossCrossings/Directional/SignFiberArcCount.lean), [horizontal probability bounds](../../../lean/GrossCrossings/Directional/SignFiberHorizontalRate.lean) and [vertical estimates](../../../lean/GrossCrossings/Directional/SignFiberVertical.lean) verify ingredients of the local analysis. The [vertical sieve](../../../lean/GrossCrossings/Directional/SignFiberVerticalSieve.lean) bounds the error after excluding free signs under estimates for partial restrictions.

**Open formalization work.** The measurable sample type does not supply the independent exact-order law, the two-torsion symmetry, or Haar measure. The full identification and integration of the arithmetic rows, including exceptional matrices and the ordinary region, remain paper proofs. The [new calculation](window-verification.md#product-centers) derives the second displacement through its constant term from a counting estimate. The arithmetic counting estimate itself, relative phase statistics and the [remaining transfer inputs](window-verification.md#arithmetic-comparison) still rely on paper arguments. An axiom audit checks each implication with its stated hypotheses.

## Relation to other work

The [original calculation in this repository](poisson-fiber-law.md#7-the-shape-seen-by-a-tuple-of-hits) already gives the density and atom. The identification of the moment from one cutoff, the conditional laws on either side of the diameter and the second location above refine that calculation.

* [El-Baz, Marklof and Vinogradov, §3, (3.9)–(3.12)](https://arxiv.org/pdf/1306.0028#page=11) derive large-count tails from a single row, section lengths and cusp measure for affine lattices. This is close geometric precedent. Here many different signed labels share a vertical coordinate with probabilities determined by their orders. Their multiplicity is essential to the arithmetic product.
* [Kurlberg and Lester, §3](https://arxiv.org/pdf/2112.08522#page=7) use signed combinations of independent random angles in their study of lattice points on circles. [Ma and Tang, §3.3](https://arxiv.org/pdf/2602.05768#page=8) control growing factorial moments for random subset sums with one or two target residues in a common prime field. Signed choices and growing moments both have precedents. Our observable is the shape of a random plane under a tuple count with distinct coprime torsion orders.
* [Obeid and Kadry, Theorem 2.1](https://www.naturalspublishing.com/files/published/w83e8692243n99.pdf#page=2) treat the product of beta and Pareto variables. The square of the geometric variable divided by four is exactly of this form. A logarithm of a Pareto tail giving an exponential is elementary.

The claim worth comparing further is the connection between the exact-order product and the two shape transitions, including the displacement $(3/(2\theta))\log r+O(1)$ between them. The specific rate $(2/3)^{r-3}$ includes the effect of the chosen upper cutoff. None of these comparisons establishes priority.

## Reproduction

From the repository root run

```sh
python3 -B -O paper/directional/pairs/check_poisson_shape.py
python3 -B -O paper/directional/pairs/check_poisson_fiber.py
python3 -B -O paper/directional/pairs/check_poisson_normal.py
cd lean
lake build
lake env lean -DwarningAsError=true Audit.lean
```

The [shape replay](check_poisson_shape.py) compares two one-dimensional quadratures at 120 parameter pairs, checks the finite survival correction, and reproduces the prime products above. These are numerical checks of formulas. The error estimates for the full experiment do not follow from these examples.
