# Two limits of Sobolev estimates for a shrinking cubic window

The [Haar return theorem](return-haar-v19.md) reaches every fixed
$\alpha<4/21$ for almost all primes. The expected count in a window of
width $h=P^{-\alpha}$ is of order $Ph^{7/2}$ for $P<p\le2P$. Thus $2/7$
is the threshold suggested by the first moment. We give two obstructions
to reaching it by **direct substitution in a bound uniform in the test**.
Neither obstruction is a lower bound on the error of the cubic window.

## The norm and the two test families

Use $Y=\mathrm{SL}_3(\mathbb Z)\backslash\mathrm{SL}_3(\mathbb R)$,
$K=\mathrm{SO}_3(\mathbb R)$, $X=Y/K$, Haar probabilities $m_Y,m_X$,
and the lift $\widehat f(y)=f(yK)$. Write $\Delta_p f=\nu_p(f)-m_X(f)$
for either Gross shape measure in the return theorem. Each has $O(p)$
atoms by the class count. For an integer $d\ge1$ take precisely
[Pham's norm (1.6)–(1.7)](https://arxiv.org/pdf/2611.18167v1#page=3),
$$
 N_d(f)^2=\sum_{D\in\mathcal D_d}
 \|\mathrm{ht}^{\,d}D\widehat f\|_{L^2(Y,m_Y)}^2,
$$
where $D$ runs through monomials of order at most $d$ in his fixed
Lie algebra basis, acting by right differentiation. All tests below
are supported in a fixed compact neighborhood of the cubic shape.

On a relatively compact coordinate patch this norm is equivalent to
the ordinary order-$d$ Sobolev norm in five variables. Indeed the height
is bounded above and away from zero over the patch, the right derivatives
span the tangent space on $Y$, and Haar measure has a smooth positive
density. In local product coordinates the lift is constant on the compact
$K$ fibers. The chain rule in both directions gives the comparison, also
in a finite covering chart at an orbifold point.

* **Cubic tests.** Use logarithmic Gram coordinates near the identity,
  with two traceless diagonal coordinates $z$ and three off-diagonal
  coordinates $w$. The stabilizer acts by signed permutations preserving
  this splitting. Take a fixed nonzero smooth compactly supported
  nonnegative profile at $(z/h,w/\sqrt h)$, averaged over this stabilizer,
  and call the resulting test $f_h$. These are the scales of
  [(H6)](return-haar-v19.md#4-which-matrices-are-in-the-window), since
  quadratic terms in the off-diagonals have size $O(h)$. Then
  $$
   m_X(f_h)\asymp h^{7/2},\qquad N_d(f_h)\asymp h^{7/4-d}.
   \tag{1}
  $$
  The Jacobian contributes $h^{7/2}$. For the lower norm bound a pure
  order-$d$ derivative in one diagonal coordinate is nonzero, since a
  compactly supported polynomial on a line vanishes identically.
* **Empty cells.** In a fixed regular subchart and for any list of at
  most $M$ points in $X$, pack $2M$ disjoint balls of radius
  $cM^{-1/5}$ by a grid, with a sufficiently small fixed $c>0$.
  At least $M$ balls avoid the list. Put a scaled copy of a fixed
  nonnegative interior bump of positive integral in each empty ball
  and sum. The resulting $g$ vanishes on the list and satisfies
  $$
   m_X(g)\asymp1,\qquad N_d(g)\ll M^{d/5}.
   \tag{2}
  $$
  Indeed each squared derivative norm of order $j$ sums over disjoint
  supports to $O(M(M^{-1/5})^{5-2j})$. These auxiliary tests depend
  on the atoms and have a different shape from $f_h$.

## 1. A pointwise bound

Suppose $|\Delta_p f|\ll p^{-\kappa+o(1)}N_d(f)$ uniformly in $f$.
Apply (2) to the support of one $\nu_p$ with $M\asymp p$.
The left side is bounded below by a positive constant. Hence
$\kappa\le d/5$. By (1), a relative power saving from this substitution
requires
$$
 \alpha(d+7/4)<\kappa .
$$
Even without a cap on $\kappa$, this requires $\alpha<1/5$. With the
common exponent $\kappa=\min(\kappa_0,1)$ used for both weightings in
[Pham, Theorem 5.7](https://arxiv.org/pdf/2611.18167v1#page=27), it requires
$$
 \alpha<\frac{\min(1,d/5)}{d+7/4}\le\frac4{27}.
$$
The envelope is largest at $d=5$. This is an upper limit on what the
bound could deliver. It does not assert that those exponents are available.

In Pham's proof, Propositions 4.8 and 4.9 identify the orbit volume
$(p-1)/12$ and its pushforward. Theorem 5.1 applies
[Einsiedler–Margulis–Mohammadi–Venkatesh, Theorem 1.5](https://arxiv.org/pdf/1503.05884#page=4)
to one maximal adelic orbit. Proposition 5.5 compares the norms. The mass
estimate uses $\kappa_0$ before the comparison with uniform weights.
This argument gives no signed correlation between different frequencies
in [(9) of the return proof](return-v19.md#4-spacing-with-denominators-in-a-short-interval).

## 2. A prime-averaged bound

Write $\mathbb E_P$ for the average over primes $P<p\le2P$. Suppose
$$
 \mathbb E_P|\Delta_p f|^2\ll P^{-\gamma+o(1)}N_d(f)^2
 \tag{3}
$$
uniformly for every smooth test in the fixed neighborhood. The same
test must be used at every prime in one average, but it may depend on $P$.

Choose one prime in the average and use its empty-cell test. That single
summand gives a lower bound $\gg P^{-1}$ for the average. Thus
$\gamma\le1+2d/5$. Next avoid the union of the supports at all primes
using $M\asymp P^2$. Every summand is now bounded below, so
$\gamma\le4d/5$. By (1), a power saving after dividing (3) by
$m_X(f_h)^2$ requires
$$
 \alpha < \frac{\min(4d/5,1+2d/5)}{2d+7/2}\le \frac{22}{95}.
$$
The ratio increases up to $d=5/2$ and decreases thereafter. Comparing
$d=2,3$ gives the integer maximum at $3$. This barrier concerns uniform
isotropic norms, including any attempt to obtain (3) by a trace formula.

## 3. A sufficient bound for one prescribed test

Take $0\le f=f_h\le1$ and write $m=m_X(f)$. At each prime index the
geometric classes by $i$ with normalized weights $w_i\le b=C/P$,
possible for both weightings by the class and mass formulas. Put
$u_i=w_i(f(x_i)-m)$ and $\delta=\sum_i u_i$. Pointwise,
$$
 \delta^2\le 2\sum_{i\ne j}u_i u_j+4bm+b^2 ,
 \tag{4}
$$
with ordered distinct indices, even when the shapes coincide.
Indeed $(f(x_i)-m)^2\le f(x_i)+m$, so the diagonal is at most
$b(\delta+2m)$. Absorb $b\delta$ using $2b\delta\le b^2+\delta^2$.

Consequently, a **one-sided** estimate
$$
 \mathbb E_P\sum_{i\ne j}u_i u_j\le C_\epsilon P^{-1+\epsilon}m
 \tag{5}
$$
for each prescribed profile would suffice. No separate averaged first
moment is needed. For $\alpha<2/7$, choose $\epsilon<1-7\alpha/2$.
Then (4) gives a power saving relative to $m^2$ by (1). Chebyshev
gives a power-saving exceptional set at fixed tolerance for that test.
To handle $p^{-\alpha}$, bracket with finitely many fixed profiles on
a sufficiently fine fixed partition of $p/P\in[1,2]$, using the null
boundary in (H6). Each profile may be controlled over the full dyadic
interval before restricting its exceptional set to a subinterval.

At $\alpha=2/7$ even a deterministic relative asymptotic of the form
(H1) along a subsequence of primes is impossible for the uniform measure.
The integer number of classes in the window would have to converge to
$64\sqrt2\,\pi/(1260\zeta(3))\in(0,1)$, by the class count $p/12+O(1)$.
This observation does not rule out a limiting distribution at that scale.

Estimate (5) remains open here. For comparison, [Lutsko, Theorem 2](https://arxiv.org/pdf/2402.12822#page=2)
bounds spherical cap variance averaged over radii squared, with a spatial
average over rotations. Here the center is fixed. [Blomer–Buttcane,
Theorem 2](https://arxiv.org/pdf/1512.01152#page=3) controls a spectral
average of Hecke coefficients away from Weyl walls. A formula relating
the signed Gross periods in (5) to such a spectral average would require
additional work.

[Lean](../../lean/GrossCrossings/Directional/SobolevBarrier.lean)
checks the finite empty-cell count, the exponent implications of the two
packing arguments, and (4) including the ordered pair expansion. The
chart estimates, orbit identifications and analytic estimates are on paper.
