# From a short Gross triple to four parity counts

The finite reduction in the [prime bound](prime-cap-v20.md) works even
when the outer cover of the counting region has no permutation symmetry.

## What the Lean theorem takes as input

[`PrimeOrbit.dyadic_valid`](../../lean/GrossCrossings/Directional/PrimeOrbitUnit.lean)
uses an integer $n\ge64$, $t\ge0$ and $4t n^{-2/7}\le1$. Its
[`hits n t`](../../lean/GrossCrossings/Directional/PrimeOrbitDyadic.lean)
counts primes $n<p\le2n$ for which [`CubicBox.ShortGross`](../../lean/GrossCrossings/Directional/CubicBoxFamily.lean)
holds with $h=t p^{-2/7}$. This means that some integral quaternion
order basis with the stated trace and discriminant data gives three
real-linearly independent Gross points of squared norm at most
$(2p)^{2/3}\exp(2h/3)$.

Take any finite cover $T$ of the required matrices
$$
 M=\begin{pmatrix} a&u&x\\u&b&y\\x&y&\ell\end{pmatrix}.
$$
For each prime in the interval the cover need only include matrices
satisfying `Window h p M`, $u$ odd, and `ValidBlock p M`. The latter
test is described below. Let $T_{ij}$ select from $T$ the matrices
with $u$ odd, $x\equiv i$ and $y\equiv j$ modulo two. The
[finite bound](../../lean/GrossCrossings/Directional/PrimeOrbitCover.lean)
and its uniform specialization give
$$
 24\,\#\mathrm{hits}
 \le \sum_{i,j\in\{0,1\}}\frac{3}{1+i+j}\,\#T_{ij}
 \le 7B \quad\text{if every }\#T_{ij}\le B.
$$
A matrix cannot be charged to two primes since its determinant is $2p$.

## How the factors enter

1. [`of_shortGross`](../../lean/GrossCrossings/Directional/PrimeOrbitGram.lean)
   starts with the three points. The length bound forces the coordinate
   determinant to have absolute value one. If $A$ is the initial Clifford
   matrix and $X$ the coordinate matrix, the new matrix is
   $M=(\operatorname{adj}X)A(\operatorname{adj}X)^t$.
   Its diagonal is even, its determinant is $2p$, and its adjugate is
   the short Gram matrix $G$. The predicate `Window` records these
   matrix conditions, positive Gram diagonal, nonnegative two-column
   areas and the three squared length bounds.
2. [`Window.entries`](../../lean/GrossCrossings/Directional/PrimeOrbitWindow.lean)
   proves distinct Gram diagonals and nonzero off-diagonals. The positive
   principal minors of size two are divisible by $4p$, so the proof only
   needs $G_{ii}<p$. The [signed action](../../lean/GrossCrossings/Directional/PrimeOrbitAction.lean)
   commutes with adjugation. The six permutations and four sign choices
   after global reversal therefore give 24 distinct matrices $M$ in
   the window. One orbit per successful prime suffices.
3. [`copies_total`](../../lean/GrossCrossings/Directional/PrimeOrbitParity.lean)
   rules out three even mixed entries using the determinant and then
   cycles the columns to establish equal sums at the three positions.
   The doubled integer weights on the complete orbit sum to 48.
   Dividing by two and using [`weight_total`](../../lean/GrossCrossings/Directional/ReturnVolume.lean)
   gives the coefficients in the bound.
4. [`Window.valid`](../../lean/GrossCrossings/Directional/PrimeOrbitUnit.lean)
   identifies $D=ab-u^2=G_{22}$ with zero-based indices and proves
   $0<D<p$. Cofactors of $G$ also give $|u|<p$. The
   [block reduction](../../lean/GrossCrossings/Directional/BlockUnit.lean)
   proves primitivity of $(a,b,u)$, oddness of $D$, the unit condition
   on the binary form at $(x,y)$ and a single linear test valid for all
   divisors of $D$. The observed last diagonal is unique.

## From a per-parity estimate to the upper limit

Fix $t>0$ as in [the proposition](prime-cap-v20.md). The restrictions
$n\ge64$ and $4t n^{-2/7}\le1$ then hold eventually. Put
$$
 A_t=\frac{2t^{7/2}\mathcal V}{28\zeta(3)},\qquad
 \mathcal V=\frac{128\sqrt2\,\pi}{105},\qquad
 \kappa=\frac{64\sqrt2\,\pi}{105\zeta(3)}.
$$
Here $A_t$ is `ReturnVolume.perParity 1 t` and $7A_t=\kappa t^{7/2}$.

* [`count_rate`](../../lean/GrossCrossings/Directional/PrimeOrbitRate.lean)
  assumes that for every sufficiently large integer $n$ there is a cover
  as above with all four counts bounded by
  $(n/\log n)(42A_t+C\log\log n/\log n)$. It proves the corresponding
  bound (1) for `hits`, with leading coefficient $42\kappa t^{7/2}/24$
  and error constant $7C/24$. This step uses no prime number theorem.
* [`prime_cap_bt`](../../lean/GrossCrossings/Directional/PrimeOrbitRateBT.lean)
  also accepts the estimate before evaluating the logarithmic factor.
  Put $r_n=\log(c n^{1/21}/\log n)/\log n$ with $c>0$.
  The assumed common bound is then $(n/\log n)(2/r_n)(A_t+E_n)$
  for some $E_n\to0$. The file proves $r_n\to1/21$ and compares
  $2\log n/\log(Y/D)$ to $2/r_n$ when $Y/D\ge c n^{1/21}/\log n$
  and $r_n>0$. Both $c$ and $C$ can depend on the fixed $t$.
* [`PNT.population` and `prime_cap`](../../lean/GrossCrossings/Directional/PrimeOrbitRatePNT.lean)
  use the explicit input $\pi(n)\log n/n\to1$. Lean proves
  $(\pi(2n)-\pi(n))/(n/\log n)\to1$. With this input either estimate
  gives
  $$
   \limsup_{n\to\infty}\frac{\#\mathrm{hits}(n,t)}{\pi(2n)-\pi(n)}
   \le\min\left(1,\frac{42}{24}\kappa t^{7/2}\right).
  $$

**Scope.** Constructing the outer cover, applying Brun–Titchmarsh and
summing the analytic errors into the per-parity estimate remain paper
arguments. The pinned Mathlib version does not supply `WeakPNT`.
The Lean input concerns order bases directly. For the paper's upper
bound one needs the implication from a geometric class in the window
to `ShortGross`, without any converse or multiplicity assertion for
classes. Passing from integer $n$ to real $P$ is also a paper step.
With $n=\lfloor P\rfloor$, the two dyadic prime intervals differ by at
most the integer $2n+1$, and the threshold depends on $p$ itself.
