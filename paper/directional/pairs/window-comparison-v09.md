# What distinguishes the two windows?

The [selected-prime proposition](poisson-progression-fiber.md#1-statement)
concerns a Haar random plane lattice of covolume one. Conditional on its
shape, the inputs are independent uniform torus points of pairwise
coprime exact orders, with an independent common shift killed by two.
The statistic counts **ordered tuples of distinct signed labels** hitting
a disk, identifying each sign row with its negative.

## Closest comparisons

* **A short direction in the plane.** [El-Baz, Marklof and Vinogradov,
  Theorem 1 and properties (d), (f)](https://arxiv.org/pdf/1306.0028#page=2)
  treat directions in a fixed affine lattice, a fixed annulus ratio,
  bounded rescaled intervals and an absolutely continuous distribution
  of observation angles. Their [§3, (3.9)–(3.12)](https://arxiv.org/pdf/1306.0028#page=11)
  already uses a single row, section lengths and cusp volume to explain
  large counts. Here one row may carry many labels because some signs
  can flip while preserving the vertical coordinate.
* **Congruence conditions.** [Han and Lee, Theorem 1.2](https://arxiv.org/pdf/2507.05905#page=3)
  give first and second moments for primitive planar vectors in one
  residue class $v_0\bmod N$ with $\gcd(v_0,N)=1$ and a bounded,
  compactly supported test. [Alam, Ghosh and Han, Theorems 2.12–2.13](https://arxiv.org/pdf/2111.00848#page=21)
  treat bounded nonnegative compactly supported tests in dimension
  $d\ge3$, with orders $3\le k\le d$ for the affine formula and
  $1\le k\le d-1$ for the rational-shift formula. Our dimension stays
  two while the factorial order grows.
* **Signed sums and increasing order.** [Kurlberg and Lester, §3,
  (3.1) and Theorem 3.1](https://arxiv.org/pdf/2112.08522#page=7)
  model angles by signed sums of independent uniform circle variables.
  For example, at $n_0=1$ they compare correlation statistics averaged
  over odd squarefree sums of two squares having $1\le M\le A\log\log x$
  prime factors, with constants depending on the correlation order.
  [Ma and Tang, Proposition 3.1, §3.3 (10)](https://arxiv.org/pdf/2602.05768#page=8)
  control growing factorial moments for subset sums of
  $\lfloor\log_2 p+c\log\log p\rfloor$ independent uniforms in one
  prime field, for one or two nonzero targets and orders up to
  $\lfloor(\log p)^\beta\rfloor$, $0<c\log2<\beta<1/2$.

## The distinction to test

For the selected lists, let $a_i$ be the effective primes, replacing
2 by order 4 in the input. At order $r$ and list length $m$ put
$$
 Q=\frac{12}{\pi^2}\prod_{i\le m}\frac{a_i+2^{r-1}}{2(a_i+1)}.
$$
Weight shapes by their tuple count. The first balance is
$Qr/(r-3)=1$. Conditioning further on shortest **length** $s>2u$
for disk radius $u$ retains the ordinary contribution one. The
[second balance](poisson-window-shape.md#removing-the-upper-cutoff-gives-a-second-transition)
is $QR_r=1$, where $R_r\sim8\sqrt{2/\pi}\,r^{-3/2}$. Near it,
$(r-3)\log(s/(2u))$ has an exponential component and escaping mass.
For $a_i=\alpha^{-1}i(\log i+O(\log\log i))$, both critical ratios
are $d_*/\alpha$, yet the [separation through its constant term](poisson-progression-fiber.md#4-the-centers-and-the-rate)
is independent of $\alpha$.

The comparison concerns this coupling of exact orders and conditional
shape. It makes no priority claim for the individual ingredients, the
earlier unrestricted windows or the prime-density theorems. The
[simultaneous arithmetic application](poisson-progression-fiber.md#5-arithmetic-scope-and-finite-checks)
still uses [Venkatesh, Theorem 7.1](https://arxiv.org/pdf/math/0506224#page=47)
as stated for the quadratic torus and level-sensitive test norm.
That source omits its proof. The comparison establishes no claim of
priority for the combined result.
