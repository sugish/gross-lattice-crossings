# Literature check for correlations between two rows

The [untranslated square](high-delay-rectangles.md#3-exact-scope-in-the-bilinear-problem)
couples $uv\equiv-4j^2\bmod q(r)$ to
$u'v\equiv-4i^2\bmod q(s)$, or the version with $u$ shared.
Here $r,s$ run over a thin prime set of size $P^{1/8+o(1)}$,
the moduli have size $P^{1/2}$ and the windows have different centres.
In a product block the short lengths satisfy $XY=P^{0.49975}$ and
$\max(X,Y)\ll P^{0.374475}$. The right sides, the coefficient
restrictions and the common variable all matter.

This is a scope check of published results and preprints through
17 December 2026. It does not claim priority or rule out a different
use of the cited estimates.

## Sparse moduli

* [Baier–Corrigan–Lynch–Zhao, Theorems 1 and 3(i)](https://arxiv.org/pdf/2611.38704#page=5)
  concern the additive large sieve for all integer arguments of
  a polynomial. For $f(t)=q(36t+1)$ the critical points are simple
  and the critical values are nonzero. Thus the ramification index
  in Theorem 1 is 2. With argument length $R$ their lower bound
  includes $R^3\sqrt N$, exceeding $R^5+N$ in order at $N=R^5$.
  This obstruction for the entire family need not survive restriction
  to prime indices and rough moduli.
* Even on the selected rows the unrestricted reduced-fraction sieve
  constant is at least $\sum_r\varphi(q(r))=P^{0.625+o(1)}$ by a
  single nonzero coefficient. For length $N=Y$ this is sharp up to
  subpowers by separate orthogonality at each modulus, since $Y<q(r)$.
  At $U=P^{0.3759}$ even the longer $N=V$ gives a loss of at least
  $P^{0.0009+o(1)}$ relative to $V$, compared with
  $\mathcal M/V=P^{0.000525+o(1)}$ in the diagonal budget.
  The actual quadratic coefficients have additional structure.
* [Maynard III, Lemma 11.2](https://arxiv.org/pdf/2006.08250#page=30)
  separates two congruences with variable unit residues by Fourier
  expansion. The ensuing dispersion argument in Proposition 5.1 uses
  factorized moduli, a Siegel–Walfisz sequence and a small remaining
  factor. For coprime rows the two remaining moduli here each have
  size $P^{1/2}$ and the common interval has also shortened.

## Quadratic roots, completion and large values

* [Krishnan, Theorem 1](https://arxiv.org/pdf/2612.12934#page=2)
  treats two moduli and a common fixed squarefree $D>1$, averaging
  over all moduli below the cutoff. In our square the two right sides
  vary and the modulus sets are sparse.
  [Baier, Theorem 4](https://arxiv.org/pdf/2601.15448#page=5)
  allows a composite modulus in a short-difference energy, with a
  single unit multiplier and a single modulus.
  [Shparlinski–Xiao, Theorem 2.5](https://arxiv.org/pdf/2601.10113#page=7)
  treats $x^2=amn+b$ modulo a prime with nonzero shift $b$.
* In the coprime case Chinese remaindering gives $c\asymp P$.
  Even for ordinary Kloosterman sums,
  [Milićević–Qin–Wu, Theorem 2.1](https://arxiv.org/pdf/2511.07550#page=4)
  would need a divisor between $c/N^2$ and $M$ for a power saving.
  With $M,N$ the two lengths in either order,
  $MN^2\ll P^{0.874225}$. The first term of
  [Blomer–Pascadi, Theorem 1.1](https://arxiv.org/pdf/2607.24311#page=1)
  needs equal length above $c^{13/28}$ by a power. The paired
  square-root phases would also require a separate reduction to
  those kernels.
* [Chen–Gupta–Li, Theorems 1.1 and 10.1](https://arxiv.org/pdf/2507.08296#page=40)
  use primitive characters at a fixed modulus and separated heights
  for each character. At $q\asymp P^{1/2}$, $T=P^{0.250125}$, the
  length threshold $(qT)^{2/3}$ of the first estimate exceeds the
  shorter factor. The Heath-Brown double sum in Theorem 10.1 allows
  the shorter lengths that occur after completion.

## From correlations to primes

* [Benaych-Georges–Bordenave–Knowles, Theorem 2.2](https://arxiv.org/pdf/1704.02945#page=4)
  gives a deterministic norm bound after Hermitian dilation. It
  requires control of the spectral radius for walks without immediate
  reversals. Removing repeated neighbours alone does not provide it.
  [Pilatte, Proposition 4.5 and §5](https://arxiv.org/pdf/2310.19357#page=13)
  separates a finite graph identity from arithmetic estimates for
  specific centred divisibility weights and steps.
* [Grimmelt–Merikoski–Pandey–Pascadi, Proposition 2.4](https://arxiv.org/pdf/2610.41356#page=6)
  uses a shift range $X^{1/2-\nu}$ and Type II lengths below
  $X^{1/4-\nu/2-\eta}$ for a different sequence. Here the critical
  short factor already exceeds $P^{0.3759}$.
  [Ford–Maynard, §4.6](https://arxiv.org/pdf/2407.14368#page=18)
  distinguishes restricted factor tests from arbitrary coefficient
  hypotheses. Our [one-sided test](strip-least-boxes.md) only needs
  a particular signed combination. The [dimension-one sieve](cross-quartic.md)
  adapted from [Irving, `2 and 4](https://arxiv.org/pdf/1410.3333#page=3)
  supplies the outer prime rows. It does not detect primality of the
  integers in them.
