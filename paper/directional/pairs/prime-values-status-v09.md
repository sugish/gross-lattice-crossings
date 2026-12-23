# Prime values and the cubic coefficient in prescribed classes

## Where a prime is still needed

For the [maximum with unequal minima](unequal.md), the leading term
is unconditional. Three attainment problems have different quantifiers.

* At the square-root scale, the [two-parameter criterion](unequal-secondary-sieve.md)
  allows a moving size and rounding window. The [balanced-product
  estimate](strip-balanced.md) would suffice. The
  [parity restriction](unequal-parity-almost.md) has its own window.
* At the cubic scale, the lower limit $11/6$ is equivalent to
  [one prime in $o(r)$ steps](unequal-prime-routes.md#1-one-progression-for-the-third-coefficient)
  for an unbounded sequence of prime indices $r$. The step is
  $\asymp r^4$ at height $\asymp r^8$.
* At a [fixed fourth coefficient](unequal-fourth.md), the step number
  is fixed. Attainment is equivalent to simultaneous prime values
  of a linear and a degree-eight polynomial on the indicated classes.
  [Irreducibility](unequal-irreducible.md) and local solubility alone
  leave this infinitude open, including the [residue 23 case](delay-residue23.md).

[Browning–Sofos–Teräväinen, Theorem 1.2](https://arxiv.org/pdf/2212.10373#page=2)
averages over at least two coefficient directions.
[Matthiesen–Teräväinen–Wang, Corollary 1.4, v3](https://arxiv.org/pdf/2405.12190v3#page=4)
requires equal degrees and averages over a common shift. Neither
covers the specified fixed pair. Even in the moving cubic problem
the interval length is $o(r^5)$, below the scale
$\varphi(q')\sqrt{x}\log x=r^{8+o(1)}$ in
[Dudek–Lee, Theorem 1.1](https://arxiv.org/pdf/2612.01218#page=2)
at modulus $q'\asymp r^4$, height $x\asymp r^8$, under GRH.
Here even the theorem's upper cutoff $x^{3/4}$ for the interval
length is eventually smaller than its required lower bound.
See also the [comparison with averaged estimates](unequal-prime-routes.md#4-the-missing-scale).

## Eight prime factors with a growing modulus

Here is an unconditional extension of the [eight-factor sieve](strip-cubic.md).
It improves the [nine-factor count](delay-growing.md) in a narrower range
of exponents and allows arbitrary prime powers in the modulus. We count
a specified subset of the prime indices. The conclusion concerns the first
excess of an actual pair of orders. At composite discriminant it gives
no maximality assertion or value of $U$.

Put $J=R^{0.9995}$ and take any positive integer $M\le R^{0.0004}$.
Fix $t=\pm1$ and any unit $c\bmod 4M$ with $c\equiv3\bmod4$. Use

$$
 G(T)=13T^4+2T^2-3,\quad q=G(r)/12,\quad
 X_r=3q^2+(r+t)q-((r+t)/2)^2,\qquad N=X_r-4qj.
$$

Take primes $R<r<3R/2$ with $(q,M)=1$ and $r\equiv a\bmod288$.
Use $(a_{+},a_{-})=(31,5)$ if $3\nmid M$ and $(19,1)$ if $3\mid M$.
Let $\rho(\ell)$ count the roots of $G$ modulo a prime $\ell$, and put

$$
 \beta(M)=\prod_{\ell\mid M,\ \ell\ge5}\left(1-\frac{\rho(\ell)}{\ell-1}\right).
$$

**Proposition.** Write $P^-(N)$ for the least prime factor. The number
of distinct $N$ from these rows with $J<j<2J$ integral and

$$
 N\equiv c\bmod 4M,\qquad P^-(N)\ge R^{0.195},\qquad \Omega(N)\le8
$$

is $\asymp \beta(M)RJ/(\varphi(M)(\log R)^2)$, uniformly in $M,c$,
counting prime factors with multiplicity. Each pair has cubic coefficient $11/6+O(R^{-0.0005})$
by [the collision exclusion and expansion](delay-cubic-order.md#3-uniform-expansion).
Here $4j\le r^2$ eventually. Rows are disjoint by
$N=(169/48)r^8+O(R^6)$, and each row is injective.
For example $M=23,c=51$ prescribes the residue for the directional
equality at large prime inputs.

### Proof

Use the smooth weights $(\log r)\phi(r/R)\psi(j/J)$ of
[the original sieve, §1](strip-cubic.md#1-squarefree-levels-above-the-length-of-a-row).
For an upper bound one can majorize the box with smooth functions,
using scale $0.9R$ in the prime variable so its support lies in
$[0.9R,1.8R]$. This constant rescaling leaves all estimates unchanged.
Let $X_0=RJ\int\phi\int\psi/\varphi(288)$ with the corresponding
rescaling. Write $A_d$ for the weight with the stated row and residue
restrictions and $d\mid N$, before sieving.

We have $4\mid r+t$, $q$ odd and $X_r\equiv3\bmod4$.
When $3\nmid M$, $3\mid q$ and $3\nmid r+t$. When $3\mid M$,
$q\equiv1\bmod3$ and $3\nmid c$. Hence $(N,6M)=1$.
The congruence fixes
$j\equiv j_0(r)=q^{-1}(X_r-c)/4\bmod M$, dividing before reduction.
The local congruence and coprimality conditions and this function are periodic modulo $288M$.
For squarefree $d$ with $(d,6M)=1$ the remaining test is
$(G(r),d)=1$, $j\equiv f(r)=3X_r/G(r)\bmod d$, since $G(-t)=12$.

Set $g_M(\ell)=(1-\rho(\ell)/(\ell-1))/\ell$ for $\ell\nmid6M$
and zero otherwise, extending multiplicatively to squarefree integers.
For $D=R^{1.036}$ we claim for fixed $A,K>0$ that

$$
 \sum_{d\le D}\mu^2(d)K^{\omega(d)}
 \left|A_d-\frac{X_0\beta(M)}M g_M(d)\right|
 \ll_{A,K}\frac{RJ}{M(\log R)^A}. \tag{1}
$$

**Zero frequency.** Apply Poisson summation in $j$ modulo $Md$.
The zero term carries $J\widehat\psi(0)/(Md)$ and excludes roots of
$G$ at primes $\ge5$ dividing $Md$. Expand the exclusion first over
$v\mid d$. Terms $v>R^{1/4}$ cost $R^{-1/4+o(1)}$ relative to $RJ/M$
by [the original tail estimate](strip-cubic.md#1-squarefree-levels-above-the-length-of-a-row),
keeping the $M$ restriction as an indicator. For the rest expand also
over $w\mid\operatorname{rad}(M)$ with $(w,6)=1$.
Then $n=vw\le R^{0.2504}$ determines $v,w$ uniquely.
The expected densities $\rho(n)/\varphi(n)$ give the claimed product.
If $E(288n)$ denotes the maximal smooth prime progression error,
the error sum after removing $J/M$ is bounded by

$$
 (\log R)^{O_K(1)}\sum_{n\le R^{0.2504}} [4(1+K)]^{\omega(n)}E(288n).
$$

Indeed there are at most $4^{\omega(n)}$ reduced root classes, and
summing $K^{\omega(d)}/d$ over squarefree multiples of $v$ costs
$O_K((1+K)^{\omega(v)}(\log R)^{O_K(1)})$.
[Cauchy–Schwarz with Bombieri–Vinogradov](https://personal.science.psu.edu/rcv4/Bombieri.pdf#page=3)
gives arbitrary log savings by partial summation and
$E(288n)\ll R\log R/n$, as in [the sign average](delay-signs.md#3-averaging-the-local-factors).

**Other frequencies.** The phase at $m\ne0$ is
$e_d(m\overline M f(r))e_M(m\overline d j_0(r))$ by CRT, with
$e_h(x)=\exp(2\pi i x/h)$ and inverses taken in the respective rings.
The second factor times the congruence and coprimality indicators is
bounded by one, has period $288M$ and is supported on at most $M$
residues. For the normalized Fourier coefficients Parseval gives
$\sum|\widehat h|^2\le1/288$, so Cauchy–Schwarz gives
$\sum|\widehat h|\le\sqrt M$. Write $u=(m,d)$, $b=d/u$.
The first factor reduces to the same rational trace modulo $b$ with
unit numerator multiplier. Thus [the twisted prime bound (4)](strip-cubic.md#2-the-prime-trace-estimate),
using [Löffel, Theorem 2.6.3](https://www.research-collection.ethz.ch/server/api/core/bitstreams/6232ec23-2fbd-40ad-9248-40dc1c4c8b4b/content#page=29),
applies uniformly to every added linear frequency. The restriction
$(G(r),u)=1$ costs at most $5^{\omega(u)}$ as before.
The Fourier weight summed over $m/u\ne0$ now costs
$\ll_L u^{-1}\min(1,(bM/J)^L)$ for any fixed $L>1$.
Consequently [the summation in §3](strip-cubic.md#3-summing-the-nonzero-frequencies)
gives at most

$$
 R^{o(1)}\sqrt M\left(R^2(J/M)^{-\sigma}
       +R^{5/6}D^{7/6-\sigma}+D\sqrt R\right).
$$

At $\sigma=1/24-1/60000$ the largest exponent is $1.9990506$,
strictly below $1.9991$, the minimum exponent of $RJ/M$.
This proves (1).

**Sieve.** All factors of $\beta(M)$ are positive since $G(\pm1)=12$,
and $\beta(M)\gg(\log R)^{-4}$ by Mertens. The product
$\prod_{\ell<z}(1-g_M(\ell))\asymp M/(\varphi(M)\log R)$ at
$z=R^{0.195}$ follows by removing primes of $M$ and using the
summable $O(\ell^{-2})$ correction. Every auxiliary linear sieve cutoff in
[the weighted sieve, §4](strip-cubic.md#4-a-weight-that-covers-repeated-large-factors)
is at least $R^{1.036-1.025}>M$, so the cutoff ratios are unchanged.
For $z\le\ell<R^{0.9989}$ the condition $\ell^2\mid N$ costs at most
one class modulo $M\ell^2$ per row. Discarding these values costs
$O(R\log R\,(J/(Mz)+R^{0.9989}))$ in weight, negligible since
$J/M\ge R^{0.9991}$. Thus (1) supplies all remaining errors for
the same [rational inequality](check_strip_cubic.py),
$8/1.025-1+I_*/L_*<7.9971$. This gives the lower bound.
The upper linear sieve with (1) on the smooth majorant gives the
matching upper bound even without the factor-count restriction.
Removing $\log r\asymp\log R$ finishes the proof.

### What can be checked independently

Run both scripts from the repository root.

```sh
python3 -B -O paper/directional/pairs/check_strip_cubic.py
python3 -B -O paper/directional/pairs/check_prime_values_v09.py
```

The [second calculation](check_prime_values_v09.py) tests the residue
classes and CRT phase, recomputes the exponent margin $247/5000000$
and bounds the sieve expression by $7.996543$ in the original integration order. [SignFiberStrip](../../../lean/GrossCrossings/Directional/SignFiberStrip.lean)
checks the congruence reductions, exponent inequalities and weighted
deduction of a count. Its theorem `sifted_count` takes the aggregate
sieve bounds and the data of the selected factors as inputs. The
analytic estimates and numerical integration remain outside Lean.
No lower bound for prime discriminants follows.
