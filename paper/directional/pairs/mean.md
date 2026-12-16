# The mean extra contribution at the critical degree

The [critical law](critical-law.md) gives the same random shift
$\mathcal S$ for the normalized $9/2$ moment of the first disagreement,
the later of the two first excesses and every mixed moment of this
total degree. Average over **all primes**, with no progression imposed.
For $t=1,2$ define the absolutely convergent product

$$
 C_t=\prod_{\ell\ {\rm odd\ prime}}
 \left(1+\frac{t}{\ell^2(\ell^2+1)}\right).
$$

**Corollary.** The limiting average of the moment minus the
corresponding Haar moment is

$$
 \boxed{\displaystyle
 \mathbb E\mathcal S=\frac{3\pi}{10}(11C_2-21C_1+10)
 =0.0129493164786266\ldots .}
$$

The planes of determinant $24p$ alone contribute $\pi/324$, or about
$74.88\%$ of this shift. The number here is an additive contribution
to a normalized moment. It is not a frequency of exceptional pairs.

**Proof.** Convergence of expectations follows from the first
Wasserstein estimate. Use nonnegativity to sum in any order.
For $k\ge2$ the coefficient is
$b_k=9(2^{\omega(k)}-2)/(\pi k^4)$. At odd primes the expected product is

$$
 \frac{\pi^2}{8}\,g(k),\qquad
 g(k)=\prod_{\ell\mid k,\ \ell>2}(1-\ell^{-2}).
$$

The $2L_{16k}$ part always has multiplier 2. For odd $k$ the second
term is active when $-ku\equiv1,5\bmod8$, each with probability
$1/4$. Its factors at two are respectively $2$ and $2/3$. Hence the
combined multiplier $w(k)$ is 2 for even $k$ and $8/3$ for odd $k$.
In particular $b_6\cdot 2\cdot\pi^2 g(6)/8=\pi/324$.

The sum over odd prime powers at $\ell$ of
$t(1-\ell^{-2})\ell^{-4j}$ for $j\ge1$ is
$t/(\ell^2(\ell^2+1))$. Separating off the powers of two yields

$$
 \sum_{k\ge1} w(k)g(k)t^{\omega(k)} k^{-4}
 =\left(\frac83+\frac{2t}{15}\right) C_t .
$$

Take the value at $t=2$ minus twice the value at $t=1$.
Remove the $k=1$ term by adding $8/3$, then multiply by $9\pi/8$.

**Numerical certificate.** Run `python -B -O check_mean.py`.
The [checker](check_mean.py) uses outward integer rounding at
$10^{-36}$ and rational bounds on $\pi$ from the alternating series
in Machin's identity. For $N=10^6$ the omitted product lies between
one and $(1-t/(3N^3))^{-1}$ by the integral bound for $\sum_{n>N}n^{-4}$.
The endpoints are rounded outwards again for display.

```text
0.0129493164786266 < mean < 0.0129493164786267
0.74878651998310 < k=6 share < 0.74878651998311
```
