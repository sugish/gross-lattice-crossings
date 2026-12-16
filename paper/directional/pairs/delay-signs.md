# A quadratic bias near the cubic coefficient

The [growing-modulus count](delay-growing.md) permits a bounded number
of prime divisors of the modulus. For **quadratic signs** we can impose
a growing list. Close to the cubic coefficient, the two extreme sign
patterns can differ in frequency by a factor of order $(\log\log R)^2$
among the constructed almost-prime discriminants.

## 1. Result

Keep $R=P^{1/8}$, $J$, $\eta$, $A$, $K$, and the explicit family
$N=X_r-4qj$ of [Section 1](delay-growing.md#1-statements).
For fixed $0<a<\min(\eta,1/2)$ put
$z=a\log R$, $B=\prod_{5\le\ell\le z}\ell$ over primes,
$h=\omega(B)$. Fix a unit $\alpha\bmod24$ with $\alpha\equiv3\bmod4$.
For each $\ell\mid B$ choose $\sigma_\ell=\pm1$ arbitrarily. Require

$$
 N\equiv\alpha\bmod24,\qquad
 \left(\frac{-N}{\ell}\right)=\sigma_\ell\quad(\ell\mid B). \tag{1}
$$

Let $\nu_\ell$ be the number of roots of $G(T)=13T^4+2T^2-3$
modulo $\ell$. Set

$$
 \mathcal W(\sigma)=
 \frac{R^{1+\eta}}{2^h(\log R)^2}
 \prod_{\ell\mid B}\left(1+\frac{\sigma_\ell\nu_\ell}{\ell-1}\right).
$$

* Among primes $P<p\le2P$ satisfying $J(p,U(p))\le K R^\eta$
  the number satisfying (1) is $\ll \mathcal W(\sigma)$.
* If $\eta-a>8/8.8751$, fix either $t=\pm1$ and use the explicit pairs
  with prime index $r\equiv-t\bmod4$ and $1\le j\le r$.
  For some $\kappa>0$ the number of distinct $P<N\le2P$ satisfying
  (1), $P^-(N)>R^\kappa$, $\Omega(N)\le9$ and
  $A R^\eta<J(N,h_X)\le K R^\eta$ is $\asymp\mathcal W(\sigma)$.

Constants are uniform in the sign vector, even when it varies with $P$.
For the second count, the ratio of the all-positive to the all-negative
count is $\asymp(\log\log R)^2$. We do not deduce a frequency ratio for
primes. On the composite inputs $h_X$ refers to the constructed pair
alone.

As one link with the [slope table](slope-fibres.md), for $z\ge23$
the all-positive pattern forces a prime input to be a nonsquare modulo
23, since $-1$ is a nonsquare there. The [exact formula](../README.md)
then gives $B(p)/p=8/23+O(1/p)$ for such primes. This implication
does not supply prime inputs.

## 2. Where the bias arises

Use [Sections 2 and 3](delay-growing.md#2-reduction-to-short-progressions)
of the progression proof, which do not use a bound on $\omega(B)$.
Indeed $6B=R^{a+o(1)}\le R^\tau$ for any fixed $a<\tau<\eta$
eventually. In the lower bound choose $\tau$ with
$\eta-\tau>8/8.8751$. In the upper bound drop $\alpha$ and keep
$N\equiv3\bmod4$. For the lower bound take $r\equiv t\bmod9$
as well as $r\equiv-t\bmod4$. Then $(q,6)=1$, and $\alpha$
specifies a single $j\bmod6$.

At fixed $r$ put $g=(q,B)$. If $\ell\mid g$, then
$-N\equiv(m/2)^2\bmod\ell$. This is nonzero since a common
prime of $q,m$ must divide 12. Thus only the positive sign is possible.
[Lean checks the square identity](../../../lean/GrossCrossings/Directional/DelayProgression.lean)
for every divisor of $q$.
At every other prime of $B$, the index $j$ runs bijectively through
the residues of $N$ and exactly $(\ell-1)/2$ classes work.
Hence there are
$$
 \prod_{\ell\mid B/g}\frac{\ell-1}{2}
 \prod_{\ell\mid g}\frac{1+\sigma_\ell}{2}
$$
allowed classes of $j$ modulo $B/g$, or modulo $6B/g$ with $\alpha$
imposed in the lower bound. The absolute step $b$ on each progression
is $4qB/g$ or $24qB/g$, respectively. Uniformly
$b/\varphi(b)\asymp B/\varphi(B)$ since the factors of $b$ above $z$
contribute $\exp(O(\log R/(z\log z)))$. Combining (4) and (5) of
the progression proof and its reverse bound gives the upper and
lower estimates per index, respectively, by constant multiples of

$$
 \frac{R^\eta}{2^h\log R} F(q),\qquad
 F(q)=\prod_{\ell\mid g}\frac{(1+\sigma_\ell)\ell}{\ell-1}. \tag{2}
$$

For the upper bound a nonprimitive progression has every term divisible by
three and contributes neither primes nor rough values for large $R$. For the lower bound the congruence
at nine guarantees primitivity, and the restricted intervals used
there guarantee distinct inputs.

[The finite check](check_delay_signs.py) runs with
`python -B -O check_delay_signs.py`. It counts $j$ over a full period
modulo $B$, which gives $g$ copies of each class modulo $B/g$.
For four sample moduli it compares these counts with
$\varphi(B)F(q)/2^h$ and checks the exact local average on units in (3).
This does not test the distribution of primes.

## 3. Averaging the local factors

Consider a fixed interval $I=(uR,vR]$, $0<u<v$, and one fixed reduced
class modulo $f=4$ or $36$ as above. The prime-index average of $F(q)$
on this class is asymptotic to

$$
 \prod_{\ell\mid B}\left(1+\frac{\nu_\ell}{\ell-1}c_\ell\right),
 \qquad c_\ell=\frac{(1+\sigma_\ell)\ell}{\ell-1}-1 . \tag{3}
$$

Indeed expand $F(q)=\sum_{d\mid g}\prod_{\ell\mid d} c_\ell$.
For $d\mid B$, the condition $d\mid q$ selects
$\nu(d)=\prod_{\ell\mid d}\nu_\ell$ reduced classes modulo $d$.
All roots are units. Apply CRT with $f$.

For clarity, let $E(fd)$ be the largest absolute error in a reduced
class modulo $fd$ in counting primes of $I$ weighted by $\log r$,
with main term $|I|/\varphi(fd)$. By
[Bombieri–Vinogradov in Vaughan, §1, p. 3](https://personal.science.psu.edu/rcv4/Bombieri.pdf#page=3),
$\sum_{d\mid B}E(fd)\ll_D R/(\log R)^D$ for every fixed $D$,
as $fB=R^{a+o(1)}$ with $a<1/2$. Removing prime powers costs
$O(R^{1/2+o(1)})$ in this sum because $B$ has $R^{o(1)}$ divisors.
Also $E(fd)\ll R\log R/d$ trivially. Since $|c_\ell|\le3/2$
and $\nu_\ell\le4$, the total weighted error is bounded by

$$
 \sum_{d\mid B}6^{\omega(d)} E(fd)
 \ll \left(\sum_{d\mid B}E(fd)\cdot R\log R
             \prod_{\ell\mid B}(1+36/\ell)\right)^{1/2}.
$$

This saves every fixed power of $\log R$. The product in (3) is
$\gg(\log z)^{-4}$ by Mertens' theorem since $\pm1$ are never
roots for $\ell\ge5$. Hence the errors are relatively negligible.
Removing $\log r$ costs a relative $O(1/\log R)$ since $F(q)\ge0$.
Each factor in (3) differs from the corresponding factor of the
product in $\mathcal W$ by $O(1/\ell^2)$, and all are positive.
This proves the two estimates by (2).

## 4. Opposite sign patterns

We have $\sum_{5\le\ell\le z}\nu_\ell/\ell=\log\log z+O(1)$.
Indeed $G$ is irreducible over the rationals. The square of one root
is $(-1+2\sqrt{10})/13$, which generates the quadratic field and has
negative norm $-3/13$, so cannot be a square there. In the resulting
quartic field, outside a finite set of primes, $\nu_\ell$ counts prime
ideals of norm $\ell$: multiply the root by 13 for an integral generator
and exclude 13 and primes dividing the index of its order. Prime ideals of residue
degree at least two contribute a bounded sum of reciprocal norms,
since at most four prime ideals lie above each prime. Apply
[Garcia and Lee, Theorem 1, (B1)–(B2)](https://arxiv.org/pdf/2007.10313#page=2).
Taking logarithms shows that the products in $\mathcal W$ for constant
signs are of orders $\log z$ and $1/\log z$, respectively.
This proves the claimed ratio.
