# Smaller windows for the frequency of near misses

Use $U(p)$, $C$, $M$, $\lambda$ and $\Delta(p)$ from
[the neighboring-primes theorem](delay-window.md).
Let $L=\log P$. For any $V=V(P)>0$ satisfying

$$
 P^{7/12}L^{1/3}=o(V),\qquad V=o(P^{5/8}L),
$$

we have

$$
 \#\{P<p\le2P:\ p\text{ prime},\ \Delta(p)\le V\}
 \sim \frac{832\lambda}{21C}(2^{3/8}-1)
       \frac{VP^{3/8}}{L^2}.
 \tag{1}
$$

This lowers the logarithmic threshold in
[the frequency calculation](delay-window.md#7-exact-frequency-of-small-deficits).
For example, every sufficiently large dyadic interval has primes with
$\Delta(p)\le P^{7/12}L^{1/3}\log L$.

There are two changes. We smooth both interval cutoffs when estimating
the contribution of large Fourier denominators. For small denominators
we keep the local densities, which fluctuate with $p$. Their product
is bounded below outside a small set of primes. This lets us keep
a positive proportion of candidate moduli.

The [prime-weighted refinement](delay-prime-sieve.md)
uses this test to reach $P^{7/12}=o(V)$.

## 1. A weighted local test

We extend the window argument leading to (5) in
[Sections 2–4 of the earlier argument](delay-window.md#2-a-local-construction) to smaller widths.
Keep $B=\sqrt P$, $T=P^{1/8}$ and suppose

$$
 h\le P^{-1/12},\qquad h^3 B/L\longrightarrow\infty .
$$

Take $I\subset[P,2P]$ of length at most $hP$, with midpoint $Q$.
Let $r$ be any prime such that $z_Q=r^2/Q^{1/4}$ lies in the same
fixed small neighborhood of $z_*=C/M$. We claim that all primes in
$I$ except $o(hP/L)$ satisfy

$$
 U(p)\ge p^{3/4}\big(F(r^2/p^{1/4})-O(h)\big)
 \tag{2}
$$

uniformly in $Q$ and $r$. Here
$F(z)=z a_0(z)$, $a_0(z)=\min(M,A(z))$ and $A(z)-1/A(z)=z^{-2}$
with $A(z)>0$.

Put $a_0=a_0(z_Q)$, $v_0=\sqrt{1-4/a_0^2}$, $k=r^2$,
$y=L/200$, and $D=\prod_{2<\ell\le y}\ell$ over primes.
By the prime number theorem $D\le P^{1/100}$ for large $P$.
Take odd integers $(1-h)k<W<k$ prime to $r$. Form the set $\mathcal D$
of candidates

$$
 d=4k m-W^2\ \in [a_0\sqrt Q,(a_0+h)\sqrt Q],\qquad
 \ell^2\nmid d\quad(\ell\mid D,\ \ell\text{ prime}).
$$

The $W$ give distinct classes modulo $4k$ by the unit root argument
in [Section 3](delay-window.md#3-a-supply-of-moduli-and-control-of-their-divisors).
Their number is $\asymp hk$, and for each $W$ the interval of $m$
has length $J\asymp hB/k\gg P^{1/12}$. The map $m\mapsto d$ is
invertible modulo $D^2$, and the proportion passing the test in a
complete period is $\prod_{\ell\mid D}(1-\ell^{-2})\gg1$. Here and
below $\ell$ in products denotes a prime. Since $D^2=o(J)$,

$$
 N=|\mathcal D|\asymp h^2 B,\qquad
 M_f=\#\{d\in\mathcal D:f\mid d\}\ll N(1/f+1/J).
 \tag{3}
$$

For the latter estimate, each $d$ is prime to $4k$, so a relevant
$f$ is also prime to $4k$ and each $W$ gives $O(J/f+1)$ choices.
Also $M_f\ll1$ for $f\ge hB$ by the length of the $d$ interval.

Fix a nonnegative smooth function $\phi$ compactly supported in
$(0,1)$ with integral one, put $H=hB$, and set

$$
 w_d(v)=\phi\left(\frac{v-(v_0-6h)d}{hd}\right),\qquad
 S(n)=\sum_{d\in\mathcal D}\sum_{\substack{v\in\mathbb Z\\
                             4n+v^2\equiv0\bmod d}}w_d(v).
$$

If $S(p)>0$ the local construction gives (2). It uses the location
and congruence conditions on $d,v,W$ and allows composite $d$.
We estimate how often $S(p)=0$.

## 2. The local main term

Write $\mathrm e(t)=\exp(2\pi i t)$. The contribution of $d$ has
Fourier coefficients at frequencies $j/d$ given by

$$
 c_d(j)=d^{-1}\sum_v w_d(v)\mathrm e(j\bar4 v^2/d),
$$

where $\bar4$ is the inverse modulo $d$. Put $s_d=(d,D)$. For each
$d$, collect all terms whose **reduced** denominators divide $D$,
including the constant term. By orthogonality their total is

$$
 \frac{s_d}{d}\sum_{4n+v^2\equiv0\bmod s_d} w_d(v)
 =h\prod_{\ell\mid s_d}(1+\chi_\ell(n))+O(D^2/B),
 \qquad \chi_\ell(n)=\left(\frac{-n}{\ell}\right).
$$

Indeed the progression sum for each root is $hd/s_d+O(1)$ by
bounded variation, and $s_d$ is squarefree. Denote the sum over
$d$ of these Fourier terms by $S_0(n)$.

For each fixed $W$, count only the complete periods of $m$ modulo
$D^2$ in the nonnegative product. At $\ell\mid D$, residues divisible
by $\ell^2$ are excluded. The mean local factor on the full period is

$$
 1-\frac1\ell+\left(\frac1\ell-\frac1{\ell^2}\right)(1+\chi_\ell(n))
 =\left(1-\frac1\ell\right)
  \left(1+\frac{1+\chi_\ell(n)}\ell\right).
$$

Since $D^2=o(J)$ and $\sum_\ell\ell^{-2}<\infty$, this proves

$$
 S_0(n)\ge c h N\exp\left(\sum_{\ell\mid D}\frac{\chi_\ell(n)}{\ell}\right)
     -O(ND^2/B)
 \tag{4}
$$

for an absolute $c>0$. Under the uniform law on reduced classes
modulo $D$, the sum in the exponential has bounded second moment by
CRT. For fixed $A>1$ the proportion of these classes with sum below
$-A$ is $O(A^{-2})$. The
[Brun–Titchmarsh inequality, Theorem 2](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3)
applied on an interval of length $hP$ containing $I$ gives
$O(hP/(\varphi(D)L))$ primes per class, as $hP/D\gg P^{4/5}$.
Thus $S_0(p)\gg_A hN$ outside at most $O(A^{-2}hP/L)$ primes in
$I$, since $D^2=o(hB)$.

## 3. The remaining frequencies

We show

$$
 \sum_{n\in I\cap\mathbb Z}|S(n)-S_0(n)|^2
 =o\big(hP(hN)^2/L\big).
 \tag{5}
$$

For $f\mid d$, orthogonality gives

$$
 \sum_{a\bmod f}|c_d(ad/f)|^2
 \ll \frac f{B^2}\sum_{u\mid f}(1+H/u)(1+Hu/f).
 \tag{6}
$$

Indeed bound the weights by a constant and count $v,v'$ in intervals
of length $O(H)$ with $f\mid(v-v')(v+v')$, assigning $u\mid v-v'$
and $f/u\mid v+v'$.

**Denominators below $H$.** The bound in (6) is $O(h^2\tau(f))$.
For each fraction $a/f$ in lowest terms apply Cauchy–Schwarz to the
at most $M_f$ contributions. The squared coefficients after grouping
sum to at most

$$
 \ll h^2\sum_{d\in\mathcal D}
     \sum_{\substack{f\mid d,\ f<H\\ f\nmid D}}M_f\tau(f).
$$

Every relevant $f$ has a prime factor above $y$, by the square
exclusions in $\mathcal D$. Inserting (3), the $N/J$ term costs
$O(h^2N^2 P^{o(1)}/J)$ since
$\sum_{f\mid d}\tau(f)\le\tau(d)^2=P^{o(1)}$. For the $N/f$
term sum over $d$ first, then use (3) once more. After division by
$h^2N^2$ the cost is at most

$$
 \ll \sum_{f:\ \exists\ell>y,\ \ell\mid f}\frac{\tau(f)}{f^2}
      +\frac1J\sum_{f\le H}\frac{\tau(f)}f
 \ll \frac1{y\log y}+\frac{L^2}{J}=o(1/L).
$$

For the first sum write $f=\ell m$, use $\tau(\ell m)\le2\tau(m)$
and sum $\ell^{-2}$ by the prime number theorem. The reduced fractions
have circular spacing at least $H^{-2}$. The dual
[large sieve, Theorem 1](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=1)
therefore gives (5) for this group since $H^2\le hP$.

**Denominators at least $H$.** Here $M_f\ll1$. The sum in (6) gives
a bound for the grouped squared coefficients of

$$
 \ll B^{-2}\sum_{d\in\mathcal D}
 \left(Hd\,\sigma_{-1}(d)^2 + H^2 \tau(d)^2\right)\ll hN ,
$$

where $\sigma_{-1}(d)=\sum_{u\mid d}1/u$. For the first inequality,
absorb $f\tau(f)$ from the expansion of (6) into
$Hf\sigma_{-1}(f)$ since $\tau(f)=P^{o(1)}$ and $H\gg P^{1/3}$.
Then sum over $f\mid d$, using $\sum_{f\mid d}f=d\sigma_{-1}(d)$.
For the second, $hP^{o(1)}=o(1)$ and
$\sum_d\sigma_{-1}(d)^2\ll N$ by (3) applied to $[i,j]$, the least
common multiple, as

$$
 \sum_{i,j\ll B}\frac1{ij}\left(\frac1{[i,j]}+\frac1J\right)\ll 1 .
$$

Use $[i,j]\ge\sqrt{ij}$ and $L^2/J=o(1)$.

For the off-diagonal contribution we need the pointwise estimate
$|c_d(ad/f)|\ll\sqrt f/B$ for $(a,f)=1$. The complete quadratic sum
with unit leading coefficient and any linear coefficient has modulus
$\sqrt f$ since $f$ is odd, by squaring and summing over differences.
Completion costs a bounded factor. Indeed on periodizing $w_d$ modulo
$f$, the sum of absolute values of its normalized Fourier coefficients
is at most

$$
 \frac1f\sum_{j\in\mathbb Z}|\widehat w_d(j/f)|
 \ll\frac Hf\sum_{j\in\mathbb Z}(1+H|j|/f)^{-2}\ll1,
$$

by Poisson summation and the smooth rescaling, using $H\le f$.
The hat denotes the Fourier transform on the real line.

For this group majorize the interval weight by a fixed smooth
nonnegative bump scaled to length $hP$ about $Q$. The same Poisson
argument bounds its exponential sum at frequency $\theta$ by
$O(hP(1+hP\|\theta\|)^{-2})$ where the norm means distance to the
nearest integer. For two denominators $f,g$, summing this bound over
unequal reduced frequencies gives $O(fg)$. Indeed all differences
modulo one lie on a grid of step $1/[f,g]$, with multiplicity at most
$(f,g)$. Excluding zero and using a decreasing integral bound costs
$O([f,g])$ before multiplicities. This also handles $f=g$.

The diagonal therefore costs $O(hP\cdot hN)$ and the off-diagonal
costs

$$
 \ll B^{-2}\left(\sum_{d\in\mathcal D}
                     \sum_{f\mid d}f^{3/2}\right)^2
 \ll N^2 B ,
$$

since $\sum_{f\mid d} f^{3/2}\ll d^{3/2}$. Dividing both estimates
by $hP(hN)^2$ gives $O(1/(hN)+1/(h^3 B))=o(1/L)$, as required.
Combining the two groups by $|a+b|^2\le 2|a|^2+2|b|^2$ proves (5).

## 4. Conclusion

For fixed $A$, (4) and (5) show that at most
$O(A^{-2}hP/L)+o_A(hP/L)$ primes in $I$ have $S(p)=0$.
Letting $A$ increase gives the uniform claim (2).

Finally choose $h$ with $h^3B/L\to\infty$,
$h=o(V/P^{3/4})$ and $h\le P^{-1/12}$, possible by the lower
threshold on $V$. In the
[local counting argument](delay-window.md#7-exact-frequency-of-small-deficits)
write $w=V/P^{5/8}$. Each relevant prime center on the $T$ scale
requires $O(w/(hT))$ windows, since $hT=o(w)$. The total exceptional
prime count from (2) is

$$
 O\left(\frac T L\cdot\frac{w}{hT}\right)o(hP/L)=o(wP/L^2).
$$

The remaining interval lengths, overlap estimate and prime sums are
unchanged. In particular $w\gg T^{-1/3}$, so the same short-interval
prime number theorem applies. This proves (1).
