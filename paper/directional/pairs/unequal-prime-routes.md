# Prime discriminants from short arithmetic progressions

How much distribution of primes would suffice to reach the second
and third coefficients of the [unequal-minimum upper curve](unequal-third.md)?
We give an **unconditional equivalence** for the third coefficient
involving just one progression per prime index. We then compute
**conditional asymptotics** for the two moving thresholds in the
[rare-event upper bounds](unequal-rare.md), using only the
linear-polynomial case of Greg Martin's uniform hypothesis.
The primality step remains open unconditionally.

Use $x=\lambda p^{1/8}$,
$E_p=Cp^{3/4}-D_0\sqrt p-U(p)$,
$J_p=(E_p-(11/6)x^3)/x^2$ as in those notes. Count primes
$P<p\le 2P$ and write

$$
 R=P^{1/8},\qquad a=\lambda,\qquad b=2^{1/8}\lambda,
 \qquad G(z)=13z^4+2z^2-3 .
$$

For a prime $r>3$ put $d=G(r)/3$, $q=d/4$, $k=r^2$.
Write $\nu(\ell)$ for the number of roots of $G$ modulo $\ell$,
and put

$$
 \mathfrak C=\prod_{\ell\ge5\ {\rm prime}}
 \left(1+\frac{\nu(\ell)}{(\ell-1)^2}\right).
$$

## 1. One progression for the third coefficient

Let $t\in\{-1,1\}$ be determined by $r\equiv-t\bmod4$. Put

$$
 X_r=3q^2+(r+t)q-((r+t)/2)^2,\qquad
 g_r=\min\{j\ge1:X_r-dj\text{ is prime}\}
$$

with the minimum of the empty set taken as infinity. Then

$$
 \boxed{\displaystyle\liminf_p E_p/x^3=11/6
 \quad\Longleftrightarrow\quad\liminf_r g_r/r=0.} \tag{1}
$$

Both limits here are over primes. Indeed, for any sequence with
$E_p/x^3\to11/6$, the argument of
[the rare-event estimate, Section 2](unequal-rare.md#2-the-third-term-and-a-moving-fourth-term)
forces $m=r+t$ and $D=4j>0$ with $D=o(r)$.
Specifically one can take $B=\max(1,J_p)=o(R)$ there.
The discriminant equation is exactly $p=X_r-dj$.

Conversely any such primes with $j=o(r)$ give actual pairs by
[the construction with two varying parameters](unequal-secondary-sieve.md#2-actual-orders).
There $h_X=\min(ke,L)$, $e=d-D$. The deficit for $ke$ is
$r^3+O(r^2)$ and that for $L$ is $(11/6+o(1))r^3$ by
[the two discrete minimizations](unequal-third.md#2-two-discrete-minimizations).
Thus $h_X=L$, and isolation identifies the unique maximizing pair.
In particular equation (11) of that calculation is now an equality
up to its stated remainder, since the bound used for $h_X$ is exact.
We obtain, uniformly along these sequences,

$$
 J_p=\frac43 j-\frac{20}{39}-\frac{13}{12}-\frac{5t}6+O(1/r).
 \tag{2}
$$

This proves (1) by the unconditional upper curve.
Even just one prime in the first $r^\beta$ terms, for some
$0<\beta<1$ and unbounded prime indices, would therefore suffice.
For a simpler sufficient condition for the second coefficient alone
take $m=2$, $D=1+4j$ in
[the square-root criterion](unequal-secondary-sieve.md#1-a-criterion-using-two-varying-parameters).
It suffices to find primes $q(3q+1)-1-dj$ with $0\le j=o(r^2)$
along unbounded prime $r$. Here the residue is always $-1\bmod d$
since $q\equiv1\bmod4$.

Keeping the prime index $r$, the [moving progression argument](delay-cubic-attainment.md#1-moving-down-one-progression)
gives $j=o(r)$ with at most nine prime factors of $X_r-dj$ and
establishes the first excess using [direct collision exclusion](delay-cubic-order.md).
This does not supply a prime in the progression.
See [the growing-modulus estimate](delay-growing.md) and
[the quadratic bias](delay-signs.md) for unconditional upper bounds
on prime values and corresponding counts for almost-prime inputs.

## 2. Conditional counts

Assume [Martin, Appendix B, Hypothesis AP (B.1)](https://arxiv.org/pdf/math/9909180#page=51).
For every fixed $C'>1$ and $0<\epsilon<1$, uniformly for
$1\le y\le z\le y^{C'}$, $Q\le y^{1-\epsilon}$ and reduced
classes $c\bmod Q$, this asserts

$$
 \pi(z;Q,c)-\pi(z-y;Q,c)
 =\frac{y}{\varphi(Q)\log z}\big(1+O_{C',\epsilon}(1/\log z)\big).
 \tag{3}
$$

Martin proves equivalence with his Hypothesis UH1 for a single
linear polynomial. We need no conjecture about simultaneous prime
values of two polynomials.
We use (3) only for $Q=d\asymp R^4$, $z\asymp R^8$ and
$R^{4+\epsilon'}\le y\ll R^6$ for fixed $\epsilon'>0$,
so $C'=2$ and a sufficiently small $\epsilon$ work.

**Theorem under (3).** If $B=o(R)$ with $B\ge R^\beta$ for any
fixed $\beta>0$, then

$$
 \#\{P<p\le2P:J_p\le B\}
 \sim \frac{11}{8}\,\mathfrak C\,
 \frac{(b-a)RB}{\log R\log P}. \tag{4}
$$

If $A\to\infty$ with $A=o(R)$, even arbitrarily slowly, then

$$
 \#\{P<p\le2P:E_p\le A x^3\}
 \sim \frac{37}{156}\,
 \frac{(b^2-a^2)R^2 A^3}{2\log R\log P}. \tag{5}
$$

In particular both upper bounds have the predicted orders under (3),
and both the second and third coefficients are attained as lower
limits. The hypothesis gives no conclusion here about a fixed fourth
coefficient, which would leave only boundedly many progression terms.

### Averages in the index

We use averages over primes $aR<r\le bR$, with or without weight
$r$, normalized by the sum of the weights. Put $V(r)=d/\varphi(d)$.
Then $V$ has bounded second moment, and removing factors at primes
$\ell>Z$ costs $o_{Z\to\infty}(1)$ in mean as $R\to\infty$.
Indeed $q$ is odd and

$$
 V=2\prod_{\ell\mid q}(1+1/(\ell-1)).
$$

Expand the product for $V$ or $V^2$, treating $3$ separately.
The coefficient at squarefree $f$ coprime to six is at most
$3^{\omega(f)}/\varphi(f)$. For $f\le\sqrt R$ the proportion
with $f\mid d$ is $O(4^{\omega(f)}/\varphi(f))$ by
[the Brun–Titchmarsh argument](unequal-rare.md#1-averaging-the-modulus).
The resulting series converges. For $f>\sqrt R$ the sum per
index is $O(R^{-1/4+o(1)})$ by the divisor bound and
$\varphi(f)\ge\sqrt f$ for these $f$. This proves both assertions.
After truncation at fixed $Z$, averaging any fixed set of local
conditions uses just the prime number theorem in fixed progressions.

### Proof of (4)

By the necessity argument of Section 1, every prime counted arises
from $j\ll B$. Conversely for these $j$ equation (2) applies
whenever $X_r-dj$ is prime. Thus the range is $1\le j\le 3B/4$
up to $O(1)$ terms. The residue is odd, and it is reduced precisely
when $(r+t,q)=1$. Any prime dividing both must divide $G(-t)=12$,
so the only possibility is $3$. Directly $3\mid q$ exactly for
$r\equiv\pm4\bmod9$. Given $t$ by reduction modulo four,
one of these two residues is excluded by $3\mid r+t$.
The average factor at three, including the exclusion, is
$(4+3/2)/6=11/12$. The other factors at primes $\ell\ge5$
give $\mathfrak C$. Thus the mean of
$V(r)\mathbf1_{(r+t,q)=1}$ tends to $(11/6)\mathfrak C$.

For each allowed $r$, (3) gives $(1+o(1))(3B/4)V(r)/\log P$
primes, ignoring the dyadic endpoints. All possible primes differ
from $169r^8/48$ by $O(R^6)$, while consecutive integer indices
have leading terms separated by $\gg R^7$. There is no overlap,
and using $aR<r\le bR$ affects at most $O(1)$ indices at the ends.
Even counting $O(B)$ terms at each is negligible. Summing gives (4).

## 3. The moving cubic threshold

For $1\le A=o(R)$ the same
[reduction](unequal-rare.md#2-the-third-term-and-a-moving-fourth-term)
gives $m=nr+t>0$, $0\le n\ll A$, $|t|\ll A$, $0<D\ll Ar$ and

$$
 \begin{gathered}
 t\equiv 2(n+1)-nr\bmod4,\qquad
 D\equiv\begin{cases}1&n\text{ even},\\0&n\text{ odd}\end{cases}
 \pmod4,\\
 p=3q^2+(m-D)q-(m/2)^2 . \tag{6}
 \end{gathered}
$$

Indeed $n\equiv D-1\bmod2$, $D\equiv m/2\bmod2$ and
$D\equiv0,1\bmod4$. Conversely any prime satisfying these
conditions has the required pair and gives its maximum $U(p)$ by
[the criterion and isolation](unequal-secondary-sieve.md#2-actual-orders),
since $m,D=o(r^2)$ and $|t|/r=o(1)$. The parameter $r$ is unique
by the separation above. For fixed $r$, reducing $-p$ modulo $q$
recovers $(m/2)^2<q$ for large $R$, hence $m$ and then $D$.
Since $t=o(r)$ the representation $m=nr+t$ is unique as well.

Write $E_{\rm pl}$ and $E_{\rm out}$ for the deficits obtained by
replacing $U(p)$ by $ke$ and $L$ respectively. Thus
$E_p=\max(E_{\rm pl},E_{\rm out})$. Equations (7)–(10) in
[the upper curve proof](unequal-third.md#1-the-cost-of-the-final-rounding)
give

$$
 \frac{E_{\rm pl}}{r^3}=n+O(A/r),\qquad
 \frac{E_{\rm out}}{r^3}
 =\frac{D/r-n}3+\frac{13}6|t|+O(A^2/r).
 \tag{7}
$$

Here $d\delta=(13/6)|t|r^3+O(Ar^2)$ since
$m(k-1)/d=O(A/r)$, while $d\delta^2=O(A^2r^2)$.
Also $x^3=r^3+O(r)$. Thus, up to changing $A$ by a relative $o(1)$
for upper and lower bounds, the region is

$$
 0\le n\le A,\qquad 0<D\le r(3A+n-13|t|/2).
 \tag{8}
$$

For any allowed $(r,n,t)$ the progression is reduced exactly
when $(nr+t,q)=1$, as $p$ is odd. Varying $D$ in steps of four
changes $p$ in steps of $d$. Put
$w(u,v)=(3+u-13|v|/2)_+$ with $z_+=\max(z,0)$.
For fixed $\xi>0$, each positive width $w(n/A,t/A)\ge\xi$ gives
by (3) a count

$$
 (1+o(1))\,\frac{rA}{4\log P} V(r)\,w(n/A,t/A). \tag{9}
$$

Widths below $\xi$ can be bounded above by enlarging to $\xi$,
costing $O(\xi)$ on the scale in (5) since $V$ has bounded mean.
At most $O(1)$ endpoint indices cost $O(RA^3)$ terms altogether.
The line $n=0$ contributes a relative $O(1/A)$ in this argument.

### Proof of (5)

We show that the average with weight $r$ of

$$
 \frac{V(r)}{A^2}
 \sum_{\substack{1\le n\le A,\ t\in\mathbb Z\\
 t\equiv 2(n+1)-nr\bmod4\\(nr+t,q)=1}}
 w(n/A,t/A)
$$

tends to $\frac12\int_0^1\int_{\mathbb R}w(u,v)\,dv\,du$.
First truncate both $V$ and the coprimality condition at primes
$\ell\le Z$ with $Z$ fixed. For each $n,r$, the allowed
proportion of $t$ is then
$\frac14\prod_{\ell\le Z,\ \ell\mid q}(1-1/\ell)$ by the Chinese
remainder theorem. The truncated $V$ cancels this to $1/2$.
The weighted Riemann sums converge uniformly in $r$ since all
periods divide a fixed integer.

The tail in $V$ was controlled in Section 2. For the omitted
coprimality tests we may estimate the unweighted fraction of
discarded triples, then use Cauchy–Schwarz with the second moment
of $V$. For $Z<\ell\le\min(A,\sqrt R)$, the proportion of indices
with $\ell\mid q$ is $O(1/\ell)$ by Brun–Titchmarsh, and at each
such index $O(1/\ell)$ of the $O(A)$ values of $t$ have
$\ell\mid nr+t$. The total is $O(1/Z)$. For larger $\ell>Z$,
fix $n,t$. Any common divisor prime divides the nonzero integer

$$
 13t^4+2t^2n^2-3n^4 .
$$

It is nonzero because $13s^2+2s-3$ has no rational root.
It is $O(A^4)$, so there are boundedly many prime divisors
above $\min(A,\sqrt R)$, as $A\le R$. Each such prime up to
$\sqrt R$ costs $O(1/A)$ in the index average. Above $\sqrt R$
the trivial count of at most four residue classes gives
$O((\log R)/\sqrt R)$ even when the prime exceeds $R$.
This proves the claimed tail estimate by taking $R$ and then $Z$
to infinity.

Finally the integral is $\int_0^1 2(3+u)^2/13\,du=74/39$.
Equation (9) gives the factor $(74/39)/8=37/156$.
The prime number theorem yields
$\sum_{aR<r\le bR}r\sim(b^2-a^2)R^2/(2\log R)$ over primes.
Letting $\xi\to0$ and squeezing (8) proves (5).

## 4. The missing scale

For (1) it would already suffice to find a prime in one specified
class just below $X_r\asymp d^2$, in length $d^{5/4-\epsilon}$
for some fixed $0<\epsilon<1/4$ and unbounded prime $r$.
For instance $r\equiv7\bmod12$ ensures the class is reduced by the
gcd test above. The fixed residue $-1$ for the second coefficient
allows length $d^{3/2-\epsilon}$. Both lengths are below $P^{3/4}$
at height $\asymp P$, with modulus $\asymp P^{1/2}$.

* [Koukoulopoulos, Theorem 1.3](https://arxiv.org/pdf/1405.6592#page=3)
  averages over moduli and starting points and needs
  $Q^2\le h/P^{1/15+\epsilon}$ at length $h$. Here $Q^2\asymp P$.
  The dispersion estimates of [Li, Theorem 1.1](https://arxiv.org/pdf/2602.20917#page=3)
  allow large factored moduli in a fixed class. Even for $-1$, their
  aggregate error scale $P/(\log P)^K$ exceeds the expected count
  over these sparse indices, at most $P^{3/8+o(1)}$ for that route.
  Even the GRH estimate in [Dudek–Lee, Theorem 1.1](https://arxiv.org/pdf/2612.01218#page=2)
  requires $h\gg\varphi(d)\sqrt P\log P=P^{1+o(1)}$ in this range.
* Equation (6) requires a small root $m/2$ of $-p\bmod q$, usually
  with composite $q$ allowed. [Dunn–Kerr–Shparlinski–Zaharescu,
  Theorem 1.10](https://arxiv.org/pdf/1908.10143#page=10) uses
  prime modulus and a prime cutoff at most the modulus.
  [Shparlinski–Xiao, Corollary 2.13](https://arxiv.org/pdf/2601.10113#page=9)
  uses prime modulus, an invertible shift and a prefix discrepancy
  bound of scale $q^{7/4+o(1)}$ at cutoff $\asymp q^2$.
  Here the shift is zero and even the full interval has length
  $O(q^{3/2})$. Also $p\equiv3\bmod4$ by
  [the residue test](unequal-secondary-sieve.md#7-prescribing-the-residue-and-summing-over-the-index),
  so $p$ cannot be the norm in a
  [Gaussian prime sector count](https://arxiv.org/abs/2008.11325).

These comparisons concern the stated estimates. They do not preclude
a different use of the methods. The unconditional construction in
[the two-variable sieve](unequal-secondary-sieve.md) still allows
products of two or three primes.

### A support obstruction to a dense Type II comparison

Consider the arbitrary-coefficient Type II estimate in
[Ford–Maynard, §1, (II)](https://arxiv.org/pdf/2407.14368#page=2).
The following elementary test rules out some ranges before one tries
to estimate any exponential sums.

Let $a$ have support $S$ in $(X/2,X]$ with $|S|\le X^{\sigma+o(1)}$.
For fixed $0<u<1$, take a box $m\asymp X^u$, $n\asymp X^{1-u}$
of fixed positive relative widths wholly inside $X/2<mn\le X$.
For (II), take $u$ in the interior of the allowed range for the
exponent of $m$, so that the whole box is admissible for large $X$.
If $\max(u,1-u)>\sigma$, there are indicator weights $\xi_m,\kappa_n$
supported on this box with

$$
 \left|\sum_{m,n}\xi_m\kappa_n(a_{mn}-1)\right|\gg X.
$$

Indeed, on the longer side delete every divisor of every member of
$S$. This deletes at most $\sum_{s\in S}\tau(s)\le X^{\sigma+o(1)}$
indices by the divisor bound. Use the surviving indices and the
whole shorter side. Every selected $a_{mn}$ vanishes, while
$\gg X$ pairs survive. This works for any normalization of $a$.
It also works with $1$ replaced by $b_{mn}\ll X^{o(1)}$ if its
sum over the box is $\gg X$, since the lost mass is $o(X)$.

Even a comparison with the indicator of a shorter interval of length
$Y\ge X^{\sigma+\delta}$, for fixed $\delta>0$, fails on the scale
$Y$ whenever $\gg Y$ products in the box lie in that interval.
In fact, for $v=\max(u,1-u)$ each deleted index has
$O(1+Y/X^v)$ partners contributing to the indicator. The total loss
is $O(X^{\sigma+o(1)}(1+Y/X^v))=o(Y)$.

In the [square-root box](unequal-secondary-sieve.md#3-a-large-box-respecting-the-rounding-condition)
and [its parity variant](unequal-parity-almost.md#5-three-prime-factors-at-the-square-root-scale),
put $\epsilon=1/200$, $H=r^{2-\epsilon}$. For fixed prime $r$,
$(m,D)=(4j,4l)$ or $(4j+2,4l+1)$, where $H<l<2H$ and $j$ runs
over an interval of length $H$ starting at $4H$ or $39r^2/32+4H$,
respectively. Thus both parameters vary over widths $4H$ and the
support is $O(H^2)=O(r^{3.99})$. The rounding restriction puts
$2j/r$ within $r^{-\epsilon}$ of a half-integer or an integer,
respectively. There are $O(r^{1-\epsilon})$ permitted residues per
period $r$, giving $O(H^2r^{-\epsilon})=O(r^{3.985})$ candidates.
Since $X\asymp r^8$, even the first bound rules out every fixed
split at fixed $r$, including the interval comparison above at
$Y\asymp qH\asymp X^{5.995/8}$. Pooling all $r$ gives $\sigma=4.985/8$, so
only $1-4.985/8\le u\le4.985/8$ escapes this test.

For the [cubic construction](unequal-parity-almost.md#1-the-lattices-without-a-primality-assumption-on-the-parameter),
$m=(39r+11)r/8+2$ is fixed by $r$ and $D=O(r)$. Even after pooling
all $r\asymp X^{1/8}$ one may take $\sigma=1/4$, ruling out every
fixed split. These obstructions concern the indicated boxes and
dense comparisons with arbitrary weights. They leave open estimates
using special arithmetic weights or a sparse comparison sequence.
