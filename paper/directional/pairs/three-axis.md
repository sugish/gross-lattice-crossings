# Prime-order marks on one shortest axis

Use the [three-dimensional experiment](three-guide.md) with zero translation,
$M=2^{m-1}$, the first $m$ odd primes $q_i$, and $(4\pi/3)u^3=x/M$
for fixed $x>0$. Let $s=\lambda_1(L)$. Choose **one** shortest vector $v$
and set
$$
             x_i=a_i v/q_i \pmod L,\qquad q_i\nmid a_i .
$$
The natural choice is $a_i=1$. The vector $v$ is primitive, so these
points have the prescribed exact orders. Ties, signs and nonzero residues
may be chosen by any measurable rule, even depending on the lattice.

**Proposition.** Take $m\to\infty$. Use Haar probability, or either
arithmetic shape law of the [transfer note](three-transfer.md) under
its effective input (1) and $\eta_p=p^{-2\kappa/(d+1)}\log(2p)=o(M^{-1})$.
For instance $m\le(2\kappa/(d+1)-\epsilon)\log_2 p$ suffices for fixed
$\epsilon>0$. Uniformly for integers
$(6+\epsilon)\log m/\log\log m\le r\le M$,
$$
  \frac{\mathbb E (Y_u)_r}{(M)_r}
     \sim \Pr(Y_u=M)\sim \frac{4x}{\zeta(3)M}.                    \tag{1}
$$
Thus if $2^{r-1}/(m\log m)\to\lambda\in(0,\infty)$, the moment is
asymptotic to $4x M^{r-1}/\zeta(3)$ and its logarithm divided by $m$
tends to infinity for **every** such $\lambda$. The lower cutoff on $r$
is sufficient, with no optimality claim. This rules out extending
the $2/e$ threshold by equidistribution of shapes alone. The theorem
with conditionally independent uniform marks remains unchanged.

## The shortest axis

Write $\|z\|_{\mathbb R/\mathbb Z}$ for distance to the nearest integer.
Exactly
$$
                 d(zv,L)=s\|z\|_{\mathbb R/\mathbb Z}.
$$
Subtract a nearest integer multiple of $v$. The residual vector has
length at most $s/2$, and every nonzero lattice vector is at distance
at least $s-s/2$ from it. In particular $s\le 2u$ implies $Y_u=M$.
For $a_i=1$ the exact cutoff is $s\le u/C_m$, where
$C_m=\max_\sigma\|\sum_i\sigma_i/q_i\|_{\mathbb R/\mathbb Z}$.

For small $R$, Haar probability satisfies
$$
  \Pr(s\le R)=\frac{2\pi}{3\zeta(3)}R^3+O(R^6).
$$
Indeed the leading term counts unoriented primitive lines by the
[primitive-frame formula, §2](three-minima.md) with $k=1$, giving the
ball volume divided by $2\zeta(3)$.
Two distinct such lines give independent primitive vectors $v,w$.
Complete $v$ in their saturated plane to a basis $v,z$ with
$w=h v+d z$, $0\le h<d$, $d\ge1$, by changing the sign of the second
generator and reducing $h$. The $k=2$ formula bounds the expected
ordered pair count by $O(R^6\sum_{d\ge1}d\,d^{-3})$, since replacing
$z$ by $hv+dz$ has Jacobian $d^3$.
For the arithmetic samples the [comparison (4)–(5)](three-transfer.md)
at fixed small dilation gives $\Pr(s\le R)\ll R^3$ for $R\ge u$,
and the same leading equivalent at $R=Tu$ for fixed $T>0$ by letting
the dilation tend to zero. For any fixed dilation the additive
comparison error is $O(\eta_p)=o(u^3)$.
In particular $\Pr(s\le2u)\sim4x/(\zeta(3)M)$.

## Why larger lengths do not change (1)

Lift to the full sign cube, so the hit fraction $F=Y_u/M$ is unaltered.
Put $t=s/u$. We have $(Y_u)_r/(M)_r\le F^r$. For every fixed
$0<\rho<1$ the part $t>2+\rho$ contributes $o(M^{-1})$ as follows.

* For every fixed arc length $0<\delta<1$ some fixed prefix of the signs
  meets every open arc of that length, uniformly over the residues.
  To see this, consider subset sums of $2a_i/q_i$ modulo one, which
  differ from sign sums by a translation. For any infinite sequence of
  residues, if a limit point is irrational or rational of denominator
  $>4/\delta$, a finite set of its consecutive multiples has gaps
  $<\delta/2$. Approximate these multiples by partial sums of distinct
  terms sufficiently close to that point. Otherwise all limit points
  belong to a finite set of rationals of common denominator $B$.
  Assign each term to a nearest such point. On one side of one point
  there is a subsequence with divergent sum of $1/q_i$, by divergence
  of the reciprocal prime sum. The deviations
  tend to zero and are at least $1/(Bq_i)$ in magnitude eventually.
  Group this subsequence in blocks of $B$ terms. The block sums modulo
  one have lifts of one sign tending to zero with divergent absolute
  sum, so partial sums starting sufficiently late cover a full turn
  with steps $<\delta$. Finally the prefix property persists under
  extension. Compactness of the product of the finite residue sets
  gives one prefix length $D$ for all sequences.
  Taking $\delta<1-2/(2+\rho)$ and fixing the remaining signs gives
  $F\le1-2^{-D}$ for $t>2+\rho$. This also proves $C_m\to1/2$.
  On $2+\rho<t\le6$ the required estimate follows from
  $\Pr(t\le6)\ll 1/M$ and $r\to\infty$.
* Put $P_j=\prod_{i\le j}q_i$. On $2P_j<t\le2P_{j+1}$, $j\ge1$,
  fixing all but the first $j$ signs gives $F\le2^{-j}$.
  Distinct choices differ by a nonintegral fraction of denominator
  at most $P_j$, by reducing the numerator at a changed odd prime.
  Use these intervals through $t\le2q_m^2$. Then $j=O(\log m)$ since
  $3^j\le P_j<q_m^2$ and $q_m\sim m\log m$ by the prime number theorem.
  Each interval contributes $O(P_{j+1}^3 2^{-jr}/M)$, summably
  $o(M^{-1})$ since $\log P_{j+1}=O(j\log\log m)=o(jr)$ uniformly.
* On $2q_m^{2k}<t\le2q_m^{2(k+1)}$, $k\ge1$, two hits must differ
  at more than $2k$ positions by the same denominator argument.
  Disjoint Hamming balls of radius $k$ give
  $F\le\binom{m}{k}^{-1}\le(k/m)^k$.
  Since $s$ is bounded by Minkowski, only $k\ll m/\log m$ arise.
  The contribution multiplied by $M$ is bounded by a constant times
  $q_m^{6(k+1)}(k/m)^{kr}$. For $k\le\sqrt m$, use
  $\log(m/k)\ge\tfrac12\log m$ and $r\to\infty$. For larger $k$ use
  $\log(m/k)\ge\log\log m-O(1)$, so the logarithm of the bound is
  $\le-(\epsilon+o(1))k\log m$. Both sums are $o(1)$.

Squeeze between $\Pr(t\le2)$ and $\Pr(t\le2+\rho)+o(M^{-1})$ and
send $\rho$ to zero. This proves (1).

## A necessary test for other marking rules

Let $A=\{s\le2u,\ \lambda_2>2q_m u\}$. Then $\Pr(A)\sim 4x/(\zeta(3)M)$.
The excluded joint event has Haar probability $O(q_m^2u^6)$ even after
a fixed small dilation by [Theorem 1](three-minima.md). For arithmetic
shapes comparison (4)–(5) adds $O(\eta_p)$, still $o(M^{-1})$ in total.
For **arbitrary** marks of the prescribed
orders, on $A$ one has
$$
 Y_u>M/2\quad\Longleftrightarrow\quad Y_u=M
 \quad\Longleftrightarrow\quad x_i\in(\mathbb Rv+L)/L\text{ for every }i .
$$
A strict majority forces two hits differing only in sign $i$ for each
$i$. Subtraction lifts $2x_i$ to a vector of length $\le2u$. Multiplying
by $q_i$ gives a lattice vector of length $\le2q_m u$, hence parallel
to $v$. Since $q_i$ is odd, $x_i$ itself belongs to that circle.
The converse follows from its covering radius $s/2$.

Consequently, to match the value $Cu^6B_2$ from
[(10)](three-transfer.md), where $C=(\pi^2+16)/(2\zeta(3))$ and
$B_2=\prod_i(q_i^2-1)/(q_i^3-1)$, divide by $\Pr(A)$ to obtain
$$
 \Pr(\text{all marks on that circle}\mid A)
 \ \le\ \left(\frac{9(\pi^2+16)x}{128\pi^2}+o(1)\right)\frac{B_2}{M}.
$$
This is a necessary condition only. The independent arithmetic result
(10) uses its own narrower range (7). Independent marks give exactly
$B_2/\prod_i(q_i+1)$ on the left. For a proposed moment bound alone,
the same test gives the upper bound
$\mathbb E(Y_u)_r/((M)_r\Pr(A))$ on that conditional probability.

**Formal scope.** [ThreeAxis.lean](../../../lean/GrossCrossings/Directional/ThreeAxis.lean)
proves the nearest-lift criterion, the implication from a strict
majority to a short lift of every doubled mark, and the equivalences
on the gap region for the full sign cube. The probability estimates,
the uniform covering by prefix sums and the asymptotic (1) are paper proofs.
