# Combining two bilinear ranges below the transition

The small factor in [the first sieve](strip-primes.md) and the
larger factor in [the single-strip estimate](strip-bdh.md) play
different roles. The first gives a lower sieve with an explicit loss
on products of three primes. The second recovers part of that loss.
We use just one interval in the Ford–Maynard sieve theorem.

**Theorem.** Let $U(p)$ be the largest first strict primitive excess
over ordered Gross lattice types of unequal minima, and put
$\Delta(p)=\sqrt{64/(13\sqrt3)}\,p^{3/4}-U(p)$.
Fix $1/6<t<9/52$, $c>0$, $Q\ge1$ and a reduced class $a\bmod Q$.
With $L=\log P$, for all sufficiently large $P$,

$$
 \frac{P^{13/8-4t}}{L^3}
 \ll_{t,c,Q}
 \#\{P<p\le2P:\ p\text{ prime},\ p\equiv a\bmod Q,\
                  \Delta(p)\le c P^{3/4-t}\}
 \ll_{t,c} \frac{P^{13/8-4t}}{L^2}.                     \tag{1}
$$

Thus every sufficiently large dyadic interval contains such primes
with $\Delta(p)\ll_{\epsilon,Q}p^{15/26+\epsilon}$ for each fixed
$\epsilon>0$. This saves any fixed power below $1/156$ over $7/12$.
The fixed multiplier at $15/26$ and the square-root correction remain outside
this argument. We make no claim of optimality for the sieve.

The [extended count](strip-edge.md) reaches $1/6<t<7/40$ by also treating four-factor terms.

## 1. Analytic inputs

Use [the same moduli, windows and normalization](strip-primes.md#1-positive-weights-on-witnesses)
with $h=P^{-t}$, $Y=hP$, $R=P^{1/8}$, $D=h^2\sqrt P$, $x=2P$.
In particular $J=hP^{1/4}\gg P^{1/14}$, and the choice of a sufficiently
small fixed roughness exponent $\kappa>0$ there still works. No lower
bound on $Dh$ occurs in the deterministic construction. Restrict the
normalized sequences $a_n,b_n$ to $n\equiv a\bmod Q$, and write
$w_n=a_n-b_n$. In the notation of
[Ford–Maynard, Sections 4 and 7](https://arxiv.org/pdf/2407.14368)
(FM), take

$$
 \theta=7/104,\qquad \gamma=59/104,\qquad
 \beta=0.1537,\qquad \nu=\beta-\theta=11231/130000 .
$$

For the second bilinear range put $q_0=0.3462$, $q_1=0.3781$.
The strict inequalities we need are

$$
 \gamma<1-5t/2,\qquad
 4t-5/8<\theta<\beta<1/2-2t,\qquad
 2t<q_0<q_1<(2-5t)/3.                               \tag{2}
$$

The Type I and both bilinear estimates below save a fixed power for
fixed $t$, so fixed log powers and divisor powers are harmless.

* For (I), apply [the longer Type I estimate](strip-mean-plus.md),
  including the interval argument and the treatment of nonunits from
  [the original proof](strip-mean.md#5-arbitrary-intervals-and-divisor-weights).
  The latter argument only needs a power saving with room to shrink
  the cells, $Y/x^\gamma$ growing by a power, and roughness. In a
  [fixed residue class](strip-classes-i.md), the cutoff in the first
  frequency grows by the fixed factor $Q$, the squared multiplicities
  for $s\ne0$ increase by at most $Q$ by Cauchy, and the derivative
  at $s=0$ is divided by $Q$. Thus the longer range still applies.
* Use [the small factor](strip-small.md) for (II), and
  [Sections 1 and 7 of the larger-factor bound](strip-bdh.md)
  for the additional range $P^{q_0}\le m\le x^{q_1}$. The moduli
  satisfy its divisor bound, with $1/4-t>0.06$. The cutoffs in $v$
  form a bounded family on the required scale. Both estimates permit
  the fixed class by expanding its indicator in characters modulo $Q$
  and absorbing the two character factors in the coefficients. The
  comparison between $RD$ and the actual number of labels loses
  $O(L^2)$ at most.
* For (b) see [the extended comparison estimate](strip-regular-plus.md).
  Alternatively, in [the proof of prime-product regularity](strip-regular.md) and
  [its progression version](strip-classes-b.md), use the threshold
  $P^{0.435}$ for a large variable and truncate the Fourier integral
  at $P^{0.175}$. Indeed $t<0.4\cdot0.435$, so the prime number
  theorem on lengths at least $M^{0.60}$ still applies after the
  logarithmic shortening. In the complementary case
  $t<0.175<0.18$ gives both rapid decay above the cutoff and the
  same mean squares below it. The convex-box argument with threshold
  $0.44$ is unchanged. In every test of (b.2) each coordinate is
  above $\beta>0.15$ since $\nu>\theta$ and the subsums avoid
  $[\theta,\beta]$, and $k\le6$. Thus (b.2) holds and
  $\sum_p b_p\sim P/(\varphi(Q)L)$, giving (b.1).
* The divisor moment proof of [the first part of (w)](strip-mean.md#5-arbitrary-intervals-and-divisor-weights)
  works since $\gamma>1/2$. The lower estimate is now
  $w_n\ge-b_n\ge-x^{0.049}$ since $t-1/8<0.049$. Use
  [the localized boundary estimate](strip-mean.md#6-the-pointwise-hypothesis-in-the-polytope-argument)
  in FM Proposition 7.22 with $\rho=0.049$ and $\zeta=\sigma=\nu$.
  Its error exponent $1+\rho-\nu$ is below $1-\nu/10$.
* For [the repeated-factor condition (S)](strip-transfer.md#1-inputs-and-conclusion),
  the second moment in [the small-factor proof](strip-small.md#5-forgetting-multiplicities)
  gives $\sum_n a_n^2\ll P^{1+(4t-5/8)+o(1)}$ after normalization.
  Indeed the unnormalized second moment is
  $\ll P^{o(1)}\mathcal W$ with $\mathcal W=P^{13/8-4t}$, and
  the scale factor is $O(PL^2/\mathcal W)$. Also
  $\sum_n b_n^2\ll P^{1+0.049}$ by the pointwise bound and total
  mass. At most $O(P^{1-\nu})$ integers have a prime square divisor
  with prime at least $P^\nu$. Cauchy gives (S) with a power saving
  since $4t-5/8<\theta<\nu$ and $0.049<\nu$.

## 2. One sieve weight and a second cancellation

Let $\mathcal R,\mathcal H,\mathcal Z$ be as in FM Definition 4.3
and (7.1). Use [the same weight and sign calculation](strip-transfer.md#2-support-and-transfer)
with $b=\beta$ and $c_0=(1-b)/2$. We check its scope at the new
parameters. Since $2\theta<\beta$ the small coordinates in any
fundamental vector together have mass below $\theta$, and every
other coordinate exceeds $\beta$. As $\theta<\nu<\beta$, every
coagulated block of size at least $\nu$ exceeds $\beta$, and the
total of all smaller blocks is below $\theta$. Conversely, in a
vector of sum one with all coordinates above $\beta$ and at least
two coordinates, split each coordinate at least $1-\gamma$ in half.
Every half lies between $(1-\gamma)/2>\beta$ and
$(1-\beta)/2<1-\gamma$. This gives a fundamental vector, and hence
$\mathcal H$ is exactly the union of the $D_k$ of the cited proof,
$2\le k\le6$. The support bound $1/2+\psi\le1/2+\theta=\gamma$
is sufficient, since [FM (7.1)](https://arxiv.org/pdf/2407.14368#page=35)
is non-strict for $G_1$.

In particular the convolution $F=\mathbf1\star g$ on $\mathcal H$
is nonpositive, including its faces. The $k=6$ check uses
$1-4b<c_0$. For $k=5$ every coordinate is at most $1-4b<1/2$,
since $b>1/8$. The remaining checks use $c_0=(1-b)/2$ and $b>0$.
On the ordered three-coordinate region put

$$
 E=\{\mathbf u\in D_3:\ u_1\le u_2\le u_3\le1/2,\
                u_2\text{ or }u_3\in[q_0,q_1]\}.
$$

There $F=-2$ since every pair sums to at least $1/2$.

For clarity, retain the divisor weight $H(n)$ of FM (7.13)–(7.14)
and the composite set $\mathcal N_{\rm FM}$ of (7.12).
By [the proof up to (7.15)](https://arxiv.org/pdf/2407.14368#page=54),
using Section 1 and the repeated-factor convention of
[the first transfer](strip-transfer.md#3-pointwise-sign-including-endpoints),

$$
 \sum_{p} w_p+\sum_{n\in\mathcal N_{\rm FM}} w_n H(n)
       =o(P/L).                                         \tag{3}
$$

Indeed Lemma 7.21 uses (I), and Proposition 7.19 uses the first
bilinear range with the localized estimate stated above. On
$\mathcal N_{\rm FM}$ the weight vanishes unless the normalized log
vector $\mathbf v(n)$ lies in $\mathcal H$, where it equals
$F(\mathbf v(n))$ up to the exceptional integers of (S). Their
contribution remains power small after divisor weights.

We now show

$$
 \sum_{\mathbf v(n)\in E} w_n=o(P/L).                    \tag{4}
$$

Write $n=p_1p_2p_3$ with the primes in increasing order allowing
ties. Split $E$ disjointly according as $u_3\in[q_0,q_1]$, or only
$u_2$ is in this interval. Use the selected prime as $m$ and the
product of the other two as the complementary variable. Before
imposing any mixed inequalities, keep the rectangular restriction
$P^{q_0}\le m\le x^{q_1}$. The other variable is a product of
two primes with a unique weakly ordered factorization.

Here is a direct separation of every remaining cut, including
strict inequalities. By rationality and clearing denominators
each cut compares two monomials in the three primes with
nonnegative integer exponents. Each monomial is at most $x^A$
for some fixed $A$. Distinct values have logarithms separated
by at least $x^{-A}$. A smooth function of their log difference
can therefore realize either convention at equality, with the
transition contained in $(0,x^{-A})$ or $(-x^{-A},0)$.
Cut the function off beyond $2A\log x$ in absolute value.
Its Fourier transform has $L^1$ norm $O_A(\log x)$ by using in
turn the trivial bound, one integration by parts and two integrations
by parts, with derivative norms $O(1)$ and $O(x^A)$.
The Fourier twists have modulus one and separate into functions of
$m$ and the two ordered complementary primes. There are only a
fixed number of cuts, and the support $P<n\le x$ belongs to $w_n$.
Consequently the second bilinear estimate gives (4) with a power
saving. This step only uses its actual interval of factors.

Removing the $E$ term in (3) by (4), the sign $F\le0$ and
$w_n\ge-b_n$ give

$$
 \sum_p a_p\ge\sum_p b_p+
 \sum_{\mathbf v(n)\in\mathcal H\setminus E} b_n F(\mathbf v(n))
 +o(P/L).
$$

The remaining ordered regions are finite disjoint unions of
polytopes. Applying the comparison estimate to each as in FM
Lemma 7.20 gives the integral bound from the first transfer with
just the three-factor loss over $E$ removed. The
[rational calculation](strip-double-margin.md) gives a constant
above $0.0486$, so for sufficiently large $P$,

$$
                  \sum_p a_p\ge 0.048\,\sum_p b_p .
$$

## 3. Distinct primes

In the original weights this gives $\gg_Q\mathcal W/L^3$.
The [collision bound](strip-small.md#5-forgetting-multiplicities)
is $O(P^{o(1)}\mathcal W(Dh+h))=o(\mathcal W/L^3)$, even without
the progression condition. It applies since $1/6<t<3/16$.
Thus [the same passage to distinct primes and fixed multipliers](strip-primes.md#3-distinct-primes-and-fixed-multipliers)
proves the lower bound of (1). In particular one may use any
sufficiently small fixed multiple of $P^{-t}$ for $h$, since every
analytic exponent in (2) has strict slack and the rescaled smooth
weights stay in bounded families for that fixed multiplier.
The upper bound follows from
[the unrestricted estimate (3)](unequal-sharp.md) with
$V=cP^{3/4-t}$.

## 4. Verification and consequences

[StripDouble.lean](../../../lean/GrossCrossings/Directional/StripDouble.lean)
checks the power comparisons for the two bilinear intervals, including
the choice of cutoff for the short vectors, and the endpoints $15/26$
and $97/104$. It does not prove the estimates for the sums. For the
integrals run [the exact checker](check_strip_double.py).
The [joint application](strip-slope.md) also prescribes a limiting
value of the unrestricted maximum divided by the prime.
