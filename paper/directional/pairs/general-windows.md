# Short intervals at powers of integers

The prime estimate for [eighth powers of primes](simultaneous-all.md)
uses a fourth moment and relative widths $P^{-u}$ with $u<1/4$.
Here the centers may be any fixed powers of integers, the set of
indices may be thinned, and the range extends to $u<13/30$ for
any fixed power. An eighth moment permits $u<10/21$, including
at eighth powers of primes.
The width is common in relative units.
We count with multiplicity if windows overlap. There is no hypothesis
on prime gaps, and the estimates can be ineffective.

## 1. The estimate and the moment condition

Use the following data from [the prime estimate, §1](simultaneous-all.md#1-the-prime-estimate).

* Fix $a>0$. Let $Q=P^{a+o(1)}$ be eight times an odd squarefree
  integer with largest prime factor $O(\log Q)$. Let $E$ be a coset
  of a subgroup of index $h$ in the units modulo $Q$ whose quotient
  has exponent dividing two. Thus $h=P^{o(1)}$ and
  $h\mathbf1_E=\sum_\chi s_\chi\chi$ uses only real characters.
* Let $x_j=PD_j$ for $1\le j\le K$, where $K\ge1$ and all $D_j$
  belong to a fixed compact subinterval of $(0,\infty)$. Write
  $b=P^{-u}$, $u\in[u_-,u_+]$, and take $f\in C_c^\infty(\mathbb R)$
  fixed. Put $g(y)=f((y-1)/b)$.

**Theorem.** Take any fixed exponents

$$
 0<u_-\le u_+<\tau\le 13/30,\qquad T=P^\tau.
$$

There is a $\sigma_0>0$ such that the following condition suffices.
For some fixed $\nu>0$, $0\le\sigma<\sigma_0$ and uniformly for
$|a_j|\le1$, suppose

$$
 M(t)=\sum_j a_jD_j^{-1-it},\qquad
 \int_{-T}^T |M(t)|^\nu dt\ \le K^\nu P^{\sigma+o(1)}.           \tag{1}
$$

Take the [exceptional real zero](near-one.md#relative-saving)
$1-\delta_1$ for this range of heights, with
$\omega=\min(1,\delta_1\log Q)$, and let $s_E$ be the coefficient
of its induced character, zero if missing. Without an exception
take $\omega=1$ and omit the term containing $\delta_1$. Then

$$
 \sum_j\left|
  \frac h{x_j}\sum_{\substack{p\ {\rm prime}\\p\bmod Q\in E}}
       (\log p)\,g(p/x_j)
  - b\left(\int_{\mathbb R} f\right)(1-s_E x_j^{-\delta_1})
 \right|=o(bK\omega).                                         \tag{2}
$$

For the corresponding **signed sum**, one may instead prescribe
a single set of coefficients $a_j$ of modulus at most one,
multiplying each difference by $a_j$ and omitting the absolute
values. In that case only (1) for those coefficients is needed.
The constant $\sigma_0$ can depend on $a$ and the fixed smoothness
bound on $Q$. It need not depend on $\nu$.
For $\nu\le8$, Section 7 extends the theorem to $\tau<10/21$
upon decreasing $\sigma_0$.
For a fixed bounded interval of positive length in place of $f$
use smooth majorants and minorants as in
[the sharp-endpoint argument](simultaneous-all.md#5-sharp-endpoints)
to obtain a relative asymptotic for the unweighted sum over centers.

## 2. Which powers and how many centers?

Fix $d>0$, $\lambda>0$, $R=P^{1/d}$. Take
$x_r=(r/\lambda)^d$ on **any** subset of $K$ distinct positive
integers in $[c_1 R,c_2 R]$ for fixed $0<c_1<c_2$. For every
fixed integer $k\ge1$ we have

$$
 \int_{-T}^T |M(t)|^{2k}\,dt
   \ll (T+R^k)K^k P^{o(1)}.                                 \tag{3}
$$

Indeed $M^k$ is, up to a common phase, a Dirichlet polynomial on
$m\asymp R^k$ with frequencies $-d\log m$. Each coefficient is
bounded by a constant times the number of ordered factorizations
of $m$ into $k$ factors, hence by $P^{o(1)}$ by the divisor bound.
Their absolute sum is $O(K^k)$, so their squared sum is at most
$K^k P^{o(1)}$. Integrate the square, bounding the integral off
the diagonal by $O_d(R^k/|m-n|)$ and using
$2|b_m b_n|\le |b_m|^2+|b_n|^2$ for the coefficients. The harmonic
loss is absorbed in (3).

Thus for $K=P^{\alpha+o(1)}$ and $\tau\le13/30$ the sufficient
condition is

$$
 \max(\tau,k/d)-k\alpha<\sigma_0                              \tag{4}
$$

for **some** fixed $k$. At $13/30<\tau<10/21$ the same test suffices
with **$k\le4$**, since Section 7 requires $\nu=2k\le8$.
Taking $k=\lceil d\tau\rceil$ works for all
$K\ge R P^{-\epsilon}$ if $k\epsilon<\sigma_0$ and the chosen
$k$ is admissible.
The absolute lengths are of order $P^{1-u}$ for a fixed interval
in the scaled variable. At the eighth powers, $k=3$ works for
$\tau\le3/8$, and $k=4$ suffices throughout $\tau<10/21$.
Thus any fixed exponent $0<d\le8$ permits the latter choice
on every subset with $K\ge RP^{-\epsilon}$ for sufficiently
small fixed $\epsilon>0$. A denser grid
can instead use [the spacing argument](spaced-centers.md).
No minimality of (4) is claimed.

## 3. Frequencies of small measure

We give the proof for the signed sum. Aligning the phases then
gives (2). Use the same fixed smooth cutoff $w$ as in
[the Mellin inversion](simultaneous-all.md#2-a-small-set-of-frequencies),
equal to one near all $D_j\operatorname{supp} g$, and use the same
$G(t),A_\chi(t)$ there. Thus the quantity to analyze is

$$
 \frac1{2\pi}\sum_\chi s_\chi\int_{\mathbb R}
          G(t) M(t) A_\chi(t)\,dt,
 \qquad G(t)\ll_B b(1+b|t|)^{-B}.
$$

The prime-power and Euler-factor cost $O(KP^{-1/2+o(1)})$
is negligible as $u_+<1/2$, and the tail past $T$ saves any
fixed power since $\tau>u_+$. Take small fixed $\eta,\kappa>0$ and
write

$$
 \mathcal E=\{t\in[-T,T]: |t|\le P^\eta
                       \text{ or }|M(t)|>K P^{-\kappa}\}.
$$

Its measure is at most $P^{\max(\eta,\sigma+\nu\kappa)+o(1)}$
by (1). The [near-one bound (4)](near-one.md#relative-saving) at this polynomial
height gives $s_0>0$ such that the zeros with real part above
$1-s_0$, excluding the possible exception, have total weight
$o(\omega)$ with weight $P^{\Re\rho-1}$ up to height $2T$.
Here the principal character is included at the full height.
This is the only zero estimate needed beyond the unit-interval
count and Siegel's bound $\omega=P^{-o(1)}$.

The argument on $\mathcal E$ in the Mellin calculation now goes
through verbatim with $|M|\ll K$ if
$\max(\eta,\sigma+\nu\kappa)<\min(s_0,1-\tau)$. Indeed the
pointwise errors from the other zeros and the explicit formula
are $O(P^{-s_0+o(1)}+P^{-1+\tau+o(1)})$. Each near-one zero
costs just $O(bK P^{\Re\rho-1})$ after integration. The pole and
the exceptional zero recover the two main terms, since their
transforms decay rapidly outside $|t|\le P^\eta$.

## 4. The range below one third

For $\tau<1/3$ put $V=P^{1/3}$ in
[Vaughan's identity](simultaneous-all.md#3-the-complementary-frequencies).
Write $\mathcal F=[-T,T]\setminus\mathcal E$.
The two factors of the last term have length at least a constant
times $T$. For any dyadic factor of length $H$, coefficients
$O(P^{o(1)})$, the normalized polynomial $H^{-1}\sum c_n n^{it}$
has squared integral on $[-T,T]$ at most
$P^{o(1)}(1+T/H)$, uniformly after a common shift of the frequency.
This follows by the same harmonic sum as (3).
Separate $w$ by Mellin inversion and use Cauchy–Schwarz as before.
The contribution on $\mathcal F$ is $O(bK P^{-\kappa+o(1)})$.

For later use, consider the more general Type I case with a free
variable $n$ of length $N\gg P^{1/3}$, and a remaining product
$m\ll P^{2/3}$ with $mN\asymp P$. Require $N/T$ to grow by a
fixed power, so that $bN$ does also. Its inner sum is

$$
 \sum_n \chi^*(n)L(n)W_m(n/N)(mn/P)^{it},                     \tag{5}
$$

where $\chi^*$ is the primitive inducer, $L=1$ or $\log$ and
$W_m$ are smooth on a common compact subset of $(0,\infty)$
with all derivatives uniformly bounded. The outer coefficients
are $O(P^{o(1)})$. The first two terms of Vaughan have exactly this
form with $N=P/m$ and $m\le V^2$. Here $N/T\ge P^{1/3-\tau}$.
Section 5 treats $\tau=1/3$ separately.

For the principal inducer replace the sum by its integral with error
$O_B(N\log P\,((1+T)/N)^B)$ for every positive integer $B$.
Indeed the sum minus integral is the integral of the first
derivative against a bounded periodic sawtooth of mean zero.
Successive integrations by parts use its bounded periodic
antiderivatives, subtracting their means at each step. The
integral itself is $O_B(N\log P\,(1+|t|)^{-B})$.
Thus on $\mathcal F$, where $|t|>P^\eta$, any fixed power is saved.

For a nonprincipal inducer, integrate first over the entire
frequency line. Mellin inversion inserts $g(mn/x_j)$, and the
[uniform short character sum](simultaneous-all.md#4-uniformity-in-the-interval-origin)
on length $O(bN)$ saves a fixed power. The tails past $T$ are
negligible. For subtracting $\mathcal E$, (5) is
$O(NP^{-c_2})$ for some $c_2>0$ independent of $\eta,\kappa$.
Use the same interval estimate followed by partial summation
up to a sufficiently small power of $P$ in $|t|$, then
[twisted differencing](twisted.md#1-twisted-sums-at-polynomial-heights)
as in the earlier Type I argument. We can use $N\gg P^{1/3}$
throughout for this latter bound, independently of $b$.
Choose $\sigma_0<\min(s_0,1-\tau,c_2)$ and $\eta,\kappa>0$
so small that $\eta<\tau$ and
$\max(\eta,\sigma+\nu\kappa)<\sigma_0$. This completes the
subtraction.

## 5. Crossing one third

Now let $1/3\le\tau\le13/30$.
The obstacle in the preceding proof is a product of three
variables all of length about $P^{1/3}$. We exhibit the
unrestricted variables using the fourth-order Heath-Brown identity.

Choose fixed $C_w$ above the support of $w$ and put
$V=(C_wP)^{1/4}$. On the support in question,

$$
 \Lambda=\sum_{j=1}^4(-1)^{j-1}\binom4j
     \mu_{\le V}^{*j} * 1^{*(j-1)} * \log.                     \tag{6}
$$

Indeed for the convolution identity $e$, the fourth power of
$e-\mu_{\le V}*1$ is supported on integers $>V^4$.
Expand its convolution with $\Lambda$ and use $1*\Lambda=\log$.
Split all variables into dyadic blocks, using a smooth partition
on the $1$ and $\log$ factors. There are $P^{o(1)}$ blocks.
For one block write $H_i\ge1$ for the lengths,
$H=\prod_i H_i\asymp P$ and $\alpha_i=\log H_i/\log H$.
The exponents sum to one. Every Möbius factor has
$\alpha_i\le1/4+o(1)$.

* If some $\alpha_i>1-\tau$, it is a free variable.
  Its length $N\gg P^{1-\tau}$ satisfies $N/T\gg P^{1-2\tau}$.
  Group the remaining variables into $m$, using the divisor bound,
  and apply (5) with the smooth dyadic weight included in $W_m$.
* If some subcollection has total exponent in $[\tau,1-\tau]$,
  group it and its complement separately. Both lengths are
  $\gg T$, so the squared-integral argument of Section 4 applies.

Suppose neither case occurs. Start with singleton groups and
merge any two groups whose combined exponent is below $\tau$
until this is no longer possible. Each group has exponent
$<\tau$ and each pair has sum $>1-\tau$. There must be at least
three groups since $2\tau<1$, and four are impossible by taking
two disjoint pairs. Thus there are exactly three. Each group
has exponent between $1-2\tau$ and $\tau$.

Section 6 treats these three groups in the entire stated range.
Here is an optional proof avoiding large-value theorems when
$\tau\le1/3+\varepsilon$ for sufficiently small fixed
$\varepsilon>0$ depending on $a$. Initially take
$\varepsilon<1/24$.

Each group contains a factor of exponent at least $1-2\tau$.
Indeed no subcollection within the group can have sum in
$[3\tau-1,1-2\tau]$, since adjoining a different group would
give a sum in $[\tau,1-\tau]$. If all factors in that group
had exponent below $1-2\tau$, they would all be below $3\tau-1$.
Adding them until reaching $3\tau-1$ would contradict the forbidden
interval, since $2(3\tau-1)<1-2\tau$ for $\tau<3/8$.
At $\tau=1/3$ three such groups are already impossible.
Since $1-2\tau>1/4$, the large factors are free.

Separate $w$ by Mellin inversion as before, with shift $v$ in
the common frequency. We can keep $|v|\le P^{1/5}/2$, losing an
arbitrarily small power-sized error by rapid decay. Normalize
each group's Dirichlet polynomial by its dyadic length. On
$|t|\le P^{1/5}$, two groups have bounded squared integral up
to $P^{o(1)}$ since their lengths are $\gg P^{1-2\tau}$.
The third is $O(P^{o(1)})$ pointwise. The saving from $M$ on
$\mathcal F$ therefore suffices.

For $P^{1/5}<|t|\le T$ a free factor in the third group has
normalized sum $O(P^{-c_4})$ for some $c_4>0$ **independent of**
$\varepsilon$. Indeed its length is $\gg P^{1/4}$ and
$P^{1/5}/2\le |t+v|\le 2P^{3/8}$. Apply
[the twisted estimate (2)](twisted.md#1-twisted-sums-at-polynomial-heights)
with lower exponents smaller than $\min(1,1/(4a))$ for the length
and $1/(5a)$ for the frequency, upper exponent larger than
$3/(8a)$, and use partial summation on the smooth dyadic weight
and possible logarithm. This includes the principal inducer.
The other factors of that group cost $P^{o(1)}$.
For the first two groups Cauchy–Schwarz now costs at most

$$
 P^{o(1)}(1+T/P^{1-2\tau})\ll P^{3\varepsilon+o(1)}.
$$

Take $3\varepsilon<c_4$. Even using $|M|\ll K$ the high-frequency
part costs $O(bK P^{3\varepsilon-c_4+o(1)})$. All logarithmic
losses, the $h$ characters and $1/\omega$ are absorbed. This
proves (2) in this smaller range.

## 6. Three groups up to the exponent 13/30

Use the three groups from Section 5, before its optional argument.
We no longer need a free factor inside these groups. Write $N_i$
for the lengths and reuse $\alpha_i$ for the **group** exponents.
Thus $N_i\asymp P^{\alpha_i}$ with

$$
 1-2\tau<\alpha_i<\tau,\qquad \sum_{i=1}^3\alpha_i=1.
$$

After separating $w$, the normalized group polynomials are
$A_i(t)=N_i^{-1}\sum_{n\asymp N_i} b_{i,n}n^{it}$, with
$|b_{i,n}|\le P^{o(1)}$ by the divisor bound. This includes any
frequency shift. We prove

$$
 \int_{-T}^T |A_1(t)A_2(t)A_3(t)|\,dt\le P^{o(1)}.              \tag{7}
$$

It suffices to consider one dyadic size for each polynomial,
say $|A_i|\asymp P^{-v_i}$, on a common set of measure $P^\beta$.
Sizes below $P^{-2}$ contribute negligibly by the trivial bounds.
There are $O((\log P)^3)$ triples of sizes, and $\beta\le0$
is immediate. We may also assume $v_i<\beta/2$ for every $i$.
Otherwise extract the corresponding supremum and apply
Cauchy–Schwarz on the set to the other two factors together.
Their product has squared integral at most $P^{o(1)}$, by the
divisor bound and length $P^{1-\alpha_i}\gg T$.

Here are the required large-value bounds. For the normalized
polynomial $A$ of length $N$ and threshold $z$, the measure of
$|A(t)|\ge z$ is bounded, up to $P^{o(1)}$, by each of

$$
 z^{-2}+T\min(N^{-1}z^{-2},N^{-2}z^{-6}),\qquad
 z^{-2}+(N^{-2/5}+TN^{-8/5})z^{-4}.                           \tag{8}
$$

These are the classical estimate (1.1) and
[Guth–Maynard, Theorem 1.1](https://arxiv.org/pdf/2405.20552#page=1).
To match the hypotheses, split into boundedly many dyadic
intervals if necessary, translate the time range to $[0,2T]$
by modifying coefficients by phases, and divide coefficients
by their common $P^{o(1)}$ bound. Apply the estimates at height
$Nz P^{-o(1)}$ to a maximal 1-separated set. The intervals of
radius one around it cover the level set.

We suppress additive $o(1)$ in the exponent comparisons below.
Formally one may pass to a subsequence where all exponents converge.
If any limiting $v_i\ge\beta/2$, the preceding Cauchy–Schwarz
bound costs at most $P^{o(1)}$. Otherwise the first term of each
estimate in (8) is negligible. We obtain

$$
 \begin{aligned}
  2v_i&\ge \beta+\alpha_i-\tau,\\
  6v_i&\ge \beta+2\alpha_i-\tau,\\
  4v_i&\ge \beta+\min(2\alpha_i/5,8\alpha_i/5-\tau).
 \end{aligned}                                                 \tag{9}
$$

Our goal is $\sum v_i\ge\beta$. The first two inequalities summed
separately prove this for $\beta\ge3\tau-1$ and for
$\beta\le2/3-\tau$, respectively. They already suffice when
$\tau\le5/12$. For the remainder assume

$$
 5/12<\tau\le13/30,\qquad 2/3-\tau<\beta<3\tau-1.
$$

Call an index large if $\alpha_i>5\tau/6$. There are at most two.

* **None.** The last inequality in (9) gives
  $4\sum v_i\ge3\beta+8/5-3\tau\ge4\beta$, since
  $3\tau-1\le8/5-3\tau$.
* **One.** Use the first inequality for that index, say $1$, and
  the last for the others. This gives
  $4\sum v_i\ge4\beta+8/5+2\alpha_1/5-4\tau
   \ge4\beta+8/5-11\tau/3\ge4\beta$.
* **Two**, say $1,2$. For $\beta\ge2\tau/3$ the first inequality
  gives $4v_i\ge\beta+8\alpha_i/5-\tau$ for each large index
  since $\beta+2\alpha_i/5\ge\tau$. Use the calculation for none.
  For $\beta<2\tau/3$ use also
  $4v_3\ge\beta-\max(0,\tau-2\alpha_3)$, the squared-integral
  bound applied to $A_3^2$. If $2\alpha_3\ge\tau$, combine this
  with the last inequality of (9) for $1,2$, giving
  $4\sum v_i\ge3\beta+2(\alpha_1+\alpha_2)/5\ge3\beta+2\tau/3$.
  If $2\alpha_3<\tau$, use the first inequality for $1,2$ instead.
  This gives $4\sum v_i\ge5\beta+2-5\tau\ge4\beta$, since
  $2/3-\tau\ge5\tau-2$.

This proves (7). On $\mathcal F$ we still have the factor
$|M|\le KP^{-\kappa}$, so (7) and $|G|\ll b$ finish the proof.
The large-value estimates here are inputs for arbitrary
coefficients. The resulting coset estimate uses no assumption
that a prime number theorem in short intervals holds for each
individual center at a growing modulus.

## 7. A gain from an eighth moment

Suppose (1) holds for $\nu=8$, or for a smaller exponent since
$|M|\ll K$. Take any fixed $13/30<\tau<10/21$ and put
$H=10-21\tau>0$. Decrease $\sigma_0$ to be at most $H/15$,
choosing $s_0,c_2$ at the new height.
Sections 3 and 5 still reduce the problem to three groups.
Indeed $1-\tau>\tau$ in the long-variable case, and the greedy
merging only requires $2\tau<1$. Each of the three group lengths
then exceeds a constant times $P^{1-2\tau}>P^{1/21}$.

Use the level sets from Section 6 **on $\mathcal F$**.
A set $S$ of measure $P^\beta$ satisfies

$$
 \int_S |M(t)|\,dt\le K P^{7\beta/8+\sigma/8+o(1)}
$$

by Hölder. For $\beta\le0$ or some $v_i\ge\beta/2$ we keep the
argument in Section 6, saving $P^{-\kappa}$ from $M$. As there,
these cases include the corresponding limits of exponents.
In all other cases we prove, with additive $o(1)$ suppressed,

$$
 \sum_i v_i\ge 7\beta/8+H/120.                                \tag{10}
$$

This suffices since $\sigma/8<H/120$. Write
$G=4\sum_i v_i-7\beta/2$. The first two inequalities of (9)
summed separately give

$$
 G\ge 5\beta/2+2-6\tau,\qquad
 G\ge 4/3-2\tau-3\beta/2.                                    \tag{11}
$$

If some $\alpha_i<\tau/2$, use the fourth moment on this index
and twice the first inequality on each of the other two. Then
$G\ge3\beta/2+2-5\tau$. Adding the second bound of (11) gives
$2G\ge H/3$.

Suppose all $\alpha_i\ge\tau/2$. Then $4v_i\ge\beta$ for all $i$.
Use the same large indices $\alpha_i>5\tau/6$ as in Section 6.
There are at most two. If there are none, or $\beta\ge2\tau/3$,
the argument in Section 6 gives $G\ge8/5-3\tau-\beta/2$.
Take this five times and add the first bound of (11) to obtain
$6G\ge H$.

Otherwise a large index contributes $4v_i\ge\beta+\tau/3$
by (9), so $2G\ge2\tau/3-\beta>0$. For each large index the
first inequality of (9) gives

$$
 4v_i\ge\beta+8\alpha_i/5-\tau-(2\tau/3-\beta)
        \ge\beta+8\alpha_i/5-\tau-2G.
$$

For each other index the last bound holds without the loss $2G$.
Summing gives $5G\ge8/5-3\tau-\beta/2$. Take this five times
and add the first bound of (11) to get $26G\ge H$.
In every case $G\ge H/30$, proving (10). Thus (2) follows
with the stronger moment hypothesis.

For example, if $r$ runs over primes in a fixed positive interval
of multiples of $P^{1/8}$, the prime number theorem gives
$K\asymp P^{1/8}/\log P$ and (3) works with $k=4,\sigma=0$.
The resulting intervals around $(r/\lambda)^8$ may have length
of order $P^{11/21+\epsilon}$ for any fixed $0<\epsilon<10/21$.
At $\tau=19/40$ the margin $H/120$ in (10) is $1/4800$.

## 8. What the inequalities alone permit

Take $\alpha_i=1/3$, $v_i=1/10$ for all three indices and
$\beta=\tau-2/15$. For $13/30\le\tau\le1/2$ these data satisfy
(9), the fourth-moment inequalities, $2v_i<\beta$ and the
pairwise constraints $2(v_i+v_j)\ge\beta$.
They give $\sum v_i=\beta$ at $\tau=13/30$ and
$\sum v_i=7\beta/8$ at $\tau=10/21$. Beyond each threshold
the corresponding inequality fails for these data. This limits
these particular exponent comparisons. It supplies no example of
polynomials attaining the bounds.

[WindowExponents.lean](../../../lean/GrossCrossings/Directional/WindowExponents.lean)
checks the three-group inequalities at $5/12$, $13/30$ and
$10/21$, including the margin in (10), its use against the
moment loss and the boundary examples. The large-value estimates,
mean values, Mellin inversion and zero estimates are paper inputs.

## 9. Interpolation for all fixed powers

For the exact threshold obtainable from these inequalities, see
[the direct comparison](optimal-window.md). The argument below gives
a shorter sufficient condition.

In fact every fixed moment order gives some room beyond $13/30$.
Suppose (1) holds with $\nu\ge8$. In addition to
$0\le\sigma<\sigma_0$ at the chosen height assume

$$
 13/30\le\tau<10/21,\qquad
 (120\nu-792)\tau+120\sigma<52\nu-336.                        \tag{12}
$$

Then (2) holds. Use the same three-group reduction and the same
treatment of $\beta\le0$ or $2v_i\ge\beta$ as in Section 7.
For the remaining level sets let $S=\sum_i v_i$ and
$\delta=\tau-13/30$. Replace $(\tau,\beta)$ by
$(\tau-\delta,\beta-\delta)$ in the inequalities (9) and the
fourth-moment inequality. Each right-hand side giving a lower
bound on $v_i$ is unchanged or decreases. The linear comparisons
of Section 6 therefore give $S\ge\beta-\delta$. This substitution
only uses inequalities already obtained at the original height.
The comparisons hold for all real exponents with
$\sum_i\alpha_i=1$, including negative shifted measure exponents.

Multiply this last bound by $\nu-8$ and add eight times (10).
The estimate (10) itself used only (9) and the fourth moment of
the group polynomials. It requires no eighth moment of the centers.
Thus

$$
 \nu S\ge(\nu-1)\beta+
 \frac{52\nu-336-(120\nu-792)\tau}{120}
 >(\nu-1)\beta+\sigma .
$$

The last comparison gives a fixed positive margin by (12).
Hölder with (1) on a set of measure $P^\beta$ bounds the integral
of $|M|$ by $K P^{((\nu-1)\beta+\sigma)/\nu+o(1)}$.
This proves the required saving. The substitution and interpolation
are checked by `Factor.shift` and `interpolated` in
[WindowExponents.lean](../../../lean/GrossCrossings/Directional/WindowExponents.lean).

For example, take $k=\max(4,\lceil10d/21\rceil)$ in (3).
For every fixed

$$
 0<u_-\le u_+<\frac{104k-336}{240k-792}
              =\frac{13}{30}+\frac{36/5}{240k-792}
$$

choose $\tau$ strictly between the larger of $13/30,u_+$ and
this upper bound. Since $k/d\ge10/21$, (3) supplies (1) with
$\nu=2k$ and $\sigma=k\epsilon$ on every subset
$K\ge RP^{-\epsilon}$. Choose $\epsilon>0$ sufficiently small
after fixing the exponents so that both (12) and the small-set
condition $\sigma<\sigma_0$ hold.
