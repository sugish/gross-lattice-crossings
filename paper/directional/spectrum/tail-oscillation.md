# What the error in the lower tail detects

Research note, 21 December 2026. Developed with OpenAI Codex. This
paper proof has not been externally refereed. Only the four-sample
calculation below has been formalized in Lean.

The probability here is for the **limiting law**, with the limit over
primes taken first. Its logarithm involves four prime counts at different
scales. A bound on one side of their sum will bound **both sides of each
count separately**. The reason is that a zero of a coefficient at a
single point cannot remove a logarithmic branch.

## Input and statement

Write $\pi_a(y)$ for the number of primes strictly below $y$ congruent
to $a\bmod 24$, and set

$$
A=\{13,17,19,23\},\qquad
(c_{13},c_{17},c_{19},c_{23})=(3,1,5,25),\qquad
N(x)=\sum_{a\in A}\pi_a(c_a x).
$$

The sole lattice input is the [paper proof of the lower tail](tail.md).
For $x>20$ and $Y$ of the [limiting law](README.md) $\mu$ of the
normalized first-excess maximum $B(p)/p$, it gives

$$
F(x)=\Pr\left(Y\le \frac16+\frac{1}{6x}\right)
=2^{-9-N(x)}(1+2^{-M(x)}),\qquad
M(x)=\pi_{17}(25x/7)-\pi_{17}(x)\ge 0.
$$

All logs except $\log_2$ are natural. Put
$\operatorname{Li}(y)=\int_2^y dt/\log t$ and define

$$
D_a(y)=\pi_a(y)-\tfrac18\operatorname{Li}(y),\qquad
E(x)=-\log_2 F(x)-9-\tfrac18\sum_{a\in A}\operatorname{Li}(c_a x).
$$

Thus $E(x)=\sum_a D_a(c_a x)-\log_2(1+2^{-M(x)})$. The last term
has magnitude at most one. All results below also hold for the sum of
the four $D_a(c_a x)$ alone, independently of the lattice input.

Let $\chi$ range over the eight Dirichlet characters modulo 24 and let
$\kappa(n)=(\frac{-24}{n})$ be the Kronecker character. For
$0<\Re\rho<1$ write $m_\chi(\rho)$ for the multiplicity at $\rho$
of a zero of $L(s,\chi)$, taking zero if it is not a zero. Define

$$
\mathcal D=\{\rho:0<\Re\rho<1,\quad
m_\chi(\rho)\ne m_{\chi\kappa}(\rho)\text{ for some }\chi\},
\qquad
\Theta=\sup_{\rho\in\mathcal D}\Re\rho.
$$

**Theorem.** The set $\mathcal D$ is infinite and $1/2\le\Theta\le1$.
For $E_\pm(x)=\max\{\pm E(x),0\}$, both choices of sign satisfy

$$
E(x)=O(x^\Theta\log x),\qquad
\limsup_{x\to\infty}\frac{\log(1+E_\pm(x))}{\log x}=\Theta,
\qquad
\limsup_{x\to\infty}\frac{E_\pm(x)\log x}{\sqrt x}>0.
$$

In particular, for **either fixed sign** the following are equivalent.

1. $E_\pm(x)=O_\epsilon(x^{1/2+\epsilon})$ for every $\epsilon>0$.
2. For every $a\in A$, $D_a(y)=O(\sqrt y\log y)$.
3. For every $\rho$ with $1/2<\Re\rho<1$ all four pairs
   $\{\chi,\chi\kappa\}$ have matching zero multiplicities at $\rho$.

Here the third condition allows zeros shared with equal multiplicity
off the line. GRH for the eight functions is sufficient. We do not
deduce it from the tail estimate. No hypothesis on simplicity or
independence of zeros is used. The argument is a paper proof.

**Comparison.** [Kisilevsky and Rubinstein, *Chebotarev sets*,
Theorems 2 and 3](https://personal.math.ubc.ca/~gerg/teaching/592-Fall2018/papers/2015.Kisilevsky.pdf#page=4)
already prove a square-root over log lower bound in absolute value
for weighted Chebotarev counts at a common argument, including comparison
with a logarithmic integral. Here the four distinct arguments matter.
They separate the individual zero multiplicity sums even if the leading
coefficient at a particular zero vanishes. We obtain both signs for
these nonsquare classes modulo 24 and recover the four individual error
bounds from just one side of the total. This comparison makes no claim
of priority.

## 1. Which zeros are visible?

All units modulo 24 have square one. Each character is real. Removing
the imprimitive Euler factors leaves the same zeros in the open strip.
The [primitive functional equation](https://dlmf.nist.gov/25.15)
and its [zeta counterpart](https://dlmf.nist.gov/25.10) give
$m_\chi(1-\bar\rho)=m_\chi(\rho)$.

There are no real zeros in the open strip. For the principal character
this follows from the alternating series for $\zeta$ and the factors at
2 and 3. For every nonprincipal character use

$$
\sum_{a=1}^{24}\chi(a)z^a
=z(1+\chi(5)z^4)(1+\chi(7)z^6)(1+\chi(13)z^{12}).
$$

Divide by $1-z^{24}$ and set $z=e^{-t}$. The result is positive
for $t>0$, bounded at zero by character orthogonality, and exponentially
small at infinity. Its Mellin integral equals $\Gamma(s)L(s,\chi)$
first for $\Re s>1$ and then for $\Re s>0$, giving strict positivity
for real $s>0$.

At a point of the open strip set

$$
S_a(\rho)=\sum_\chi\chi(a)m_\chi(\rho),\qquad
P_\rho(s)=\sum_{a\in A}c_a^s S_a(\rho).
$$

The set $A$ consists of exactly the units where $\kappa=-1$. The
character transform of $\chi\mapsto m_\chi(\rho)-m_{\chi\kappa}(\rho)$
at any unit $a$ is $(1-\kappa(a))S_a(\rho)$. Fourier inversion on
the eight units shows that all $S_a(\rho)$ for $a\in A$ vanish
exactly when $\rho\notin\mathcal D$. Since the four $\log c_a$ are
distinct, a Vandermonde matrix from the first four derivatives
of orders $0,1,2,3$ at zero gives

$$
 P_\rho(s)\equiv0\quad\Longleftrightarrow\quad
 \rho\notin\mathcal D. \tag{1}
$$

For these integer scales we can instead sample at $s=0,1,2,3$.
Choose one character of each pair with $\chi(13)=1$, and order the
signs at 5 and 7 as $(++),(+-),(-+),(--)$.
Write $u,v,w,z$ for the corresponding four multiplicity differences.
The four sums $S_a$ in order are $u+v+w+z$, $u+v-w-z$, $u-v+w-z$
and $u-v-w+z$. The [Lean lemma `branch_samples`](../../../lean/GrossCrossings/Directional/TailBlocks.lean)
proves that vanishing at those four integer arguments is equivalent to
all four differences being zero. It concerns the finite linear system.

We will also need some nonzero **values** $P_\rho(\rho)$. For a
fixed real $u>1$ and primitive inducer $\chi^*$ the Landau formula is

$$
\sum_{\substack{0<\Re\rho<1\\|\Im\rho|\le T}}
m_\chi(\rho)u^\rho
=-\frac{T}{\pi}\chi^*(u)\Lambda(u)+O_u(\log(2T)).
$$

Here the sum runs over distinct zeros with multiplicity inserted
explicitly. For nonintegers the entire main term is zero, and at
integers $\Lambda$ is the von Mangoldt function. Use
[Bhowmik, Halupczok, Matsumoto and Suzuki, Proposition 2](https://arxiv.org/pdf/1704.06103#page=13)
for primitive conductors greater than one. For $\zeta$ add the
conjugate sum to [Milinovich, Lemma 4.1](https://arxiv.org/pdf/0806.0786#page=10).
The conductors are fixed. Apply the formula at $u=17c_a$ and sum with
weights $\chi(a)$ over $a,\chi$. Of $51,17,85,425$ only 17 is a prime
power, and $\chi(17)\chi^*(17)=1$. Thus, summing over the union of
the zero sets once,

$$
\sum_{|\Im\rho|\le T}17^\rho P_\rho(\rho)
=-\frac{8T}{\pi}\log17+O(\log(2T)). \tag{2}
$$

Infinitely many terms are nonzero, so (1) and reflection prove the
assertions about $\mathcal D$ and $\Theta$.

## 2. Upper bounds for all four prime counts

Write $\psi_a(y)=\sum_{n\le y,\ n\equiv a\bmod 24}\Lambda(n)$.
By [Bhowmik et al., Lemmas 1 and 4](https://arxiv.org/pdf/1704.06103#page=7)
with modulus 24, a common truncation height $T=y$ and orthogonality,

$$
\psi_a(y)=\frac y8-\frac18
\sum_{|\Im\rho|\le y} S_a(\rho)\frac{y^\rho}{\rho}
+O(\log^2(2y)).
$$

All terms with $\Re\rho>\Theta$ vanish by (1). Each function has
$O(\log(2+j))$ zeros with multiplicities in $j\le|\Im\rho|<j+1$.
The finitely many low zeros contribute a bounded sum of reciprocal
moduli. Consequently the total error is $O(y^\Theta\log^2 y)$.
Prime powers of exponent at least two contribute
$O(\sqrt y\log^2 y)$ by counting the possible bases for each exponent.
Partial summation now gives $D_a(y)=O(y^\Theta\log y)$, including
the change of at most one prime at a strict endpoint. The same
bound follows for $E$.

## 3. The logarithmic branch and a one-sided bound

For $\Re s>1$ let

$$
 H(s)=\int_{21}^\infty E(x)x^{-s-1}\,dx,\qquad
 J(s)=\int_2^\infty \frac{t^{-s}}{\log t}\,dt.
$$

The bounded term in $E$ contributes a holomorphic function on
$\Re s>0$. For a given $a$, integrating $\pi_a(t)$ from 2 against
$t^{-s-1}$ gives $s^{-1}\sum_{q\equiv a\bmod 24} q^{-s}$ over primes,
and integrating $\operatorname{Li}(t)$ gives $J(s)/s$. Changing
variables $t=c_a x$ and removing a finite interval therefore gives

$$
 H(s)=\frac1{8s}\sum_{a\in A}c_a^s
 \left(\sum_\chi\chi(a)\log L(s,\chi)-J(s)\right)+R(s), \tag{3}
$$

where $R$ is holomorphic for $\Re s>1/3$. Indeed, in the Euler
logarithms orthogonality picks out $q^k\equiv a\bmod 24$ with weight
$1/k$. No even power can occur since $a\ne1$, and the sum for $k\ge3$
converges absolutely and locally uniformly in this half-plane.

The branches in (3) start at the Euler products. Since
$J'(s)=-2^{1-s}/(s-1)$, its singularity at 1 cancels the logarithm
of the principal pole. Thus $H$ continues along the real interval
$(1/3,\infty)$ by Section 1. At a nonreal zero $\rho$ in
$\Re s>1/3$, continuation along a path avoiding the other zeros gives
locally

$$
 H(s)=\frac{P_\rho(s)}{8s}\log(s-\rho)+\text{a holomorphic function}.
 \tag{4}
$$

A circuit around $\rho$ adds $2\pi i P_\rho(s)/(8s)$. By (1) this is
a genuine branch point for every $\rho\in\mathcal D$ in that
half-plane, even if $P_\rho(\rho)=0$.

Suppose for one sign $\eta\in\{1,-1\}$ and some $1/2\le b<\Theta$
that $\eta E(x)\le Cx^b$ eventually. The Mellin integral of
$Cx^b-\eta E(x)$ is then the transform of an eventually nonnegative
function and continues along the real interval $(b,\infty)$ by (3).
It converges throughout $\Re s>b$ by Landau's argument. For clarity,
discard the bounded initial interval. If the real abscissa of
convergence $\sigma_c$ were greater than $b$, a Taylor disk about a
real point just to its right would reach a real point to its left.
Evaluating the Taylor expansion there inserts the nonnegative series
for $\exp(h\log x)$ into the integral, with $h>0$ the distance
between the two points. Monotone convergence contradicts $\sigma_c$.

It follows that $H$ is holomorphic in $\Re s>b$, contrary to (4)
at a point of $\mathcal D$ with real part greater than $b$. Thus if
$\Theta>1/2$, both signs have the claimed growth exponent and the
last two limsups in the theorem follow, the latter being infinite.
This also proves that condition 1 implies condition 3. Section 2
gives 3 implies 2, and the bounded term in $E$ gives 2 implies 1.

## 4. The endpoint $\Theta=1/2$

By reflection every point in $\mathcal D$ is now on the critical
line. Choose by (2) a $\rho=1/2+i\gamma$ with $P_\rho(\rho)\ne0$.
We have $\gamma\ne0$. The bound in Section 2 makes the defining
integral for $H$ absolutely convergent to the right of this line.
Equations (3) and (4) imply, as real $\delta\downarrow0$,

$$
 H(1/2+\delta)=O(1),\qquad
 H(\rho+\delta)=\frac{P_\rho(\rho)}{8\rho}\log\delta+O_\rho(1).
$$

For either sign $\eta$, suppose $\eta E(x)\le d\sqrt x/\log x$
eventually with $d\ge0$. Write $G$ for the transform from 21 of
$d\sqrt x/\log x-\eta E(x)$. Positivity outside a bounded interval
gives

$$
 |G(\rho+\delta)|\le G(1/2+\delta)+O(1).
$$

The transform of $\sqrt x/\log x$ at the real point is
$\log(1/\delta)+O(1)$ by the substitution $v=\log x$ and splitting
at $v=1/\delta$. At $\rho+\delta$ it is $O_\gamma(1)$ by integration
by parts against $e^{-i\gamma v}$. Dividing by $\log(1/\delta)$ yields

$$
 d\ge\frac{|P_\rho(\rho)|}{8|\rho|}>0.
$$

This lower bound applies to the limsup for each sign. Together
with Section 2 it also gives the exact growth exponent at $1/2$.

## 5. How little information suffices?

**A sparse observation set.** Condition 1 of the theorem can be tested
just at $x=n^2$. Indeed $-\log_2 F$ is nondecreasing. Between $n^2$
and $(n+1)^2$, its upper bound comes from the right endpoint and its
lower bound from the left. The smooth centering term changes by
$O(\sqrt x/\log x)$ there, which can be absorbed in either one-sided
estimate. Thus even a one-sided square-root exponent along the squares
controls all four separate prime counts. This does not transfer the
strictly positive endpoint limsup to the squares by the same argument.

**Changing the scales.** For any fixed pairwise distinct positive
$d_a$ and any nonzero real $w_a$, the whole theorem holds with $E(x)$
replaced by
$\sum_{a\in A}w_a D_a(d_a x)$. Indeed Section 2 is unchanged and the
new branch coefficient in (4) has numerator
$\sum_{a\in A}w_a d_a^s S_a(\rho)$. The Vandermonde argument still
applies. This uses the branch as a germ, so even cancellation of the
numerator at the zero itself is harmless.

For the endpoint oscillations, take a sufficiently large fixed prime
$P\equiv17\bmod24$ and replace the twist $17^\rho$ by $(P/d_{17})^\rho$.
All four bases $P d_a/d_{17}$ then exceed one. The other three are not
prime powers. Indeed irrational ratios stay irrational, a nonintegral
rational ratio in lowest terms has denominator smaller than $P$, and
an integral ratio greater than one has a prime factor smaller than $P$.
Thus the new main term in (2) is $-8w_{17}T\log P/\pi$, again nonzero.
Section 4 applies verbatim. No monotonicity on the squares is needed
for this full-variable result.

[Finite character check](check_mass_boundary.py) verifies the polynomial
factorization, four paired columns and the isolating twist by exact
arithmetic. The statements about zeros and growth require the proof
above. No numerical zero list enters it.

See [the mass power sums and replay commands](mass-boundary.md#scope-and-checks)
for a different consequence of the same limiting law.
