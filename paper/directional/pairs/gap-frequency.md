# How often is the deficit in a prescribed interval?

Write $V_p$ for the [normalized deficit](gap-inversion.md) of the
maximum over pairs with unequal minima. We can say something about
each interval **without assuming convergence in distribution**.

**Theorem.** For every fixed $0\le a<b<\infty$,

$$
 0<\liminf_{P\to\infty}\frac{\#\{p\le P:a<V_p\le b\}}{\pi(P)}
 \le \limsup_{P\to\infty}\frac{\#\{p\le P:a<V_p\le b\}}{\pi(P)}
 < b-a .
 \tag{1}
$$

Every subsequential weak limit on $[0,\infty]$ has a distribution
function $F$ on the finite half-line which is concave, continuously
differentiable and has Lipschitz derivative. Here $F(0)=0$, $F'_+(0)=1$
and $0<F'(t)<1$ for every finite $t>0$.

The strict lower bounds use the large-gap result stated in
[OpenAI, *Positive lower density of large prime gaps*, Theorem 1.1](https://github.com/openai/math/tree/main/preprints/Positive-lower-density-of-large-prime-gaps-September-25-2026).
The strict upper bounds use
[Goldston–Pintz–Yıldırım, Theorem 1](https://arxiv.org/pdf/1103.5886#page=1).
We use these as external theorems. We give the exact inputs below
so that the conclusions independent of the first preprint are clear.
Neither external result is needed for the
[exponential equivalence](gap-inversion.md) or the
[joint Poisson criterion](gap-process.md).

## 1. The correct weights for a subsequence

Put $Y_q=(q^+-q)/\log q$ for consecutive primes $q,q^+$, and
$X=\lambda P^{1/8}$ as in the inversion argument. Define

$$
 \mu_X=\frac1{W_X}\sum_{q\le X}q^7\log q\,\delta_{Y_q},
 \qquad W_X=\sum_{q\le X}q^7\log q\sim X^8/8.
$$

The means tend to one. Indeed $\sum_{q\le X} q^7(q^+-q)$ is a
Riemann sum for $X^8/8$ up to $o(X^8)$ since the maximal mesh
after scaling by $X$ tends to zero by the prime number theorem.
This includes the final gap extending beyond $X$.
The measures are tight. Along any subsequence giving a weak limit
for the deficits on the compactification, pass to a further subsequence
with $\mu_X\Rightarrow\nu$. By
[the weighted formula (2)](gap-inversion.md#1-why-the-weight-from-the-prime-index-can-be-removed),

$$
 F(t)=\int\min(y,t)\,d\nu(y),\qquad t\ge0 .
 \tag{2}
$$

Indeed equality at positive continuity points extends by right
continuity. In particular there is no atom at zero. We retain the
weight because a partial summation that removes it for a full limit
need not remove it on an arbitrary subsequence.

## 2. Regularity from an upper-bound sieve

There is an absolute $K$ such that $\nu((a,b))\le K(b-a)$ for every
fixed real $a<b$. It suffices to treat $0\le a<b$ with endpoints
included in the finite samples, and control zero by taking $a=0$.
First restrict to $\gamma X\le q\le X$ for any fixed $0<\gamma<1$.
The positive integer shift $m=q^+-q$ then lies between
$a\log(\gamma X)$ and $b\log X$. The
[prime-pair bound in Section 7](delay-window.md#7-exact-frequency-of-small-deficits)
gives at most

$$
 \ll\frac X{\log^2 X}\prod_{\ell\mid m,\ \ell>2}
          (1+1/(\ell-2))
$$

possible pairs, with $\ell$ prime. To keep the constant absolute,
apply the sieve on the full interval up to $X$ and discard first
primes below the sifting level. The proof there uses only the two
forbidden residues at an odd prime unless it divides the shift,
and works uniformly for $m=O_b(\log X)$.

The product has mean tending to an absolute finite constant.
Expand over odd squarefree divisors $d$ with coefficients
$c_d=\prod_{\ell\mid d}1/(\ell-2)$. The convergence of
$\sum c_d/d$ allows dominated convergence after replacing the
multiplicity by $\lfloor H/d\rfloor/H$ for $m\le H$.
Subtract the two prefix sums to obtain a bound
$O((b-a)\log X)+o_{a,b,\gamma}(\log X)$ for the sum of the products
in the displayed shift range. The upper weight $X^7\log X/W_X$ now
gives $O(b-a)+o(1)$ for this part of the sample. The discarded
initial part has mass tending to $\gamma^8$. Let $\gamma$ decrease
to zero and apply the open-set inequality for weak convergence
(including neighborhoods $[0,b)$ in the half-line topology).
This proves the assertion, including absence of atoms.

Consequently $F'(t)=\nu((t,\infty))$ by (2), taking the right
derivative at zero. It is nonincreasing and Lipschitz, and equals
one at zero. This part uses no lower bound for the frequency of
large gaps. It also gives $F(t)=t+O(t^2)$ near zero with an absolute
constant uniform over subsequential limits.

## 3. Strict inequalities

At any fixed $t>0$ the cited prime-gap theorems give positive
lower proportions among all primes $q\le X$ for $Y_q\le t/2$
and $Y_q>2t$, respectively. For either event let $c>0$ be a lower
bound for this proportion at all sufficiently large $X$.
Removing $q<cX/4$ leaves at least $(c/2)\pi(X)$ successes.
Each remaining weight $q^7\log q/W_X$ is at least a positive
constant depending only on $c$ times $1/\pi(X)$. Thus every
limiting $\nu$ assigns a uniformly positive mass, at this fixed
$t$, to each of $[0,t/2]$ and $[2t,\infty)$. Here use the closed-set
inequality and tightness on the ordinary half-line.

It follows that $0<F'(t)<1$ there. Integrating from $a$ to $b$
gives the strict inequalities for every subsequential limit.
A subsequence realizing either extreme frequency in (1) has a
further weakly convergent subsequence on the compactification.
The interval endpoints are continuity points, so (1) follows.
We have not excluded a mass at infinity, which would correspond
to loss of first moment in the weighted prime gaps.
