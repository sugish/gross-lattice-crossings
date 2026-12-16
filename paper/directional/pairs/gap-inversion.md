# Recovering a prime gap law from unequal minima

A question about first differences in Gross lattices leads back to a
question about adjacent primes. This note works at **fixed** thresholds.
It does not assume a probabilistic model for the primes.

Write $q^+$ for the prime after $q$ and set $Y_q=(q^+-q)/\log q$.
Recall the [unequal-minimum maximum](unequal.md) $U(p)$ and put

$$
 M=\frac4{\sqrt3},\qquad C=\sqrt{\frac{64}{13\sqrt3}},\qquad
 \lambda=\sqrt{C/M},\qquad x_p=\lambda p^{1/8},\qquad
 \Delta(p)=Cp^{3/4}-U(p).
$$

For all sufficiently large primes define

$$
 V_p=\frac{26}{7}\frac{\Delta(p)}{2M\lambda p^{5/8}\log x_p}.
$$

Finite initial terms can be omitted. Use uniform primes up to a real
cutoff tending to infinity for each of the two empirical distributions.

**Theorem.** The following statements are equivalent.

1. The normalized consecutive prime gaps $Y_q$ converge in distribution
   to the exponential law of mean one.
2. The normalized deficits $V_p$ converge in distribution to the
   exponential law of mean one.

The equivalence is unconditional. Both distributional predictions are
left open. For context, [Jha, introduction](https://arxiv.org/pdf/2605.23014#page=1)
discusses the conditional prime gap prediction at fixed thresholds and
the distinct problem of growing thresholds. No prime tuple conjecture
enters the equivalence.

**General form.** The empirical gap measures converge weakly to a
probability $\mu$ on $[0,\infty)$ if and only if the empirical deficit
measures converge weakly on the compactified half-line $[0,\infty]$.
When either holds, the limiting deficit distribution function at finite
$t\ge0$ is

$$
 F(t)=\int_{[0,\infty)}\min(y,t)\,d\mu(y).
 \tag{1}
$$

It has right derivative $F'_+(t)=\mu((t,\infty))$, determining the
gap law. The possible mass at infinity is $1-\int y\,d\mu(y)$.
Keeping this term allows for loss of first moments in a weak limit.

## 1. Why the weight from the prime index can be removed

Use [the prime-window formula](delay-window.md#6-the-distribution-in-terms-of-actual-prime-gaps)
with $\rho=7/19$. Write $X=\lambda P^{1/8}$ and
$S_t(X)=\sum_{q\le X}q^7\log q\min(Y_q,t)$.
We claim that, for each fixed $t\ge0$,

$$
 \frac{\#\{p\le P:V_p\le t\}}{\pi(P)}
   = \frac8{X^8} S_t(X)+o(1).
 \tag{2}
$$

Here and below a prime is counted by the **left** endpoint of its gap,
even when the right endpoint is beyond the cutoff.

When $t=0$, use $S_0=0$ and the eventual strict positivity of
$\Delta$ from the [endpoint bound](unequal-sharp.md).
For $t>0$ first work on $P/2<p\le P$. The change of variable
$p=(x/\lambda)^8$ gives the interval $[2^{-1/8}X,X]$ and normalized
weight $16x^7/X^8$. In a gap $(q,q^+)$ the condition
$\min(x-q,\rho(q^+-x))\le w$ selects a total length
$\min(q^+-q,(1+1/\rho)w)$ at the two ends, counting overlaps only once.
Take $w=t\log q/(1+1/\rho)$. This explains the factor $26/7$.
On this interval $\log x_p$ and $\log q$ differ from
$(\log(P/2))/8$ by $O(1)$. One may use the fixed-threshold formula
with parameters bracketing $t/(8(1+1/\rho))$ and then let the
bracketing width tend to zero. Indeed a displacement
$\epsilon\log P$ of all endpoints changes their weighted measure by
$O(\epsilon)$ by the prime number theorem.

The prime number theorem also gives $q^+-q=o(X)$ uniformly for gaps
meeting this interval. Thus the two partial gaps at its ends cost $o(1)$.
Replacing $x^7$ by $q^7$ on each gap has total normalized error $o(1)$,
by the uniform relative error and disjointness. The resulting probability
is $16(S_t(X)-S_t(2^{-1/8}X))/X^8+o(1)$. Sum the first $J$ dyadic
intervals with their relative prime counts $2^{-j-1}+o(1)$ for
$j=0,\ldots,J-1$. The differences telescope. Both tails cost
$O_t(2^{-J})$ since $S_t(X)\ll_t X^8$. Letting $J$ grow proves (2).

Now write $A_t(X)=\sum_{q\le X}\log q\min(Y_q,t)$. Partial summation
in both directions gives

$$
 S_t(X)=X^7 A_t(X)-7\int_2^X v^6 A_t(v)\,dv,\qquad
 A_t(X)=X^{-7}S_t(X)+7\int_2^X v^{-8}S_t(v)\,dv .
$$

Hence $8S_t(X)/X^8\to b$ if and only if $A_t(X)/X\to b$.
The cutoff $X=\lambda P^{1/8}$ ranges over all sufficiently large
reals. Finally, since the summands after removing $\log q$ are bounded by
$t$, the prime number theorem gives

$$
 \frac{A_t(X)}X-
 \frac1{\pi(X)}\sum_{q\le X}\min(Y_q,t)\ \longrightarrow\ 0 .
$$

For example, $\sum_{q\le X}\log(X/q)=o(X)$ by the two standard forms
of the prime number theorem. This is an equivalence of **limits**.
The weighted and unweighted finite averages need not be close for
arbitrary bounded data.

## 2. Inversion and the possible missing mass

The empirical means of $Y_q$ tend to one. Indeed
$\sum_{q\le X}(q^+-q)\sim X$ by telescoping and the prime number
theorem. Partial summation against $1/\log q$ gives the assertion.
In particular the empirical gap measures are tight by Markov's
inequality. Every subsequential weak limit has mean at most one by
truncation.

If these measures have limit $\mu$, the bounded continuous test
$\min(y,t)$ and Section 1 give (1) at every finite $t$. This continuous
nondecreasing function starts at zero and tends to $\int y\,d\mu(y)$.
It specifies a probability on the compactification by placing the
remaining mass at infinity.

Conversely, suppose the deficit measures converge on the compactification.
At each finite positive continuity point of their limit, Section 1
gives convergence of the corresponding truncated gap means. Every
subsequential gap law therefore gives the same function in (1) on a
dense set and hence everywhere by continuity. The right difference
quotients of $\min(y,t)$ are bounded by one and converge to the indicator
of $y>t$. Dominated convergence identifies the right derivative and
therefore the law, including any atom at zero. Tightness now gives
convergence of the full sequence. Equality with the deficit distribution
function everywhere finite follows by right continuity.

For the exponential law (1) is $1-e^{-t}$, and conversely this formula
forces survival $e^{-t}$. It leaves no mass at infinity. This proves
the two assertions at the start.

## Formal scope

[GapTransform.lean](../../../lean/GrossCrossings/Directional/GapTransform.lean)
proves the right-derivative identity for a finite measure supported
on nonnegative reals and the exponential characterization. The
transfer from primes, the partial summations, tightness and the
compactification argument are paper proofs.
