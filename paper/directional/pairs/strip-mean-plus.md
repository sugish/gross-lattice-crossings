# A longer Type I range by separating the zero dual variable

Keep the notation and all the hypotheses of
[the Type I estimate](strip-mean.md#1-statement). In (1) there one
can replace the error factor (2) by

$$
 \mathcal E_+=\frac1{\sqrt d}\left[
 \sqrt{J(K+J)(1+MT^3/P)}
 +\sqrt{K(1+K/T)}\right],\qquad K=dM/Y,\quad J=d/H.
$$

This gives a power saving for $M\le P^\alpha$ whenever

$$
 \alpha<1-\frac52\theta,\qquad 1/6\le\theta<1/5.
$$

In particular the upper endpoint is $7/12$ at $\theta=1/6$ and
$0.55$ at $\theta=0.18$. These are exponents of the coefficient
variable $M$. The estimate concerns one smooth factor and does not
change the prime-counting conclusion on its own.

## Nonzero dual variable

Use [the two Poisson expansions](strip-mean.md#2-completing-the-two-smooth-variables).
Split off the $s=0$ summands before applying Cauchy in $m$.
When $s\ne0$, improve [the multiplicity bound (6)](strip-mean.md#3-rational-frequencies-and-their-multiplicities)
as follows. For each reduced denominator $u$ after multiplying
frequencies by $b$, the number of pairs $(l,s)$ over *all*
numerators is at most

$$
 \sum_{w\le 2L/u}\frac{2P^\epsilon J_g}{w^\sharp}
 \ll P^{\epsilon+o(1)}J_g .
$$

Indeed $|l|=uw$ with a fixed sign, and $s$ must be a nonzero
multiple of $w^\sharp$. Multiply this bound by the maximum
multiplicity per numerator from Section 3 of the cited proof.
Summing over $u\le2L$ gives

$$
 \sum_\xi A(\xi)^2\ll P^{O(\epsilon)+o(1)}J_g(L+J_g).
$$

The same spacing and integration by parts as in
[the mean over $m$](strip-mean.md#4-the-mean-over-the-coefficient-variable)
now give a bound for the squared relative error in this block of

$$
 \ll P^{O(\epsilon)+o(1)}\frac{g}{d}
 J_g(L+J_g)(1+MT^3/P)
 \ll P^{O(\epsilon)+o(1)}\frac{J(K+J)}{d}(1+MT^3/P).
$$

Here $L\le P^\epsilon K/g$ and $J_g=J/(ag)$ as before.

## Zero dual variable

At $s=0$ the phase in (5) reduces to $glX/(md)$. We keep the
nonzero frequencies $l$ of both signs in separate blocks.
For a nonempty block $K\ge P^{-\epsilon}$, so
$M\gg P^{1/2-\theta-\epsilon}$. The derivative of the phase
difference for two summands has size

$$
 \asymp \frac{g|l-l'|T}{KM}\ll P^\epsilon T/M=o(1)
$$

on the smooth majorant for $m$, since $2\theta<1/2$.
Thus all nonzero integer translates in Poisson summation are
negligible. For the zero translate, after rescaling $m$ by $M$,
integration by parts gives a negligible result unless

$$
 |l-l'|\le P^{4\epsilon}K/(gT).
$$

Indeed the derivative on this scale is comparable to
$g|l-l'|T/K$ throughout the support and every higher derivative
is bounded by a constant times the same quantity.
The number of surviving pairs is at most
$O(P^{4\epsilon}L(1+K/(gT)))$. Bounding their sums by $O(M)$
and taking account of the prefactor from (4), the squared
relative error is at most

$$
 \ll P^{O(\epsilon)+o(1)}\frac{L}{c^2 f}(1+K/(gT))
 \ll P^{O(\epsilon)+o(1)}\frac Kd(1+K/T),
$$

since $1/(c^2f)=g/(bd)$. Summing over the blocks and divisor
choices and taking $\epsilon$ arbitrarily small proves the claim.
The same proof allows the smooth cell cutoffs in
[the maximal estimate](strip-mean.md#5-arbitrary-intervals-and-divisor-weights).

For $\alpha\le1/2$ the earlier Type I estimate already saves
a power. For $\alpha>1/2$ the two terms of $\mathcal E_+$ have
exponents at most $\alpha+5\theta/2-1$ and
$\alpha+\theta/2-3/4$, respectively. The first exceeds the
second since $2\theta>1/4$.

## Fixed congruences and the maximal estimate

Let $1/6<t=\theta<1/5$ and $1/2<\gamma<1-5t/2$.
Use [the setup for (7)](strip-mean.md#5-arbitrary-intervals-and-divisor-weights)
with these exponents and a sufficiently small fixed $\kappa>0$
as in [the supply of moduli](strip-primes.md#1-positive-weights-on-witnesses).
For any fixed $Q\ge1$ and $(a,Q)=1$, the estimate is

$$
 \sum_{m\le x^\gamma}\tau(m)^B
 \max_{I\ {\rm interval}}
 \left|\sum_{\substack{n\in I\\mn\equiv a\bmod Q}}
 W_r(mn)(A_d(mn)-\mu_d)\right|
 \ll_{B,Q} \frac{YH}{d}P^{-\delta}
$$

for some $\delta>0$ and any fixed $B>0$. There is no coprimality
condition with $d$ on $n$ or $v$.

Indeed use [the fixed-class expansion](strip-classes-i.md).
For $s\ne0$ the sum of squared multiplicities increases by at
most $Q$ under $\xi\mapsto Q\xi$, also with the improved bound
above. The truncation in $l$ increases by a factor $Q$.
For $s=0$ the phase derivative is divided by $Q$, so the
admissible difference $|l-l'|$ grows by at most that fixed factor.
Thus $\mathcal E_+$ still applies up to constants. For the cell
cutoffs the loss is $P^{O(\epsilon)+o(1)}$ as in (7).
The comparison modes are negligible since
$Y/(mQ)\gg_Q P^{1-t-\gamma}$, and the estimate for $(m,d)>1$
is unchanged. The endpoint cells can therefore be treated
before choosing $\epsilon$ small compared with the power saving.

In particular, for $1/6<t<9/52$ one can take $\gamma=59/104$,
since $1-5(9/52)/2=59/104$. In the same range

$$
 4t-5/8<7/104<16/104<1/2-2t .
$$

Thus $[7/104,16/104]$ lies inside
[the small-factor bilinear range](strip-small.md#1-parameters-and-statement).
There the fixed congruence separates into finitely many restrictions
on the two coefficients. These strict comparisons alone make no
claim about the positivity of a lower sieve bound.
