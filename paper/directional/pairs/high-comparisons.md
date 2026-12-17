# What changes when the input varies?

The [original signed test](high-conductors.md) fixes the congruence
$n\equiv-4j^2\bmod q(r)$ and the arithmetic coefficient $D_P(n)$
of the signed rectangles. The comparisons below change different
parts of that test. They explain why a mean square or divisor estimate
alone has not settled it.

## A common multiplier in every row

Replace the congruence by $n\equiv-4\lambda j^2\bmod q(r)$, leaving
the windows and rounding condition unchanged. Use the
[definitions of $Q(\lambda)$ and $F(\lambda)$](high-limit-rotation.md#1-statements).
The first counts primes with the full congruence. The second keeps
the original signed coefficient and the high-conductor projection.
In particular $F(1)=F_{\rm high}$.

**Result.** Put $A_0=P^{0.25025}$ and fix $0<\varepsilon\le0.0035$.
For $A=A_0P^\varepsilon$, outside $O(A P^{-\varepsilon+o(1)})$
integers $1\le k\le A$, we have simultaneously
$$
                Q(k^i)\sim B_P,\qquad F(k^i)=o(B_P)
              \quad(1\le i\le I(P))
$$
for any $I(P)=P^{o(1)}$ fixed in advance. The exceptional set is
common to the powers. A particular base such as $k=1$ may still
be exceptional. The primes at other multipliers need not be
witnesses for the lattice problem.

A route through the proof is as follows.

1. [A smooth average in one row](high-limit-rotation.md) gives the
   row moments, with the short-interval prime theorem used for
   the principal term.
2. [A common multiplier vector](high-lower-rotations.md) gives a
   second moment for the sum across rows. Its first range is
   $\alpha>0.2505$ for $P^\alpha\le A\le P$.
3. [The fourth moment of the multiplicative convolution](high-limit-pooled.md)
   exploits the form of that vector near small rational denominators.
   This reaches $\alpha>0.25025$.
4. [Removing low conductors for primes](high-lower-square.md)
   yields the stated exceptional count for the first two powers.
   [Controlling the conductor after taking a power](high-limit-powers.md)
   gives one exceptional set for the whole list, including the
   more general prescribed row twists there.

## Why this average cannot select one

For $F_g$ obtained by replacing $D_P$ by an arbitrary input $|g|\le1$
common to all rows and independent of the multiplier, steps 2 and 3
give a root mean square at most $P^{1-\varepsilon/2+o(1)}$ in the
stated range. [The matching lower construction](high-rotation-endpoint.md)
gives $\gg P^{1-\varepsilon/2}$ for a negative indicator. Requiring
rough support still gives that lower bound divided by $\log P$.
Thus the saving exponent is sharp for this larger class of inputs.

At the particular multiplier one, [removing primes on the sampled
residues](high-multiplier-limit.md) preserves the average estimates
and the principal term while giving $Q_*(1)=0$. The examples change
the prime indicator or $D_P$. They leave open whether the actual
factorization signs enforce a better bound.

## Two other comparisons

* [Independent translations](high-delay-shifts.md) use a different
  random additive shift in each row. With high probability this
  gives simultaneous control for all bounded coefficients on the two
  factors. For the original unshifted rows see
  [the deterministic rectangle count](high-delay-rectangles.md).
* [A dual quadratic surface](high-cm-zero.md) handles smooth divisor
  sums for the constant Fourier component of the rounding weight.
  This leaves both the other rounding components and the prime
  weights. A [Liouville example](high-cm-parity.md) and a
  [construction with a power saving](high-cm-switch.md) show how
  other sequences can pass two divisor tests while missing every
  prime. The latter construction preserves the three-prime region.

[Finite checks and Lean scope](CHECKS.md#large-conductors)
