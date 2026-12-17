# Nearby prime rows with coprime moduli

Take the [quartic rows](cross-quartic.md) with $0<\kappa<1/4$,
$R=P^{1/8}$ and $z=R^\kappa$. Use the unshifted matrices and
normalization of [the local estimates](cross-count-local.md).
Fix
$$
  0<w\le\kappa/8,\qquad 0.3754\le a<0.3746875+w,
  \qquad U\asymp P^a,\quad W=P^w,\quad B=R/W .
$$
In the [signed test of §7](cross-count-local.md#7-localizing-the-remaining-signed-sums)
with shared $u$, one can require both $0<|s-r|\le W$ and
$(q(r),q(s))=1$ for every surviving pair. The precise test keeps
the labels below. Its required upper bound is
$o(\mathcal M^2/(UB\log^2 P))$. This leaves the signed cancellation
open. At $a=0.3759$ one can use $\kappa=0.24$ and $w=0.00125$.
Taking $\kappa$ sufficiently close to $1/4$ covers any fixed
$a<0.4059375$ in the stated range.

**All rows.** Partition the prime indices into intervals of length
$W$. Within each interval join distinct $r,s$ if their moduli
share a prime. Each $q(r)$ has $O_\kappa(1)$ prime factors.
For each such prime $\ell>z\ge W$, the quartic
$G(s)=13s^4+2s^2-3$ has at most four root classes modulo $\ell$,
each containing at most one index in the interval. Hence greedy
colouring uses $O_\kappa(1)$ colours. Label by interval and colour.
There are $O_\kappa(B)$ labels in all. Cauchy in $u$ and the label
costs $O_\kappa(UB)$. By the [individual degree bound](high-delay-rectangles.md#4-offsets-and-choice-of-orientation)
the relative cost of the same-row terms in the square is at most
$$
  \frac{UB\sqrt H}{\mathcal M} P^{o(1)}
      =P^{a-0.3746875-w+o(1)}=o((\log P)^{-2}).
$$
This direct calculation allows any fixed positive exponent margin.

**No colours when $w<\kappa/8$.** In this range we may instead
delete a power-saving number of whole rows so that every close
pair is coprime, even across interval boundaries. For a fixed
integer $0<|h|\le W$, a common prime of $q(r),q(r+h)$ divides
$$
     D_h=\operatorname{Res}_X(G(X),G(X+h)).
$$
Indeed the polynomials have the common root $r$ modulo that prime.
Over $\mathbb Q$ they are distinct irreducibles with equal leading
coefficients by [quartic irreducibility](cross-quartic.md#the-polynomial),
so $D_h\ne0$. The Sylvester determinant gives
$|D_h|\ll(1+|h|)^{32}$. Only $O_\kappa(1)$ primes above $z$ can
divide it, and each permits $O(R/z)$ indices $r$ by the same
root count. Summing over $h$ costs $O_\kappa(RW/z)$ rows. Their
contribution before Cauchy is at most
$\mathcal M P^{w-\kappa/8+o(1)}$ in absolute value before
normalization, by the [per-row mass bound](high-delay-rectangles.md#3-exact-scope-in-the-bilinear-problem).
The remaining rows use interval labels alone.
