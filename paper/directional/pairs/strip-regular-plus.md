# A wider range for prime-product regularity

**Proposition.** Both the [unrestricted window](strip-regular.md) and
its [fixed reduced residue class version](strip-classes-b.md) satisfy
the same conclusions, including the normalization for (b.1) and
uniform $O_Q(1/\log P)$ error in (b.2), throughout

$$
1/6<t<5/24,\qquad 0\le\theta<\nu,\qquad
\beta=\theta+\nu>.15.
$$

The exponents and the modulus $Q$ are fixed. In particular this
covers $t<9/52$ in the stated range with $\theta$ near $.06731$,
$\nu$ near $.08639$ and $\beta$ near $.1537$. It concerns the
[Ford–Maynard comparison hypotheses](https://arxiv.org/pdf/2407.14368#page=12)
alone.

**Proof.** Use the notation and box argument of the two linked notes.
Every coordinate of a nonempty test set exceeds $\beta$, since it is
at least $\nu>\theta$ and avoids $[\theta,\beta]$. Thus $2\le k\le6$
and dyadic lengths in relevant boxes are at least $P^{.15}$ for
sufficiently large $P$.

If the largest coordinate is at least $1/2$ at a point in the box,
its dyadic length $M$ is at least $P^{1/2}/2$. Fix $\epsilon>0$
so that $7/12+2\epsilon<1-2t$. For every fixed $A$ we have

$$
hM(\log P)^{-A-2}\ \ge\ M^{7/12+2\epsilon}
$$

for large $P$. This permits the same large-variable argument by
[Thorner–Zaman, §1.2](https://arxiv.org/pdf/2108.10878#page=3)
with exponent $7/12+\epsilon$, absorbing the logarithm required
there. For $Q=1$ one can use $Q=2$ and the sole odd class, since
all prime variables exceed 2. For $t<9/52$ even the original
$M^{.60}$ lower threshold suffices with this choice of $M$.

Otherwise the following groups leave at least one spare variable.

* For $k=3$ the two largest coordinates both exceed $1/4$, since
  the largest is less than $1/2$. Use them separately.
* For $k=4$ the largest coordinate is at least $1/4$. Use it alone
  and any pair from the other three as the second group.
* For $k=5,6$ take two disjoint pairs.

Each group has product of dyadic lengths at least $P^{.24}$.
Truncate the Fourier integral at $P^{.22}$. Since $.22>5/24$
the discarded part is negligible by smoothness. Since $.22<.24$
both group mean squares retain their original bound $O(M^2\log P)$
for group length $M$. The spare-prime Perron estimate, with
[Khale, Theorem 1.1](https://arxiv.org/pdf/2210.06457#page=1)
for nonprincipal characters, holds unchanged through $P^{.22}$
because the contour height remains $P^3$. This proves the same
box estimates, and the convex boundary and superposition arguments
are unchanged. No uniformity as $t$ tends to $5/24$ is asserted.
