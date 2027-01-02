# A direct Pascal transform for the full coefficient test

**Working note v51.** The direct binomial vector and the reversed negative-binomial vector give the same vanishing test in the full localized presentation. The proof works for every prime $p$ and every integer $Q>d\ge 0$. It only uses finite polynomial identities.

## Statement

Put $w=p-1$, $P=pw$, $W=p^2-1$, $m=Q-1$, $N=2m-d$. For $0\le i\le d$ set
$$
q_i=\lfloor i/w\rfloor,\quad
t_i=q_i-1-\lfloor(q_i-1)/p\rfloor,\quad
k_i=\min\{\lfloor i/P\rfloor,\lfloor(d-i)/w\rfloor\}.
$$
In particular $t_i=0$ when $q_i=0$. Write
$$
\phi_i(f)=\sum_{r=0}^{t_i}(-1)^r\binom{t_i}{r} f_{i-wr}.
$$
The [full relation lattice](minowa-digits-v46.md#1-the-complete-presentation) consists of the integral vectors satisfying $p^{1+k_i}\mid\phi_i(f)$ for all $i$. For integral vectors this is also the [test after localization at $p$](../lean/GrossCrossings/Directional/LensDual46Local.lean#L98).

**Theorem.** For
$$
F_i=\binom N{m-i},\qquad G_i=\binom{2m-i}{m-i},\qquad
C_i=[z^{m+wt_i-i}]\,(1-z)^{-Q}(1-z^w)^{t_i},
$$
the following are equivalent.

1. $F$ lies outside the full relation lattice.
2. $G$ lies outside the full relation lattice.
3. Some $i$ satisfies $p^{1+k_i}\nmid C_i$.

The detecting indices can change. For example, take $p=3$, $Q=27$, $d=10$. At $i=6$ the residues of $\phi_i(F),\phi_i(G)$ modulo $9$ are $6,0$. At $i=8$ both residues are $6$. These are direct evaluations of the displayed sums.

## Proof

Pair a vector $f$ with polynomials of degree at most $d$ by $\langle f,X^j\rangle=f_{d-j}$. Set $D=X-X^p$ and $Z=D^w$. We first rewrite the test as
$$
 p^{k+1}\mid\langle f,Z^k H\rangle
 \quad\text{for every } k\ge0,\quad H\in\mathbb Z[X],\quad Wk+\deg H\le d.
 \tag{1}
$$
Indeed, at level $k$ the relevant indices are $Pk\le i\le d-wk$. The polynomial representing $\phi_i$ is $X^{d-i}(1-X^w)^{t_i}$. Writing $q_i=pu+r$ with $0\le r<p$ gives $t_i=wu+\max(r-1,0)$, hence $t_i\ge wk$ and $i-wt_i\ge wk$. Dividing the polynomial by $Z^k$ leaves
$$
 X^{d-i-wk}(1-X^w)^{t_i-wk}.
$$
Its degree is at most $d-Wk$. The lowest exponents run once through $0,\ldots,d-Wk$, each with coefficient one. This gives an integral triangular basis and proves (1). See [the fixed-order calculation](../lean/GrossCrossings/Directional/LensDirect46Level.lean#L57) and [the full span equivalence](../lean/GrossCrossings/Directional/LensDirect46LevelSpan.lean#L112).

For every integer $b$, reduction modulo $p$ gives $D(X+b)\equiv D(X)$. Thus $Z(X+b)=Z(X)+pE(X)$ with $\deg E\le W$. Expanding the translate of $Z^k H$ gives terms
$$
 \binom{k}{\ell}p^{k-\ell} Z^\ell E^{k-\ell} H(X+b).
$$
The last two factors have combined degree at most $d-W\ell$. Level $\ell$ of (1) supplies $p^{\ell+1}$, so the pairing of each term is divisible by $p^{k+1}$. Translation by $-b$ proves the converse. This is [translation invariance at all levels](../lean/GrossCrossings/Directional/LensDual46Shift.lean#L102).

For $b=1$ the adjoint on vectors is $(Tf)_i=\sum_{j=0}^{d-i}\binom{d-i}{j} f_{i+j}$. By [Vandermonde convolution](../lean/GrossCrossings/Directional/LensVandermonde49.lean#L53),
$$
 (TF)_i=\binom{N+d-i}{m-i}=G_i .
$$
Hence $F$ and $G$ pass the same full test. Reversing the sum in $\phi_i(G)$ gives $\phi_i(G)=(-1)^{t_i} C_i$, proving the theorem. Lean verifies [the transform for arbitrary $Q$](../lean/GrossCrossings/Directional/LensDual46Direct.lean#L31) and [the signed reversal for $Q=p^A$](../lean/GrossCrossings/Directional/LensDual46Reverse.lean#L26).

## Consequence and scope

For odd $p$, $Q=p^A$ and $A\ge7$, let $d_*$ be the [digit threshold](minowa-digits-v46.md#statement). The [arithmetic threshold theorem](../lean/GrossCrossings/Directional/LensArithmetic46.lean#L14) and the [direct test](../lean/GrossCrossings/Directional/LensDual46Direct.lean#L39) give detection exactly when $d\ge d_*$. Among $0\le d<Q-1$, the [largest detected direct exponent](../lean/GrossCrossings/Directional/LensDual46Direct.lean#L44) is $2Q-2-d_*$.

This proof bypasses the auxiliary power $M$, degree-specific cancellation and change of exponents in [v49, §3](lens-direct-bp-v49.md#3-a-reversible-change-of-exponents), and the large-$M$ binomial reduction in [§5](lens-direct-bp-v49.md#5-from-the-cyclic-coordinates-to-an-euler-class). In the geometric range $d<Q-1$ one can apply the coefficient lemma of §4 directly with $a=b=m$. The Brown–Peterson identification of the presentation, the Euler-class comparison and the reduction to topological complexity in §6 remain paper arguments. The Lean maximum concerns this finite presentation alone.
