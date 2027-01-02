# How often are the jumps large?

Fix an odd prime $p$. Write $T_p(m)$ for the reduced topological complexity
of $S^{2m+1}/C_p$ with the scalar action. For a positive integer $A$, set

$$
Q=p^A,\qquad J_p(A)=T_p(Q)-T_p(Q-1),\qquad
D=(2p-1)p^2,\qquad \lambda=\frac{2(p-1)}{2p-1}.
$$

We count **exponents** $1\le A\le N$, giving each exponent equal weight.
The density below concerns large jumps among these exponents. The powers
$Q$ themselves have natural density zero among all dimension indices.

## Lower density

For every real $r\le\lambda$, put
$C_r(N)=\#\{1\le A\le N:J_p(A)>rA\}$. Then

$$
C_r(N)\ge\left\lfloor\frac{N}{D}\right\rfloor,\qquad
\liminf_{N\to\infty}\frac{C_r(N)}N\ge\frac1D.
$$

Indeed, for $A_j=2p-1+Dj$ with $j\ge0$, the
[geometric bound](../lean/GrossCrossings/Directional/LensRay46Growth.lean)
gives $J_p(A_j)\ge 2(p-1)(1+p^2j)+2=\lambda A_j+2$.
The additive $2$ keeps the inequality strict even at $r=\lambda$.
Each complete block of $D$ consecutive exponents contains one $A_j$.
Dividing the count by $N$ gives at least $1/D-1/N$ for $N>0$.
For example, at $p=3$ every exponent $5+45j$ gives $J_3(A)>4A/5$.

See [LensJumpDensity52](../lean/GrossCrossings/Directional/LensJumpDensity52.lean),
especially `count` and `lower_density`. The assertion uses lower natural density
and requires no limit for $C_r(N)/N$.

## Mean over all positive exponents

With $k=\lfloor N/D\rfloor$, the signed jumps satisfy

$$
\sum_{A=1}^{N}J_p(A)\ge 2pk+(p-1)p^2k(k-1),\qquad
\frac1N\sum_{A=1}^{N}J_p(A)\longrightarrow+\infty.
$$

The [exact value](../lean/GrossCrossings/Directional/LensPowers32.lean)
$T_p(Q)=4Q+1$ and the [ceiling](../lean/GrossCrossings/Directional/LensCeiling32.lean)
$T_p(Q-1)\le4Q-3$ imply $J_p(A)\ge4$ for every $A$.
Thus every exponent gives a positive jump. The density question above
asks how often the jump exceeds a **linear** threshold.

By [nonnegativity](../lean/GrossCrossings/Directional/LensSlope52.lean)
we can retain just the first $k$ progression terms. Summing their bounds
$2p+2(p-1)p^2j$ for $0\le j<k$ gives the displayed polynomial.
Since $k/N\to1/D$, its quadratic term forces the mean to diverge.
No assumption on detection at $Q-1$ enters either conclusion.

See [LensMeanJump52](../lean/GrossCrossings/Directional/LensMeanJump52.lean),
`total_lower` and `average_diverges`.
