# Typical and exceptional exponents for the arithmetic threshold

Fix an odd prime $p$. The correction to the threshold in [v46, §§3–4](minowa-digits-v46.md#3-exact-first-detection) has Gaussian fluctuations for a uniform exponent. Exceptional sequences realize every limiting ratio in $[0,1]$. Both statements concern the arithmetic obstruction. They give no distribution law for topological complexity and make no assertion of independence across primes.

## The quantity

Write $w=p-1$, $W=p^2-1$ and let $s_p$ denote the base-$p$ digit sum. For $A\ge1$ put

$$
e(k)=s_p(wk)/w,\qquad K=\min\{k\ge0:k+e(k)+1\ge A\},\qquad \gamma=A-K-e(K).
$$

The [digit formula](../lean/GrossCrossings/Directional/LensOpt46.lean) gives $\gamma\in\{0,1\}$. Define

$$
d_*(A)=WK+w\gamma,\qquad X(A)=A-\frac{d_*(A)}{W}=e(K)+\frac{p\gamma}{p+1}.
$$

For every $A\ge7$, [LensArithmetic46.eventually_iff](../lean/GrossCrossings/Directional/LensArithmetic46.lean) identifies $d_*(A)$ with the least successful parameter of both arithmetic tests, $initial$ and $full$. The formula defines $X$ also at smaller exponents.

## Uniform exponents

Let $A$ be uniform on $\{1,\ldots,p^h\}$. If $F$ agrees with $X$ outside any fixed finite set, then as $h\to\infty$,

$$
\frac{F(A)-h/2}{\sqrt{h(p+1)/(12(p-1))}}\ \Longrightarrow\ \mathcal N(0,1).
$$

**Proof.** Multiplication by $w$ permutes residues modulo $p^h$. Put $Y=s_p(wA\bmod p^h)/w$. Each [uniform digit divided by $w$](../lean/GrossCrossings/Directional/LensCluster46Digit.lean) has mean $1/2$ and variance $(p+1)/(12(p-1))$. The [quotient–remainder bijection](../lean/GrossCrossings/Directional/LensCluster46Fourier.lean) factors the characteristic function into $h$ identical factors, giving the Gaussian limit for $Y$.

Take $b=\lceil 2\log_p(h+2)\rceil$. Since $A-K\le h+2$, subtracting $w(A-K)$ from $wA$ affects only the lowest $b$ digits whenever $wA\bmod p^b\ge w(h+2)$. The [finite comparison](../lean/GrossCrossings/Directional/LensCluster46Error.lean) and [cutoff estimates](../lean/GrossCrossings/Directional/LensCluster46Asymptotics.lean) give, for $h\ge4$,

$$
\Pr(|X(A)-Y|>b+1)\le\frac{p-1}{h+2},\qquad (b+1)/\sqrt h\longrightarrow0.
$$

Each exceptional exponent changes the characteristic function by at most $2/p^h$. The normalized characteristic functions therefore have the same limit. [arithmetic_clt](../lean/GrossCrossings/Directional/LensCluster46CLT.lean) concludes convergence in distribution using Lévy's continuity theorem.

## Exceptional sequences

The set of limits of $X(A_n)/\log_p A_n$ over integer sequences $A_n\to\infty$ is exactly $[0,1]$. The digit bound gives $0\le X(A)\le\log_p A+3$. Conversely, fix $x\in[0,1]$ and set

$$
\ell=\max\{n+1,\lfloor xn^2\rfloor\},\qquad A_n=p^{n^2}+\frac{p^\ell-1}{p-1}+\ell+2.
$$

For $n\ge2$ the [explicit exponents](../lean/GrossCrossings/Directional/LensCluster46.lean) give $K=A_n-\ell-2$, $e(K)=\ell+1$, $\gamma=1$ and $\lfloor\log_p A_n\rfloor=n^2$. The [sample_bounds and cluster proofs](../lean/GrossCrossings/Directional/LensCluster46Limits.lean) bound the ratio's distance from $x$ by $4/n$, including both endpoints.

## Lean checks

From `lean/`, build the arithmetic identification and the two limit theorems together.

```sh
lake build GrossCrossings.Directional.LensArithmetic46 GrossCrossings.Directional.LensCluster46CLT
```

The limit files print the axiom dependencies of `cluster` and `arithmetic_clt`. Both use only `propext`, `Classical.choice` and `Quot.sound`.
