# The lower limit for all maximal orders in a ramified algebra

For each sufficiently large prime $p$, choose one rational quaternion
algebra $A_p$ ramified exactly at $p$ and infinity. For a maximal order
$S$ in this algebra write $r_S(n)$ for the number of primitive elements
of norm $n$ in $\{x-\bar x:x\in S\}$, counting both signs. Put

$$
 B(A_p)=\max_{S,T}\min\{n\in\mathbb Z_{>0}:r_S(n)>r_T(n)\},
$$

over ordered pairs of maximal orders not conjugate by a unit of $A_p$.
The choice of algebra and the maximum are made in this order.

**Lean theorem.** There exists such a family for $p\ge1\,468\,408$,
with the maximum attained, $6B(A_p)>p$, and

$$
 \liminf_{p\to\infty,\ p\ {\rm prime}}\frac{B(A_p)}p=\frac16 .
$$

See [`maximal_order_liminf`](../../../lean/GrossCrossings/Directional/RamifiedLimit.lean).
It has no hypotheses. `ExactMaximum` includes both a uniform upper
cutoff and a witnessing pair. `exact_max_min` gives the displayed
max–min interpretation. The value assigned off the prime tail is
irrelevant to the limit. [Replay and axiom check](CHECKS.md#lean).

## Why a single pair suffices

1. The [matrix and trace-basis argument](matrix.md#nonconjugate-orders)
   already gives a cutoff $B_T(p)$ over **all** trace-basis models
   of determinant $p^2$, with $\liminf B_T(p)/p=1/6$. The models
   need not share a rational span.
2. In the rational span of any one such order, [every maximal order has
   that determinant](order-discriminant.md). Gross isometry there is
   equivalent to conjugacy by a rational unit. Hence $B(A_p)\le B_T(p)$
   for every such span, by [`maximal_le_type`](../../../lean/GrossCrossings/Directional/GrossSandwich.lean).
3. For the reverse bound we need two orders in **one** span per prime.
   Retain the [marked planes](../../../lean/GrossCrossings/Directional/CommonPairData.lean)
   in the [two constructions at 31](matrix.md#an-effective-alternative-at-31).
   Their first squared lengths agree, say $a$. If $x,y$ are the two pure
   vectors in a plane of Gram determinant $b$, then $xy-yx$ anticommutes
   with $x$ and has norm $4b$. This gives the [rational presentation](../../../lean/GrossCrossings/Directional/CommonPresentation.lean)
   $(-a,-4b)$. In the common-plane case the two determinants agree. In
   the other case $a=31$ and the determinants are $8p$ and $4p$.
   With $i^2=-31$, replacing $j$ by $(1+i)j/4$ doubles its squared norm
   and preserves anticommutation. Thus the [two symbols are isomorphic](../../../lean/GrossCrossings/Directional/Axis31Equiv.lean)
   in this case as well.
4. [Transport the second order](../../../lean/GrossCrossings/Directional/GrossOrderTransport.lean)
   to the first span. The [pair](../../../lean/GrossCrossings/Directional/CommonPairOrders.lean)
   remains nonconjugate, and $r_S(n)\le r_T(n)$ for every $0<6n<p$.
   The upper cutoff guarantees a crossing. Since $6\nmid p$, this gives
   $p<6B(A_p)$. The [chosen family and its limit](../../../lean/GrossCrossings/Directional/ExplicitSpan.lean)
   follow by the two inequalities. No estimate for the number of types
   is required.

## Checking the algebra

A [single rational basis change](../../../lean/GrossCrossings/Directional/OrderSymbolGram.lean)
identifies the norm with $\langle1,a,b,ab\rangle$ for a presentation
$(-a,-b)$ with $a,b>0$ (new parameters). This is positive definite over
the reals. At $\ell\ne p$ the integral norm polynomial $v^tTv/2$ has
a nonzero zero modulo $\ell$ by Chevalley–Warning. Its gradient $Tv$
is nonzero there since $\det T=p^2$. [Hensel lifting](../../../lean/GrossCrossings/Directional/OrderHensel.lean)
works also at 2, using the integral polynomial before reduction.

At $p$, after separating the scalar square, let $G$ be the adjugate of
the reduced polar matrix with leading block
$\left(\begin{smallmatrix}2k&W\\W&2b\end{smallmatrix}\right)$ and
$d=4kb-W^2$. Reduction and the [axis obstruction](../../../lean/GrossCrossings/Directional/AxisObstruction.lean)
give $0<k,d<p$ and $-d$ nonsquare modulo $p$. The
[square completion](../../../lean/GrossCrossings/Directional/PolarAnisotropy.lean)
for $v=(x,y,z)$ is

$$
 kd(s^2+G[v])=
 k\big((G_{02}x+G_{12}y+dz)^2+d s^2\big)
 +p\big((2ky-Wx)^2+d x^2\big).
$$

Every nonzero binary norm here has even valuation. The two terms
cannot cancel unless both vanish, forcing all coordinates to vanish.
[Transporting the local tests](../../../lean/GrossCrossings/Directional/OrderSymbolLocal.lean)
and [checking division and splitting](../../../lean/GrossCrossings/Directional/OrderSymbolDivision.lean)
therefore certifies [the same symbol at every place](../../../lean/GrossCrossings/Directional/OrderSymbolRamification.lean).

The formal statement tests the rational symbol over each local field.
It constructs one model per prime. Identifying **every separately
prescribed presentation** with that model, or transferring the entire
matrix spectrum to it by this route, requires a further
[global classification step](tau-ceti.md). That step is absent from
the proof of the lower limit above. The [later joint build](../../../global-lean/)
establishes it and derives both limiting extrema for a prescribed
family. [Global argument](global-input.md).
