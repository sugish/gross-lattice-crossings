# Motion planners, axial lifts and the relative Euler input

**Reading guide to [v48](lens-axial-v48.md) and its Lean formalization.**
In Lean, $S(n)$ is the unit sphere of $\mathbb C^n$ and $L(p,n)=S(n)/\mu_p$.
Thus $n=m+1$ for $T_p(m)$, the source dimension is $2n-1$, and a target
of complex dimension $K$ has real dimension $2K-1$ and axial index $K-1$.
Reduced TC at most $2K-1$ means a [cover by $2K$ open planning domains](../lean/GrossCrossings/Directional/LensTC30.lean).

## Equivalences checked in Lean

For **any odd integer $p>1$** and $1\le n<K$, the following conditions
are equivalent by [LensPlanner52](../lean/GrossCrossings/Directional/LensPlanner52.lean)
(`tc_iff_difference`, `tc_iff_section` and `tc_iff_axial`).

1. $T_p(n-1)\le 2K-1$.
2. A continuous $B:S(n)^2\to S(K)$ satisfies $B(ax,by)=a^{-1}b\,B(x,y)$.
3. The [associated quotient bundle](../lean/GrossCrossings/Directional/LensSection36.lean)
   has a continuous section disjoint from its zero section.
4. A continuous map $L(p,n)^2\to L(p,K)$ has a continuous lift on the two
   source spheres satisfying $F(ax,by)=ab\,F(x,y)$.

For 1 to 2, [path lifting](../lean/GrossCrossings/Directional/LensPlannerRoot52.lean)
gives local labels in $\mu_p$. [Distance weights](../lean/GrossCrossings/Directional/LensPlannerWeight52.lean)
extend the weighted labels continuously by zero.
[Pairwise addition](../lean/GrossCrossings/Directional/LensPlannerPair52.lean)
leaves a nonzero tuple because no two roots are opposite. Normalizing gives
$B$. This direction, hence the lower bound $2K$ from nonexistence, needs
no condition $n<K$. The [reverse construction](../lean/GrossCrossings/Directional/LensDiffPlan31.lean)
uses $n<K$ to contract the antidiagonal restriction. In particular,
if the least axial index is $K\ge n$, the theorem `window` gives
$2K\le T_p(n-1)\le 2K+1$.

## Conventions in the paper

Lean passes between 2 and 4 by conjugating the first input and proves
continuity on the quotients. For $n,K\ge2$, the spheres are simply connected.
On paper, lifting a loop and recording its deck transformation identifies
condition 4 with addition on fundamental groups. Conversely a map inducing
addition lifts after precomposition with the two sphere covers, and its
action on deck transformations gives the displayed equation. The Lean
definition `Axial` uses condition 4 directly.

For the tensor convention of v48, a representative $(x,y,z)$ in 3 transforms
as $(ax,by,a^{-1}bz)$. In unit frames its $j$th slot gives
$\overline{z_j}(x^\vee\otimes y)$ in $\lambda_1^\vee\otimes\lambda_2$,
where $x^\vee(x)=1$. The lift in 4 gives
$\overline{F_j(x,y)}(x\otimes y)$ in $\lambda_1\otimes\lambda_2$.
Both expressions are invariant. These tensor identifications are on paper.

## What remains conditional

[SectionLift](../lean/GrossCrossings/Directional/LensRelative52.lean) is the
unformalized implication from 3 to the coefficient identities of v48, §§2–3.
It includes passage to the sum character, the relative Euler class, the two
Thom summands in Mayer–Vietoris, and the reduced powers. For $L=2n-K-1$,
the same two integer lists $f,g$ must satisfy
$$
p(g_i-f_{i+1})=(-1)^i\binom K{n-1-i}\qquad(0\le i<L).
$$
Their reductions must satisfy the [Cartan equations](../lean/GrossCrossings/Directional/LensCartan47.lean)
for $\mathcal P^1$ at $i+p-1\le L$ and for $\mathcal P^p$ at $i=0$
when $p(p-1)\le L$.

For an odd prime $p$, $A\ge3$, $Q=p^A$ and $K=2Q-p^{A-1}-p+1$,
`no_coefficients` proves [inconsistency](../lean/GrossCrossings/Directional/LensObstruction47.lean)
without a geometric hypothesis. With `SectionLift p Q K` as an explicit
premise, `power_lower` and `power_jump` yield
$$
T_p(Q-1)\ge 2K,\qquad T_p(Q)\le T_p(Q-1)+2p^{A-1}+2p-1.
$$
The theorem `five` specializes this to $n=125$, $K=221$, hence dimensions
$249$ and $441$. The bounds $T_5(124)\ge442$ and $\Delta_5(125)\le59$
are paper results with a **conditional Lean deduction**. The local axiom
checks list only `propext`, `Classical.choice` and `Quot.sound`.
An explicit theorem premise remains visible in its type.
