# Checking the exact stopping point of the lens-space equations

Let $p$ be an odd prime, $A\ge3$, $Q=p^A$, $P=p^{A-1}$ and $w=p-1$. For every integer $k\ge Q$ the system (1)–(2) of [v48](lens-axial-v48.md#2-integral-lifting-and-separate-power-equations) on the equal factors $\mathbb CP^{Q-1}$ satisfies
$$
 \boxed{\quad\text{solvable at rank }k\ \Longleftrightarrow\quad
    k>k_*,\qquad k_*=2Q-P-p+1.\quad}
$$
Here $k$ is the number of complex summands. The corresponding lens target has dimension $2k-1$. For $p=5,A=3$, ranks $125$ through $221$ fail and every rank from $222$ passes. Passing does not produce a section or an axial map.

## What the Lean system tests

Work in $R=\mathbb Z[x,y]/(x^Q,y^Q)$ with $z=x+y$. The witnesses are the **same** two integral polynomials $F,G$ of degree $k-1$ in both tests,
$$
 p(xF+yG)=z^k,\qquad
 \mathcal P^a H=\binom{k}{a}z^{wa}H\pmod p
 \quad(a\ge1,\ H=F,G).
$$
The coefficient rule for $\mathcal P^a$ is the coefficient of $t^a$ after substituting $x+x^pt,y+y^pt$ for $x,y$.

For $Q\le k\le2Q-1$, set $W=2Q-k-1$, $b=Q-1-W$. Write
$$
 H=\sum_{i=0}^W (-1)^i h_i x^{Q-1-i}y^{b+i}.
$$
The bounds $0\le W\le Q-1$ make this the entire monomial basis. In [System](../lean/GrossCrossings/Directional/LensStopFull53.lean) the integral rows are
$p(g_i-f_{i+1})=(-1)^i\binom{k}{Q-1-i}$ for $i<W$.
The minus sign comes from the next coefficient of $F$. For each $i+wa\le W$, removing $(-1)^i$ gives the equation $L_a^b(h,i)=\binom{k}{a}R_a(h,i)$ over $\mathbb F_p$, where
$$
 L_a^b(h,i)=\sum_{j=0}^a h_{i+wj}
 \binom{Q-1-i-wj}{j}\binom{b+i+wj}{a-j},\qquad
 R_a(h,i)=\sum_{j=0}^{wa}(-1)^j\binom{wa}{j}h_{i+j}.
$$
Only the right side retains alternating signs because $w$ is even. These are all the surviving coefficients. At $k=2Q-1$ both tests have empty index ranges. For $k\ge2Q$ even the input polynomials are zero. Lean's natural subtraction sets the width to zero there, so unused list entries do not encode additional terms.

## Above the threshold

Write $M=Q-P$, $k=2M+s+1$. The inequality $k>k_*$ is exactly $s+w\ge P$. The [central valuation](../lean/GrossCrossings/Directional/LensStopCenter53.lean) leaves just $\binom{2M}{M}x^My^M$ in $z^{2M}$ modulo $p^2$ in $R$. Set $C=\binom{2M}{M}/p$. This is congruent to the scale $\binom{2p-2}{p-1}/p$ in v48 modulo $p$. Indeed in $(1+t)^p=1+t^p+pD(t)$ the degrees of $D$ lie between $1$ and $p-1$, so the term linear in $pD$ contributes nothing at degrees divisible by $p$. Hence $\binom{pn}{pr}\equiv\binom nr\bmod p^2$, and we iterate $A-1$ times.

Start both polynomials at $C x^M y^M z^s$. For $k\le 2Q-1$ their [stored coefficients](../lean/GrossCrossings/Directional/LensStop53.lean) are $(-1)^i C\binom{s}{P-1-i}$, with the binomial zero for a negative lower index. The discrepancy in each integral equation is divisible by $p^2$. Each row uses a different $g_i$, so [correcting that entry](../lean/GrossCrossings/Directional/LensStopLift53.lean) by a multiple of $p$ solves all integral rows without changing either reduction.

Both power sums vanish separately. Positive powers on $x^My^M$ vanish by Frobenius and truncation, since $P\mid M$ and $M+wP\ge Q$. On $z^s$ the $a$th power gives $\binom{s}{a}z^{s+wa}$, and $x^My^M z^P=0$ modulo $p$. This proves the stronger [Powers](../lean/GrossCrossings/Directional/LensStopPowers53.lean) condition for the construction. A general solution only requires equality of the two sides.

## Below the threshold

The [selected rows](../lean/GrossCrossings/Directional/LensRelative52.lean) already contradict one another at $k_*$. The v53 result `last_full` locates the greatest failure. To rule out every earlier rank in range, [step](../lean/GrossCrossings/Directional/LensAdvance54.lean) multiplies both polynomials by $z$. On stored lists this is $Sh_i=h_i-h_{i+1}$. The [integral rows](../lean/GrossCrossings/Directional/LensAdvanceLift54.lean) advance by subtracting adjacent equations and applying Pascal's identity.

For a new power row $i+wa\le W-1$, [Pascal on the two exponents](../lean/GrossCrossings/Directional/LensAdvanceLeft54.lean) gives
$$
 L_a^{b+1}(Sh,i)=L_a^b(h,i)-L_a^b(h,i+1)
   +L_{a-1}^b(h,i)-L_{a-1}^b(h,i+p).
$$
The last index is valid since $i+p+w(a-1)=i+wa+1\le W$. At power zero both sides are $h_i$. If $T$ shifts the list by one position, then $S=1-T$ and $R_a=S^{wa}$, so [the two differences on the right](../lean/GrossCrossings/Directional/LensAdvanceRight54.lean) after using the old equations have the same factor $R_a(Sh,i)$ by $S^p=1-T^p$. Their binomial multipliers add to $\binom{k+1}{a}$. Thus any earlier solution would advance to the forbidden rank. This is the extra implication in [v54, `solvable_iff`](../lean/GrossCrossings/Directional/LensAdvanceFull54.lean).

**Independent finite check.** We also solved the equations directly for every $Q\le k\le2Q+2$ at $(p,A)=(3,3),(3,4),(3,5),(5,3),(7,3)$. With ordinary coefficients $u_i,v_i$ (no alternating signs), first require $c_i=\binom{k}{Q-1-i}/p$ to be integral for $i<W$. Substitute $v_i=c_i-u_{i+1}$, keep $v_W$ free and row-reduce the two full power systems over $\mathbb F_p$. This suffices for integral lifting because one can lift all free coefficients and then define $v_i$ by the same exact equation. Of 834 ranks, 217 passed. The first passing ranks were $44,134,404,222,632$, respectively, with no later failures in the tested intervals.

**Scope.** The formal statement concerns the integral and full reduced-power coefficient system. The open-planner construction in [LensPlanner52](../lean/GrossCrossings/Directional/LensPlanner52.lean) is separate. The relative Euler argument from a nowhere-zero section to the equations remains on paper. The conditional TC bound uses `SectionLift`, which asks only for the selected equations.
