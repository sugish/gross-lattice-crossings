# Next experiment: the first unresolved axial map at the computed threshold

> Update. [The relative Euler argument](lens-axial-v48.md) rules out this map on paper. The [formal coefficient proof](../lean/GrossCrossings/Directional/LensObstruction47.lean) starts from the necessary equations.

**Research plan v47.** This note proposes a decision problem. It does not assert that the map exists. The two arithmetic notes [v45](minowa-ideas-v45.md) and [v46](minowa-digits-v46.md) supply evidence and a candidate general theorem, with the external inputs explicitly stated there.

## A concrete fork with a consequence in either direction

Let $X=S^{249}/C_5$, $Y=S^{441}/C_5$, using the standard scalar actions. Ask whether there is an axial map
$$X\times X\longrightarrow Y$$
inducing addition on fundamental groups. Write $b$ for the minimum target index, where the target dimension is $2b+1$. Use reduced topological complexity.

At $m=124$, the v45 calculation with $p=5,h=2$ gives $d=28$, $i=24$, hence exclusion of index $219$ assuming [Minowa, Lemma 5.1](https://arxiv.org/pdf/2612.15373#page=12). The v46 computation with the original presentation is zero at $d=27$ and nonzero at $d=28$. Thus $b\ge220$. By [González, Velasco and Wilson, equation (2)](https://arxiv.org/pdf/1111.4669#page=2), $2b\le\mathrm{TC}(X)$.

* If the map exists, $b=220$. Precompose on the second factor with complex conjugation. The resulting map $g$ induces subtraction. Its diagonal lifts to $S^{441}$ and is null by dimension. Its first-axis map is a 249-equivalence by the fundamental group calculation and the dimensions of the universal covers. With $q=1$, $r=249$, $\mathrm{cat}(Y)=441$ and $498\le249+441-1$, [García-Calcines and Vandembroucq, Theorem 3(b) and Example 5](https://arxiv.org/pdf/1106.4943#page=6) give $440\le\mathrm{TC}(X)\le441$.
* If there is no such map, $b\ge221$ and $\mathrm{TC}(X)\ge442$.

Since $T_5(125)=501$, the jump is $60$ or $61$ in the first case, and at most $59$ in the second. Neither direction requires the stronger comparison in Minowa's Theorem 2.5.

## What to compute

Let $\lambda_1,\lambda_2$ denote the two character lines and $\xi=\lambda_1^\vee\otimes\lambda_2$ over $B=X\times X$. After conjugating one input, the question is equivalent to a nowhere zero section of $V=221\xi$ (direct sum). A unit section is an equivariant map on the two sphere covers to $S^{441}$. Conversely the axial condition identifies the pullback of the target cover with the difference cover, giving such a map.

The dimension of $B$ is $498$, the real rank is $442$ and the excess is $56$. The projection of the unit sphere bundle is $441$-connected, and $498\le 2\cdot440+1$. Hence [Klein and Williams, Corollary 3.4](https://arxiv.org/pdf/math/0512479#page=10) makes vanishing of its stable cohomotopy Euler class necessary and sufficient. This gives a specific calculation to pursue. Tracking higher obstructions and their indeterminacies is part of the problem.

Two easier detectors already vanish.

1. In integral cohomology put $x=c_1(\lambda_1)$, $y=c_1(\lambda_2)$. In $(y-x)^{221}$ the surviving exponents of $x$ would have to lie between $97$ and $124$. Modulo $5$, $(1+z)^{221}=(1+z^{125})(1+z)^{96}$, so every relevant coefficient is a multiple of $5$. Both classes are killed by $5$ and $x^{125}=y^{125}=0$.
2. In complex $K$-theory use $x=[\lambda_1]-1$, $y=[\lambda_2]-1$. Again $x^{125}=y^{125}=0$ by the pullback from complex projective space. Expansion of $(1+x)^5=1$ gives $x^5=-5x(1+2x+2x^2+x^3)$ with the parenthesis a unit. Thus $5^{31}x=0$, and the same holds for $y$. For $i,j>0$, $i+j=221$, the product $x^iy^j$ is in $5^{\lfloor(i-1)/4\rfloor+\lfloor(j-1)/4\rfloor}xyK^0(B)$, hence zero. The two pure powers vanish too. Up to a unit, the complex $K$-Euler class is $(y-x)^{221}$.

## Scale the question

For $Q=p^A$, $m=Q-1$ in the range of v46, put $N=2m-d_*$ and $R_p(A)=b-N$. The obstruction gives $R_p(A)\ge0$ conditional on the preprint. For all sufficiently large $A$, $N>m$ and the same diagonal argument at the minimum target gives $T_p(m)=2b+\varepsilon$ with $\varepsilon\in\{0,1\}$. Hence
$$\Delta_p(Q)=2d_*+5-2R_p(A)-\varepsilon.$$
The main research question is how large $R_p(A)$ is. The estimate $R_p(A)=o(A)$ would give $\Delta_p(p^A)/A\to 2(p^2-1)$. Proving a positive linear lower bound on $R_p(A)$ along a subsequence would exhibit a systematic gap in this test. Neither is established. For $p\ge 5$, $A=3$, the v45 family gives $N=2p^3-p(p+1)$ and a uniform excess $2(p-1)(p+2)$ at that target. A proof at $5$ should be checked for which parts persist in this family.

In parallel, the geometric Lean task is to construct the simultaneous witness in [LensCriterion45.Comparisons](https://github.com/sugish/gross-lattice-crossings/blob/c58a16a53a527413ecdd21ef87a80894b8194687/lean/GrossCrossings/Directional/LensCriterion45.lean). Success there would finish the conditional unboundedness chain. It would not by itself decide this new quantitative question.
