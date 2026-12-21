# From critical atomic mass to the multiplier law

[Paper, Theorems 1–2](multiple-atoms.md#1-the-experiment-and-the-three-regimes) · [Lean source](../../../lean/GrossCrossings/Directional/MultipleTypical.lean)

Fix $d=r\ge2$. Take odd primes $P\to\infty$ and the uniform sample
$\Omega_P=(\mathbb F_P^\times)^{r-1}$ with repetitions allowed.
Write $H=\log P$, $L=P^{r-1}$, $c=2^{r-1}/\zeta(r)$ and use $E$
for the multiplier average. The paper supplies the total atomic mass
$A$, the weight $W=w_r(M)$ of one shortest label (break ties
lexicographically) and $V=A-W$. In particular $0<W\le A$.

## Inputs and conclusions

| Paper input | Lean step |
|---|---|
| [§4](multiple-atoms.md#4-proof-of-theorem-1) gives $L EA=rcH+O(1)$ and $LA/H\to c$ in probability. | [`tv_tendsto`](../../../lean/GrossCrossings/Directional/MultipleTypical.lean#L268) applied to $LA/H$ gives total variation $1-1/r$ in the limit. Positive rescaling preserves TV. |
| [§5](multiple-atoms.md#5-the-shortest-label-and-the-rest-at-criticality) adds $E\lvert LV-cH\rvert=O(1)$. | [`critical_from_estimates`](../../../lean/GrossCrossings/Directional/MultipleTypical.lean#L321) gives all five limits below. For these limits [`critical_split`](../../../lean/GrossCrossings/Directional/MultipleTypical.lean#L276) also suffices with both errors $o(H)$. |
| [§8](multiple-atoms.md#how-much-does-observing-an-atom-change-the-multiplier-law) gives $E\min(LW,bH)=c\log H+O(1)$ for any fixed $b>0$, since eventually $1\le bH\le L$. | [`critical_from_clipping`](../../../lean/GrossCrossings/Directional/MultipleTypical.lean#L555) needs just the upper bound at $b=1$ **in place of** the probability input, retaining the two bounded errors. One constant can bound all three errors. |

## Which probabilities are being compared?

Given an observed atom $\mathcal E$, let $S$ mean the selected shortest
label was observed. By [§2](multiple-atoms.md#2-exact-accounting-of-atoms)
and [§6](multiple-atoms.md#6-sampling-after-an-atom-has-been-observed),
the conditional multiplier laws for $\mathcal E$, $(\mathcal E,S^c)$
and $(\mathcal E,S)$ have weights $A,V,W$ respectively. For weight
$X$ of positive mean, [`tv_eq_half_sum_abs`](../../../lean/GrossCrossings/Directional/MultipleTypical.lean#L105)
identifies $\mathrm{TV}(X)$ with the distance between the law of density
$X/EX$ and uniform.

| $d=r$ | $c$ | $\Pr(S^c\mid\mathcal E)=EV/EA$ | $\Pr(S\mid\mathcal E)=EW/EA$ | $\mathrm{TV}(A)$ | $\mathrm{TV}(V)$ | $\mathrm{TV}(W)$ |
|---|---|---|---|---|---|---|
| 2 | $2/\zeta(2)$ | $1/2$ | $1/2$ | $1/2$ | 0 | 1 |
| 3 | $4/\zeta(3)$ | $1/3$ | $2/3$ | $2/3$ | 0 | 1 |

The last five columns are limits. At $P=3$ each tuple has a single
admissible label, so $V=0$ and conditioning on $(\mathcal E,S^c)$ is undefined.
The residual estimate ensures $EV>0$ for all sufficiently large $P$.
Keep the oriented ratios for identifying $S$. At $P=5$, $a_2=2$,
the labels $(1,2)$ and $(2,-1)$ give $4$ and $1/4$.
[Folding](atom-dimensions.md) preserves total atomic mass but merges
these labels.

The lattice estimates and the identification of labels with atoms
are paper inputs. The typical ratio $A/EA\to1/r$ follows by dividing
the two limits in §4. It is distinct from the conditional branch
probability $EV/EA$ with the same limit. No Hecke input is needed here.
