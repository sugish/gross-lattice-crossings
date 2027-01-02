# Which binary substitutions preserve detection?

**Verification guide v52.** The [Pascal transform](lens-vandermonde-v51.md) uses a shear. The same argument extends to all integral changes of two variables that are invertible modulo $p$. In positive degree this hypothesis is necessary for a rule valid on **every** vector.

## Exact criterion

Fix a prime $p$ and $d\ge0$. Pair $f\in\mathbb Z^{d+1}$ with degree-$d$ binary forms by
$\langle f,X^{d-i}Y^i\rangle=f_i$.
Put $D=XY^p-X^pY$, $Z=D^{p-1}$ and $W=p^2-1$. A vector is **undetected** if
$$
 p^{k+1}\mid\langle f,Z^k H\rangle
 \quad\text{for every }0\le Wk\le d
 \text{ and every integral homogeneous }H\text{ of degree }d-Wk .
$$
It is **detected** otherwise. Setting $Y=1$ gives exactly [the polynomial levels](../lean/GrossCrossings/Directional/LensDirect46Pair.lean#L22). Their [equivalence to the full relation lattice](../lean/GrossCrossings/Directional/LensDirect46LevelSpan.lean#L112) and [localization at $p$](../lean/GrossCrossings/Directional/LensDual46Local.lean#L80) are separate Lean results.

Let $g=\bigl(\begin{smallmatrix}a&b\\c&e\end{smallmatrix}\bigr)$ have integer entries and write $\delta=ae-bc$. Define
$$
 \langle g_* f,P\rangle=\langle f,P(aX+bY,cX+eY)\rangle .
$$

**Theorem.** Every $g$ sends undetected vectors to undetected vectors. Moreover
$$
 \bigl(\forall f,\ g_*f\text{ is detected }\iff f\text{ is detected}\bigr)
 \quad\Longleftrightarrow\quad d=0\ \text{or}\ p\nmid\delta .
$$
The quantifier matters. When $p\mid\delta$ and $d>0$, at least one detected vector loses detection. Other vectors may retain it.

## Proof and Lean checkpoints

1. **Preservation.** By Frobenius, $D(g(X,Y))\equiv\delta D(X,Y)\pmod p$. Hence the substituted $Z$ equals $\delta^{p-1}Z+pE$ for an integral form $E$ of degree $W$. In the expansion of the substituted $Z^kH$, a term containing $Z^\ell$ has a factor $p^{k-\ell}$ and a remaining form of degree $d-W\ell$. The original level $\ell$ supplies $p^{\ell+1}$. This proves [forward preservation](../lean/GrossCrossings/Directional/LensDualSymmetry52Levels.lean#L128) even when $\delta=0$.
2. **Reflection.** The [adjugate identity](../lean/GrossCrossings/Directional/LensDualSymmetry52.lean#L107) gives $(\operatorname{adj}g)_*g_*f=\delta^d f$. If $p\nmid\delta$, this scalar can be cancelled at every level. See [the resulting equivalence](../lean/GrossCrossings/Directional/LensDualSymmetry52Levels.lean#L150).
3. **Necessity.** Suppose $d>0$ and $p\mid\delta$. Lift a nonzero kernel vector modulo $p$ to $(r,s)\in\mathbb Z^2$. The evaluation vector $f_i=r^{d-i}s^i$ is detected at level zero by an endpoint. Its [image is evaluation at $g(r,s)$](../lean/GrossCrossings/Directional/LensDualSymmetry52Sharp.lean#L50), so every entry is divisible by $p^d$. This kills every level since $k+1\le d$ when $Wk\le d$. See [the explicit witness](../lean/GrossCrossings/Directional/LensDualSymmetry52Sharp.lean#L122). In degree zero [every matrix acts identically](../lean/GrossCrossings/Directional/LensDualSymmetry52Sharp.lean#L130).

## Using the criterion

The [direct binomial test](../lean/GrossCrossings/Directional/LensDual46Direct.lean#L39) may now be computed in any such coordinates. For example, replacing a direct vector by $g_*f$ with $p\nmid\delta$ preserves the entire set of detecting degrees, hence its largest member. One can choose a coordinate system convenient for a binomial calculation without a fresh comparison of relation lattices.

Take $g(X,Y)=(X+2Y,X-Y)$, of determinant $-3$.

- For $p=5,d=24$, put $f_4=5$ and all other entries zero. Level zero vanishes. At level one, $\langle f,Z\rangle=5$ and $\langle g_*f,Z\rangle=103680\equiv5\pmod{25}$ by expansion. Both detect.
- For $p=3$ and any $d>0$, evaluation at $(1,1)$ is detected, but its image is evaluation at $(3,0)$ and is undetected.

These examples illustrate the finite test. The theorem makes no assertion about maps of lens spaces or the Brown–Peterson and topological complexity comparisons.

## Reproduction

From the repository's `lean/` directory, using the pinned toolchain and dependencies, run

```sh
lake build GrossCrossings.Directional.LensDualSymmetry52Sharp
lake env lean -DwarningAsError=true GrossCrossings/Directional/LensDualSymmetry52Sharp.lean
```

The final [exact criterion](../lean/GrossCrossings/Directional/LensDualSymmetry52Sharp.lean#L138) is `GrossCrossings.Directional.LensDualSymmetry52.Change.exact_criterion`. Its axiom report lists only `propext`, `Classical.choice` and `Quot.sound`.
