# From the smooth grid estimate to an exact gap interval

The upper side of the [partner threshold](partner-threshold-v21.md)
uses two analytic inputs. The passage from those inputs to the
half-open count is formalized in
[SharpWindow.lean](../../lean/GrossCrossings/Directional/SharpWindow.lean).
From `lean/` run `lake build GrossCrossings.Directional.SharpWindow`.
The entry point is `GrossCrossings.Directional.SharpWindow.Grid.relativeError_tendsto`.

## Exact statement

[Grid](../../lean/GrossCrossings/Directional/SharpWindowGrid.lean) takes
a finite family of source labels $i=(D,j)$ with $D>0$, nonnegative
weights $W_i$, a finite set of targets $E$ with natural multiplicities
$m_E$, and $R,X>0$. Put $\delta=X/R^2$, $q_i=R^2/D$ and
$$
 J_i=\delta\sum_{(E,D)=1}m_E\varphi(E)/E,\qquad
 F_i(f)=\sum_{(E,D)=1}m_E
   \sum_{\substack{n\in\mathbb Z\\(n,E)=1}}
      f((Ej/D-n)/\delta).
$$
The sum over $E$ always uses the given targets.
As the family varies along any filter, the hypotheses are

* `Close`. The ratios $D/R^2$ tend to one uniformly on the source labels.
* `Smooth`. For each fixed nonzero, nonnegative $C^\infty$ function
  with compact support in $(0,\infty)$, its weighted mean
  $M(f)=\sum_i W_i J_i\int_{\mathbb R} f$ is eventually positive and
  $\sum_i W_i|F_i(f)-J_i\int f|/M(f)\to0$.

For every fixed $0<a<b$, the conclusion is
$$
 \frac{\sum_i W_i|K_i-L_i|}{\sum_i W_iL_i}\longrightarrow0,\qquad
 L_i=(b-a)\frac XD\sum_{(E,D)=1}m_E\varphi(E)/E,
$$
where $K_i$ counts all coprime partner numerators with
$aX<Ej-Dn\le bX$, including multiplicities.
The theorem `denominator_pos` supplies eventual positivity.
[SharpWindowInteger](../../lean/GrossCrossings/Directional/SharpWindowInteger.lean)
proves that compact support leaves finitely many integer terms and that
$F_i(\mathbf1_{(a q_i,b q_i]})=K_i$. It imposes no uniqueness assumption.

## Why fixed tests suffice

Choose $\rho>0$ with $2\rho<a$ and $4\rho<b-a$.
[SharpWindowTest](../../lean/GrossCrossings/Directional/SharpWindowTest.lean)
and [SharpWindowBracket](../../lean/GrossCrossings/Directional/SharpWindowBracket.lean)
construct smooth bumps centered at $(a+b)/2$. With $r=(b-a)/2$,
the lower bump is one through radius $r-2\rho$ and zero from $r-\rho$.
The upper bump uses $r+\rho$ and $r+2\rho$. For $|q_i-1|\le\rho/b$
these fixed tests $f,g$ bracket the moving indicator at every point.
Their integrals differ from $(b-a)q_i$ by at most $6\rho$.

Write $J=\sum_i W_iJ_i$ and $A(f)=\sum_i W_i|F_i(f)-J_i\int f|$.
[SharpWindowRows](../../lean/GrossCrossings/Directional/SharpWindowRows.lean)
proves the sharp numerator is at most $A(f)+A(g)+6\rho J$.
Once $q_i\ge1/2$ its denominator is at least $(b-a)J/2$.
[SharpWindowLimit](../../lean/GrossCrossings/Directional/SharpWindowLimit.lean)
fixes the desired accuracy first, then $\rho$, then takes the two
smooth limits. No uniformity over shrinking smooth tests is assumed.

## Analytic inputs in this application

For $\beta=6/7$, $X\asymp R^{1+\eta}$ and $1/7<\eta\le6/7$,
the [smooth grid estimate](short-partners-v21.md#1-statement) has
$\delta T\asymp R^{\eta-1/7}$ and $\mathcal Q\asymp R^{2(\eta-1/7)}$.
Its power saving absorbs the logarithmic loss in the mean lower bound.
This supplies `Smooth`. [SharpWindowBox](../../lean/GrossCrossings/Directional/SharpWindowBox.lean)
derives `Close` from the actual box inequalities via
$|D/R^2-1|\le 2Ch+C^2(h^2+h)$. Its
`relativeError_of_bounded_power_box` assumes the smooth estimates and
$0\le h\le K R^{-\beta}$ with $R\to\infty$ and $\beta>0$. The case
$\eta=1/7$ has a [separate lower-bound argument](critical-width-v21.md).
