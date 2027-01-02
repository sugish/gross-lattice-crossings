# Distinguishing classes in the two Thom summands

In [v48, §2](lens-axial-v48.md#2-integral-lifting-and-separate-power-equations),
the relative Mayer–Vietoris sequence presents the even relative group by two
Thom summands. Here we describe when two pairs give the same class in that
presentation. The calculation works for integers $p>0$ and $k\ge Q\ge1$.
The lens-space application in v48 uses an odd prime.

Put $R=\mathbb Z[x,y]/(x^Q,y^Q)$ with both variables of degree one and
$R_{-1}=0$. Consider the cokernel

$$
C_k=\operatorname{coker}\bigl(R_{k-2}\longrightarrow R_{k-1}^2,\quad
H\longmapsto(pyH,-pxH)\bigr).
$$

Write $F_n$ for the coefficient of $x^ny^{k-1-n}$ in $F$. The surviving
indices in degree $k-1$ form the integer interval $B=[k-Q,Q-1]$.
Encoding a monomial of degree $d$ by $X^n$ keeps $d$ as separate data.
Only $0\le n\le d$, $n<Q$, $d-n<Q$ are read. Thus changing coefficients
outside this window has no effect on the class.

## Criterion

Two pairs $(F,G)$ and $(F',G')$ represent the same element of $C_k$ if
and only if all the following data agree.

1. Their absolute images $p(xF+yG)$ in $R_k$.
2. Their two reductions $F,G$ separately in $R_{k-1}/pR_{k-1}$.
3. When $k=Q$, the two **integer** coefficients $F_{Q-1}$ and $G_0$.

At $k=Q$, adding $p x^{Q-1}$ to $F$ or $p y^{Q-1}$ to $G$ preserves the
first two data but changes the corresponding endpoint. For $k>Q$ there
is no endpoint condition.

**Proof.** An incoming term preserves the first two data by cancellation
and divisibility. Its first component has a factor $y$ and its second a
factor $x$, giving the endpoint condition.

Conversely let $A=F-F'$ and $D=G-G'$. A coefficient $H_n$ contributes
$pH_n$ to $A_n$ and $-pH_n$ to $D_{n+1}$, retaining only indices in $B$.
If both survive, $n+1$ survives in degree $k$ and
$p(A_n+D_{n+1})=0$. Hence $A_n=-D_{n+1}$. Reconstruct $H$ for
$0\le n<k-1$ by

$$
H_n=
\begin{cases}
A_n/p & n\in B,\\
-D_{n+1}/p & n\notin B,\ n+1\in B,\\
0 & \text{otherwise}.
\end{cases}
$$

Set all other coefficients to zero. Whenever the column contributes,
the chosen division is exact by the reductions. If neither index survives,
the coefficient can be arbitrary, including the integer quotient used in
Lean. Every visible coordinate is covered except $A_{Q-1},D_0$ when
$k=Q$, and those differences vanish by assumption. This proves the criterion.

## Group structure

Distinct columns have disjoint support. Each nonempty column is $p$ times
a primitive vector, either a signed coordinate or a difference of two
coordinates. It contributes one cyclic summand of order $p$ and, in the
two-coordinate case, one free summand. With $m=2Q-k$ this gives

$$
C_k\cong
\begin{cases}
\mathbb Z^{Q+1}\oplus(\mathbb Z/p)^{Q-1} & k=Q,\\
\mathbb Z^{m-1}\oplus(\mathbb Z/p)^{m+1} & Q<k<2Q,\\
0 & k\ge2Q .
\end{cases}
$$

Indeed, $k=Q$ has $Q-1$ double columns and two untouched coordinates.
For $Q<k<2Q$ there are $m-1$ double columns and two single columns.
In particular $C_1=\mathbb Z^2$ for $Q=1$, whereas $C_{2Q-1}$ for $Q>1$
is $(\mathbb Z/p)^2$.

## Lean scope

For the relation on polynomial representatives, the forward direction uses
[reduced](../lean/GrossCrossings/Directional/LensMVBase57.lean),
[forget](../lean/GrossCrossings/Directional/LensMVForget57.lean) and
[edge](../lean/GrossCrossings/Directional/LensMVEdge58.lean).
[Edge, delta and recovered](../lean/GrossCrossings/Directional/LensMVRecover58.lean)
specify the endpoint condition and the reconstruction.
[first_eq](../lean/GrossCrossings/Directional/LensMVFirst58.lean) and
[second_eq](../lean/GrossCrossings/Directional/LensMVSecond58.lean)
verify the two components of this witness. The direct sum calculation
and the passage from the topological sequence to the presentation are
paper arguments.

## Reproduction

In [LensMVCriterion58](../lean/GrossCrossings/Directional/LensMVCriterion58.lean),
`criterion` characterizes the relation on pairs, `equality` states the
result for equality in the quotient, and `interior` drops the endpoint
condition for $k>Q$.
[edge_needed](../lean/GrossCrossings/Directional/LensMVExample58.lean)
compares $(3x^2,0)$ with $(0,0)$ at $p=Q=k=3$. The absolute difference
$9x^3$ vanishes and the reductions agree, but the classes differ.
[other_edge_needed](../lean/GrossCrossings/Directional/LensMVExampleRight58.lean)
shows the corresponding failure for $(0,3y^2)$. Thus neither integer endpoint can be dropped.
From the repository's `lean/` directory, build the criterion and the examples with

```sh
lake build GrossCrossings.Directional.LensMVCriterion58 GrossCrossings.Directional.LensMVExampleRight58
```

The [two-variable check](lens-mv-check-v57.py) tests invariance of the
absolute image and both sides of the reduced-power equations under changes
of representatives. This finite check tests the forward implication only.
From the repository root, with Python 3.10 or later and assertions enabled,
run

```sh
python -B paper/lens-mv-check-v57.py
```

Expected output

```text
Parameter triples, empty input windows: 545 135
Source, exterior, combined changes: 11235 16890 545
Total changes checked: 28670
```
