# Sharp shift exponents for the permutation contribution

Here we keep **only** the vector pairs coming from signed permutations
of a ternary matrix. We determine the size of their shift averages,
including the nonzero shifts, up to subpowers. The scale depends on
where the square is taken. No lower bound on a signed sum follows
merely by deleting the other vector pairs.

## 1. Statement

Use $4/7\le\beta\le6/7$, $0<\tau<1/3$, $h\asymp R^{-\beta}$,
$H=Rh$, $U=R\sqrt h$, $T=H^2U$, $N=RU^2$, $X=R/h$, and
$Q=U^2H^\tau$. We write $\lesssim,\gtrsim$ for bounds up to
$R^{o(1)}$. Consider the two arrays

* $Z_b(g)$ of [condition (G)](gap-covariance-v21.md#1-one-condition),
  with $b=(D,E,d,e)$, $a_b=(d,e)$ and gap $g=de\,\xi$,
* $Y_i(p)$ of [condition (Gw)](shift-v22.md#1-weighted-reduction),
  with $i=(C,C')$, $A=(D,E)$, weight $\omega_i$ and gap $p=DE\,\xi$.

Here $D\ne E$ and $\xi$ is the centred difference of the two
fractions. In either array, expand the block coefficients into the
original vector sums. The superscript $\mathcal P$ retains just the
[permutation tuples](harmonics-v22.md#3-extracting-the-permutation-contribution),
counting each tuple once. The superscript $\circ$ denotes the remainder.
In particular $Z^\circ=Z-Z^{\mathcal P}$.

For a finitely supported array $F_i(t)$ on integer gaps put
$$
 \begin{aligned}
 D(F)&=\sum_{i,t}|F_i(t)|^2,\\
 V_J(F)&=\operatorname{Re}\sum_i\sum_{1\le r<J}(1-r/J)
                 \sum_t F_i(t+r)\overline{F_i(t)},\\
 B_J(F)&=J^{-2}\sum_{i,s}\left|\sum_{s<t\le s+J}F_i(t)\right|^2
       =\frac{D(F)+2V_J(F)}J .
 \end{aligned}
$$
Thus $B_J^{1/2}$ obeys the triangle inequality,
$B_J(F)\le D(F)$, and $|V_J(F)|/J\le D(F)/2$ by Cauchy.

**Theorem.** For any fixed box, parity and real smooth compactly
supported test,
$$
 D(Z^{\mathcal P})\lesssim
   \frac{T^2}{RH}(1+H^2/U),\qquad
 D(Y^{\mathcal P})\lesssim\frac{T^2}{RH^2}. \tag{1}
$$
The first bound sharpens [Harm5](harmonics-v22.md#4-what-a-residual-estimate-would-have-to-bound).
For the fixed small box and positive test of
[Harm3](harmonics-v22.md#1-the-endpoint-statement) the following
exponents are attained. In each row $F$ is the indicated permutation
array, **not** the original array. For any fixed $\eta>0$ and integers
$R^\eta\le J\ll X$, each of $D(F), B_J(F), V_J(F)/J$ is positive
and equals $R^{\lambda+o(1)}$.

| $F$ | Range | $\lambda$ |
|---|---|---|
| $Z^{\mathcal P}$ | $2/3\le\beta\le6/7$ | $4-4\beta$ |
| $Y^{\mathcal P}$ | $4/7\le\beta\le6/7$ | $3-3\beta$ |

The exponents for $D,B_J$ hold also for $1\le J\ll X$. The same
box works at every fixed exponent, with $|n_0-R^3/2|\le N+1$.

## 2. Upper bounds

Say $C\sim C'$ when $D\ne E$ and a diagonal entry is shared in either
order. Every permutation tuple uses such a pair. For a fixed $C$,
$$
 \sum_{C'\sim C}\sqrt{(D,E)}\lesssim HU. \tag{2}
$$
Indeed, fix a divisor $l\mid D$ equal to $(D,E)$. There are $O(H)$
choices of the other diagonal entry. Given both entries $a',b'$,
the congruence $u'^2\equiv a'b'\bmod l$ leaves
$\lesssim 1+U/\sqrt l\ll U/\sqrt l$ choices by the
[prime power root bound](shift-v22.md#2-divisibility-and-multiplicities)
and $l\le|D-E|\ll U^2$. Sum over divisors and over the possible
positions of the shared entry.

Let $n_{DE}$ count ordered block pairs $C\sim C'$ at these two
minors. Each yields $O(U)$ permutation tuples by the argument of
[Harm4](harmonics-v22.md#3-extracting-the-permutation-contribution).
At a gap $g$ there are at most $a_b$ numerator pairs. Since
$a_b\mid g$ there are $O(X/a_b)$ possible nonzero gaps. Thus
$$
 |Z_b^{\mathcal P}(g)|\ll
   \frac{n_{DE}}{m_E}\frac{U a_b^{3/4}}{R^2},\qquad
 D(Z^{\mathcal P})\lesssim
   \frac1R\sum_{D\ne E}\sqrt{(D,E)}\,\frac{n_{DE}^2}{m_E^2},
$$
using $XU^2/R^4=1/R$ and a divisor bound for $d,e$.
Now $n_{DE}\le m_Dm_E$, so $n_{DE}^2/m_E^2\le n_{DE}m_D$.
The last sum without $1/R$ is at most
$$
 \sum_C m_D\sum_{C'\sim C}\sqrt{(D,E)}
 \lesssim HU\sum_D m_D^2\lesssim HU(T+H^4)
 =\frac{T^2}H(1+H^2/U),
$$
by (2) and [the multiplicity estimate](diagonal-v20.md#1-parameters-and-coefficients).

For $Y_i^{\mathcal P}$ use the whole numerator grids, at most
$A$ lifts of each gap $p$ and $O(X/A)$ possible gaps. The same
argument gives
$$
 |Y_i^{\mathcal P}(p)|\ll\frac{U A^{3/4}}{R^2\sqrt{\omega_i}},
 \qquad
 D(Y^{\mathcal P})\ll\frac1R\sum_{C\sim C'}\frac{\sqrt A}{\omega_i}
 \lesssim \frac{T^2}{RH^2},
$$
since $\omega_i\gg H$ on the indicated pairs. This proves (1).

## 3. Recovering the lower bounds

Use the box of Harm3 with fixed sufficiently small $c$ and the test
equal to one on $[c,2c]^2$. Among any $\gg T$ of its blocks there
are $\gg T^2/H$ ordered pairs with the first diagonal equal and
minors different. In fact Cauchy over $O(H)$ first entries gives
this count before requiring different minors. The loss is at most
$\sum_D m_D^2\lesssim T+H^4=o(T^2/H)$.

Each such pair $(a,u;u,b),(a,x;x,b')$ has $\gg U$ permutation
tuples of weight one, using $(x,y),(u,y)$ for odd $cU<y<2cU$
and last diagonals $b',b$. All give $\nu(n_*)\gg1/N$.
The [per-tuple calculation of Harm4](harmonics-v22.md#3-extracting-the-permutation-contribution)
is uniform over subfamilies. Its total error is $o(Th)$ even when
summed absolutely. The restored terms are nonnegative and
$T^2U/(HN)=Th$. Hence summing the retained coefficients with their
original signs over these tuples and any further permutation tuples
gives real part $\gg Th$ before the factor $R^2$.

For $Y^{\mathcal P}$ take the entire family. The preceding calculation
gives
$$
 \operatorname{Re}\sum_i A^{1/4}\sqrt{\omega_i}\sum_p
 Y_i^{\mathcal P}(p)\gg R^2Th .
$$
The cost of the squared weights is $\lesssim T^2$ by
[(1) of the weighted reduction](shift-v22.md#1-weighted-reduction).
For $Z^{\mathcal P}$ take $\beta\ge2/3$. For any fixed $\epsilon>0$
retain the minors with $m_D\le R^\epsilon$ and all their blocks.
This removes at most $R^{-\epsilon}\sum m_D^2\lesssim TR^{-\epsilon}$
blocks since $H^4\ll T$. This step includes $\beta=2/3$, where
discarding every repeated minor might cost too much.
Let $\mathcal F$ contain the tuples $b$ with both minors retained
and $n_{DE}>0$. Then
$$
 \operatorname{Re}\sum_{b\in\mathcal F}a_b^{1/4}m_E
                  \sum_g Z_b^{\mathcal P}(g)\gg R^2Th,\qquad
 \sum_{b\in\mathcal F}\sqrt{a_b}m_E^2
 \lesssim R^{2\epsilon}\sum_{C\sim C'}\sqrt{(D,E)}
 \lesssim R^{2\epsilon}T^2/H .
$$
The inequality uses $n_{DE}\ge1$ on these minor pairs, together
with (2) and the divisor bound.

For either array let $w_i$ be the indicated outer weight, set to
zero on omitted indices. Each gap is in exactly $J$ windows and
there are $O(X)$ possible starts for each index. Cauchy gives
$$
 (R^2Th)^2\ll\left|\sum_i w_i\sum_t F_i(t)\right|^2
 \ll X\sum_i |w_i|^2\,B_J(F).
$$
Hence $B_J(Y^{\mathcal P})\gtrsim R^4h^2/X=R^{3-3\beta+o(1)}$,
and $B_J(Z^{\mathcal P})\gtrsim R^{-2\epsilon}R^4h^2H/X$.
Letting $\epsilon$ be arbitrarily small gives the claimed second
exponent. Use $B_J\le D$ and (1) to match the bounds. Finally
$2V_J/J=B_J-D/J$, and $D/J$ is smaller by a power for
$J\ge R^\eta$. This proves the theorem.

## 4. Which shift condition changes after subtraction?

For the prescribed length in [the weighted reduction](shift-v22.md#1-weighted-reduction),
and $4/7\le\beta<6/7$, (Gw) for $Y$ is **equivalent** to (Gw)
for $Y^\circ$, allowing different positive savings. Indeed put
$L=R^{9-10\beta}$. The bound on the weighted shift diagonal there gives
$D(Y)/J\lesssim L R^{-1/4000}$. Also
$$
 B_J(Y^{\mathcal P})\le D(Y^{\mathcal P})
 \lesssim R^{3-3\beta}=L R^{-(6-7\beta)} .
$$
Thus $D(Y^\circ)/J$ saves a power over $L$ too. For either array
(Gw) is equivalent to $B_J\ll L R^{-\delta}$ for some $\delta>0$.
Apply the triangle inequality for $B_J^{1/2}$ in both directions.
This does not assume cancellation in a mixed product.

For the length in [the original condition](gap-covariance-v21.md#1-one-condition)
the same argument works for $Z,Z^\circ$ when $4/7\le\beta<5/6$.
Indeed $D(Z)/J$ saves a power and (1) gives a saving
$5-6\beta-\max(0,1-3\beta/2)>0$ for the permutation array.
At and above $5/6$ the permutation array alone violates the
proposed nonzero-shift estimate in the stated example.
The [obstruction for the full array](obstruction-v22.md) requires
its own argument controlling what other terms can subtract.
No estimate here proves (G) or (Gw) for the remainder.

[ShiftRemoval](../../lean/GrossCrossings/Directional/ShiftRemoval.lean)
checks both directions of the finite transfer, using the common
window support and explicit diagonal bounds.
