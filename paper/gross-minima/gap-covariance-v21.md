# Short differences of the signed gap coefficients

This is a **sufficient condition** for a power saving in the
[distinct-minor sum (8)](diagonal-v20.md#6-what-remains).
The zero shift is bounded unconditionally. **Update.** The signed estimate (G)
at nonzero shifts [fails for a fixed test](obstruction-v22.md)
throughout $5/6\le\beta\le6/7$. The [weighted alternative](shift-v22.md)
remains open in the interior. The reduction includes proper denominators,
common factors and all block multiplicities.

## 1. One condition

Use a single interval, parity and test from that sum. Write
$$
 4/7\le\beta\le6/7,\quad h\asymp R^{-\beta},\quad
 H=Rh,\quad U=R\sqrt h,\quad B=U^2,\quad T=H^2U,\quad
 N=RB,\quad X=R/h,\quad \Delta=1/(8N).
$$
As in (8), take ordered tuples $b=(D,E,d,e)$ of occurring minors
$D\ne E$, $d\mid D$, $e\mid E$, $d,e>BH^\tau$. Write $a_b=(d,e)$
and let $m_E$ count the blocks of minor $E$. For unit numerators
$j\bmod d$, $j'\bmod e$ let $\xi$ be the lift of $j/d-j'/e$ in
$(-1/2,1/2]$ and $g=de\,\xi$. Define
$$
 Z_b(g)=\frac{R^2}{a_b^{1/4}m_E}
 \sum_{\substack{j,j'\ {\rm units}\\ de\,\xi=g\\0<|\xi|<\Delta}}
 A_D(j/d)\overline{A_E(j'/e)}
 \exp(2\pi i n_0\xi)(1-|\xi|/\Delta).
$$
Only the partner multiplicity is divided out. Both complex phases
remain inside the sum. Extend by zero on all other integers, including
$g=0$. In particular $0<|g|<de/(8N)\ll X$, and $a_b\mid g$ on the
support. The signed sum is exactly
$$
 \mathcal C_I=R^{-2}\sum_b a_b^{1/4}m_E\sum_{g\in\mathbb Z}Z_b(g).
$$

Choose a fixed $0<\varepsilon<2-2\beta$ and
$J=\lceil R^\varepsilon X/H^2\rceil\asymp R^{3\beta-1+\varepsilon}$.
For some $\delta>0$ it suffices to have the one-sided bound
$$
 \mathcal V_J=
 \operatorname{Re}\sum_b\sum_{r=1}^{J-1}(1-r/J)
 \sum_{g\in\mathbb Z} Z_b(g+r)\overline{Z_b(g)}
 \ \ll\ J R^{9-10\beta-\delta}.
 \tag{G}
$$
Both gaps $g,g'=g+r$ must lie in the actual support for the same
tuple, even when they have opposite signs. There is no wraparound.

| $\beta$ | Full gap scale $X$ | Shift length $J$ | Required upper bound on $\mathcal V_J/J$ |
|---|---|---|---|
| $4/7$ | $R^{11/7}$ | $R^{5/7+\varepsilon}$ | $O(R^{23/7-\delta})$ |
| $6/7$ | $R^{13/7}$ | $R^{11/7+\varepsilon}$ | $O(R^{3/7-\delta})$ |

The exponents interpolate throughout the displayed range. For
$\beta<6/7$ a uniform (G) gives a power saving in (9) of the same
reference. At $6/7$ the reduction concerns (8) alone. The original
equal-frequency term (7) no longer saves a power there.

## 2. Two unconditional bounds

Write $\lesssim$ for losses of $R^{o(1)}$. First,
$$
 \sum_b\sqrt{a_b}\,(m_D^2+m_E^2)\lesssim T^2. \tag{1}
$$
Indeed, fix $D$ and a divisor $a$ of $D$ with $a\mid E$.
Then $a\le|D-E|\ll B$. There are $O(B/a)$ possible $E$ by spacing,
since the zero difference is excluded. There are also
$\lesssim T/\sqrt a$ choices. To see this, fix the two diagonal
entries $v,w$ of a partner block in $O(H^2)$ ways. Its off-diagonal
entry $u=O(U)$ must satisfy $u^2\equiv vw\bmod a$.
For each odd $p^l\Vert a$ with $p^l\mid vw$ this gives one class
modulo $p^{\lceil l/2\rceil}$. Otherwise the valuation must be
$2i<l$, and division by $p^{2i}$ gives at most two classes for $u$
modulo $p^{l-i}$ by lifting the unit roots. Thus there are at most
$2^{\omega(a)}$ classes modulo a common modulus at least $\sqrt a$.
The count per pair $v,w$ is $\lesssim 1+U/\sqrt a\ll U/\sqrt a$.
All minors are odd, and this argument counts even the imprimitive
blocks for an upper bound.

Sum over $a\mid D$, allowing a divisor loss for $d,e$. For fixed
$D$ the sum of $\sqrt{a_b}$ is $\lesssim\min(B,T)$.
Use the [multiplicity estimate (1)](diagonal-v20.md#1-parameters-and-coefficients)
$\sum_D m_D^2\lesssim T+H^4$ and $BH^4=T^2$, then exchange $D,E$.
This proves (1).

Second, the shift diagonal satisfies
$$
 \mathcal D_0=\sum_b\sum_g |Z_b(g)|^2\lesssim R^2h^2 T^2. \tag{2}
$$
For fixed $g$, the map $(j,j')\mapsto ej-dj'\bmod de$ has fibres of
size at most $a_b$, since its image before the unit restrictions is
the subgroup of multiples of $a_b$. Across the whole gap support for
fixed $b$, each numerator on either side occurs in at most one pair.
Indeed $2\Delta<1/e,1/d$ for large $R$, since $N/R^2=H\to\infty$.
The [single-block fourth moment (2)](dual-energy-v21.md#2-the-fourth-moment-at-every-high-denominator)
and the triangle inequality give
$$
 \sum_{j\bmod d}^*|A_D(j/d)|^4\lesssim m_D^4 h^2/D.
$$
Here the index saving $1/(D/d)$ in that moment is used. Cauchy
within each fibre and then over the matched pairs gives
$$
 \sum_g|Z_b(g)|^2
 \lesssim \frac{R^4\sqrt{a_b}}{m_E^2}
 \frac{m_D^2m_E^2 h^2}{\sqrt{DE}}
 \ll R^2 h^2 \sqrt{a_b}\,m_D^2.
$$
Sum using (1). The fourth root in the definition of $Z_b$ splits
the fibre cost evenly between (1) and (2).

## 3. Subtracting the shift diagonal

The exact moving sum identity is
$$
 J^{-1}\sum_b\sum_{s\in\mathbb Z}
 \left|\sum_{i=1}^J Z_b(s+i)\right|^2
 =\mathcal D_0+2\mathcal V_J .
$$
For each tuple there are $O(X)$ possible starts since $J\ll X$.
Each gap occurs in exactly $J$ windows. Cauchy over starts and
then over tuples using (1) yields
$$
 |\mathcal C_I|^2
 \lesssim \frac{T^2}{R^4}\frac XJ(\mathcal D_0+2\mathcal V_J).
$$
After division by $(Th)^4$ the first term costs
$\lesssim X/(JH^2)\ll R^{-\varepsilon}$ by (2).
For the second use $R^4T^2h^4/X\asymp R^{9-10\beta}$.
Hence (G) gives $|\mathcal C_I|/(Th)^2\lesssim
R^{-\min(\varepsilon,\delta)/2}$.

The [short-window partner counts](short-partners-v21.md) center
an integer multiplicity about its circle mean on one grid.
Here the subtracted quantity is the exact zero shift of a complex
moving sum. Concentration of the integer count alone gives no
estimate for (G). The condition asks for cancellation after grouping
by a fixed pair of denominators and may be stronger than needed for
the original one-sided bound.
