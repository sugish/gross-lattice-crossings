# Why the first obstruction occurs at the cube

For an odd prime $p$, an integer $A\ge0$, and **every rank $k\ge Q=p^A$**, the full coefficient system of [v48](lens-axial-v48.md#2-integral-lifting-and-separate-power-equations) fails to have a solution exactly when
$$
 A\ge3\quad\text{and}\quad Q\le k\le 2Q-p^{A-1}-p+1 .
$$
This is [LensSquare55.obstruction_iff](../lean/GrossCrossings/Directional/LensSquareFull55.lean). The interval is nonempty whenever $A\ge3$, since $Q-p^{A-1}-p+1=(p-1)(p^{A-1}-1)$. For example, at $p=5$ every rank from $25$ passes for $Q=25$, while ranks $125$ through $221$ fail for $Q=125$.

The result classifies the equations. Solvability gives no construction of a section or an axial map. The relative Euler argument connecting sections to the equations remains a paper proof.

## The three initial exponents

[The stopping-point argument](lens-stop-v53.md) handles $A\ge3$ and shows how to advance any solution from rank $k$ to $k+1$. Thus it suffices for $A\le2$ to solve at $k=Q$. This smaller assertion in Lean holds for every prime, including $2$.

Write $w=p-1$. At this rank the stored coefficients $h_i$ correspond to the ordinary coefficients $(-1)^i h_i$ of $x^{Q-1-i}y^i$. The integral requirement on the two lists is
$$
 p(g_i-f_{i+1})=(-1)^i\binom Q{i+1}\qquad(0\le i<Q-1).
$$
At $Q=1$ all tests are empty. At $Q=p$ take $f=0$ and $g_i=(-1)^i\binom p{i+1}/p$ on the required range. The only positive power row has index $a=1,i=0$. Both Cartan summands contain $\binom01$ and the other side has the factor $\binom p1$. This proves [the prime case](../lean/GrossCrossings/Directional/LensAdvancePrime54.lean).

## An integral solution at the square

Set $Q=p^2$ and define
$$
 d_n=(-1)^{n-1}\binom{Q}{n}/p\quad(1\le n<Q),\qquad d_n=0\quad\text{otherwise}.
$$
All interior binomial coefficients are multiples of $p$ by Frobenius. For $p\nmid n$, the identity $n\binom Qn=Q\binom{Q-1}{n-1}$ gives [the extra factor of $p$](../lean/GrossCrossings/Directional/LensSquareDiv55.lean), so $d_n\equiv0\bmod p$.

[Start $f_0,\ldots,f_{w-1}$ at zero](../lean/GrossCrossings/Directional/LensSquareData55.lean) and set
$$
 f_{n+w}=f_n+d_n,\qquad g_i=f_{i+p}.
$$
Then $g_i-f_{i+1}=d_{i+1}$, as required over the integers. For either list $h$, we have $h_{n+w}\equiv h_n\bmod p$ whenever $p\nmid n$. Thus if $r=i\bmod p$, then $h_{i+wj}\equiv h_i$ for $0\le j\le r$, since each step decreases the residue by one.

## All positive power rows

Fix $a\ge1$ and $i+wa\le Q-1$. The right side vanishes modulo $p$ because $a<Q$ and $p\mid\binom Qa$. The left side is the sum over $0\le j\le a$ of $h_{i+wj}$ times
$$
 B_j=\binom{Q-1-i-wj}{j}\binom{i+wj}{a-j}.
$$

* **For $a<p$**, the first factor is $(-1)^j\binom rj$ modulo $p$ by reducing its numerator factors modulo $p$ and using the invertibility of $j!$. For $j\le r$ the second factor reduces to $\binom{r-j}{a-j}$. Hence [the product](../lean/GrossCrossings/Directional/LensSquareProduct55.lean) is $(-1)^j\binom ra\binom aj$ for every $j$. If $a>r$ all terms vanish. Otherwise the list is constant modulo $p$ across these indices, and the sum vanishes by $(1-1)^a=0$.
* **For $a\ge p$**, the range forces $i<p$. At $j=0$ the second factor is zero, and for $j\ge p$ the first upper index is below $p$. For $0<j<p$ the first factor vanishes modulo $p$ if $j>i$. If $j\le i$, then $i>0$ forces $a=p$. The units digit of $i+wj$ is $i-j<p-j$, so [Lucas' theorem kills the second factor](../lean/GrossCrossings/Directional/LensSquareHigh55.lean).

Both lists therefore satisfy every row. This proves the square case and finishes the classification by advancement.

The multiplier $\binom Qa$ matters. At $p=3$, $Q=k=9$, the first list gives $(f_3,f_4,f_5)=(3,-12,31)$. At $a=1,i=3$, after removing the common sign, the left side is $102$ and the right side is $9(3-2(-12)+31)=9\cdot58$. They agree modulo $3$ although $58\not\equiv0$. Thus the stronger separate vanishing used for the large-exponent construction in v53 is unnecessary here.

## Reproduction

From the repository root, run with Python 3.10 or later and assertions enabled.

```sh
python paper/lens-square-check-v55.py
python paper/lens-cartan-rank-v54.py
```

The [square check](lens-square-check-v55.py) tests 16 integral lifts and 15,912 power coefficients. In 14,889 of these coefficients the right sum is nonzero before multiplication by $\binom Qa$ modulo $p$. The independent [matrix check](lens-cartan-rank-v54.py) uses ordinary monomial coefficients and solves the full equations without the proposed lists. At $p=3,5,7$ it finds all 98 cases with $A=1,2$ and $Q\le k<2Q$ consistent. It also checks 98 cases at $A=3$ near and above the threshold.
