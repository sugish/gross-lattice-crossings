# A prime example near the fourth-term limit

The [upper-curve family](unequal-third.md#3-attaining-the-curve)
has another certified input beyond $r=7$. For $r=63703$ we get

$$
\begin{aligned}
p=P(r)&=954826688505303252704235050969287440803,\\
h_X=L(r)&=289588565299245428839312620311
  <ke=289588565299245644264443086332 .
\end{aligned}
$$

The first primitive excess has counts $(2,0)$. This proves
$U(p)\ge h_X$. **We have not proved $U(p)=h_X$ at this finite input.**
The classification for sufficiently large primes supplies no explicit
cutoff here.

Put $x=(48p/169)^{1/8}$ and $E_0=13x^6/3-h_X=Cp^{3/4}-h_X$.
Each displayed decimal is rounded down with error less than $10^{-14}$.

| Statistic for this pair | Certified lower endpoint | Limit along the curve |
|---|---:|---:|
| $3E_0/x^4$ | 1.00008633833838 | $1$ |
| $(E_0-x^4/3)/x^3$ | 1.83333705665929 | $11/6$ |
| $(E_0-x^4/3-11x^3/6)/x^2$ | 0.23718703373677 | $37/156$ |

Run [the checker](check_small_fourth_example.py) beside
[its shared helpers](check_unequal_parity.py).

~~~sh
python -B -O check_small_fourth_example.py
~~~

Trial division proves $r$ prime. Four successive Pocklington steps
certify $p$. At each $n$, every prime divisor of $n$ sees the order of
$2$ divisible by the product of the listed distinct primes dividing
$n-1$. This product exceeds $\sqrt n$. The decimal bounds use an
integer eighth root at scale $10^{52}$ and rational interval arithmetic.

For the two [completions](unequal-third.md#3-attaining-the-curve)
the checker verifies both labels and the determinant identities.
The minima are $e=d-8$ in $Y$ by $0<2u<e<d$, and $d$ in $X$
since $4kp/d>d$ in its plane and its first exterior norm is $L>d$.
Indeed, heights of absolute value at least two cost at least $4p/k>L$.
At height one the second coordinate zero is forced for the minimum,
since any other choice adds at least $4p/d>d/4$ before rounding the
first coordinate. The unique nearest first coordinate is $(r+5)/4$.
Negation gives the only other exterior vector at $L$.

Below $L<ke$, the plane map $(a,b)\mapsto(a,rb)$ preserves
primitivity. Failure would force $r\mid a$ and hence norm at least
$r^2e$. At $L<p$ all vectors of $Y$ are still in its plane.
The checker counts both plane shells by solving
$(da+tb)^2+\det(J)b^2=dL$ with $t=J_{12}$ for each plane Gram
matrix $J$. Only $|b|\le1$ in $X$ and $|b|\le73557$ in $Y$ are
needed, and neither plane contributes a primitive vector.
