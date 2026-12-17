# Keeping the rounding frequencies together in the conductor estimate

Use the notation of [the short-interval average](strip-character-shift.md).
In particular $H=P^{0.249875}$, $T=P^{0.250125}$, $X=U/T$, $Y=V/T$,
$UV=P$, $XY=H^2$ and $c_r\asymp P^{-0.000125}$.
Let $P^{0.3754}\le U\le\sqrt{2P}$, and write $U=P^a$.
For a fixed row, $g=\operatorname{cond}(\chi^2)$ is odd and
$(r,g)=1$, since $g\mid q$.

**Proposition.** In the [balanced sum](strip-balanced-characters.md#1-a-projection-identity)
with coefficients bounded by $P^{o(1)}$, one may remove the characters
with
$$
  P^{0.3745}<g\le
       P^{\min(0.37475,\ 0.3746875+(0.5-a)/2)-\epsilon}
$$
at a cost $O_\epsilon(P^{1-\delta})$ for some $\delta>0$, for every
fixed $\epsilon>0$. Subsets of these characters and scalars of modulus
at most one can be chosen independently in each row.

For $U\le P^{0.499875}$ the cutoff is $P^{0.37475-\epsilon}$.
For $U\asymp\sqrt P$ this recovers the previous exponent.
This does not control the entire remaining projection.

## 1. The collision count with weights

Use the same completion and the same pairs of boxes as in
[Section 2 of the interval average](strip-character-shift.md#2-completing-the-input-at-its-true-conductor).
Fix the row, the conductor, the quadratic twist, an inclusion-exclusion
divisor $d$ with $dg\mid q$, a part using each $u$ interval $I$ at
most once and a frequency of the smooth box expansion.
**Do not** take absolute values over the rounding frequencies before
forming the second moment. Write
$$
 C_r(dm)=\sum_{j=0}^{r-1}z_j e(jm/r).
$$
By the geometric sum for the interval of allowed residues, and
Parseval on the cyclic group,
$$
 \sum_j |z_j|\ll\log r,\qquad \sum_j |z_j|^2=c_r.
$$
Here multiplication by $2d$ permutes the residues since $r$ is odd
and $(d,r)=1$.

On the dyadic shell with index $k\ge0$ in the completed sum put
$L=2^{k+1}dg/H$. The normalized coefficient of $\rho^2(t)$, after
factoring out $1/(d\sqrt g)$, the smooth box frequency decay, the
shell decay $2^{-4k}$ and the common Gauss phase, has absolute
value bounded up to a constant by
$$
 w(t)=\sum_{j=0}^{r-1}|z_j|\,\mathbf1_{|t-gj/r|\le L/2}.
$$
The bound works simultaneously on all the boxes. In particular
$\sum_t w(t)\ll P^{o(1)}L$. We claim
$$
 \sum_{\substack{t,t'\in\mathbb Z\\(tt',g)=1}}
 w(t)w(t') (g,t^2-t'^2)
 \ll P^{o(1)}\big(r L^2+g c_r L\big).                      \tag{1}
$$

To prove this, for $m\mid g$ put
$w_m(x)=\sum_{t\equiv x\bmod m}w(t)$. On units the condition
$t'^2\equiv t^2\bmod m$ splits into $t'\equiv\lambda t\bmod m$
over at most $2^{\omega(m)}$ square roots of one. By Cauchy
each such term costs at most $\sum_{x\bmod m} w_m(x)^2$.
If $m>rL$ the centres $gj/r$ on the circle of length $m$ are
a permutation of the grid $mj/r$ since $(g/m,r)=1$.
Their intervals are disjoint on that circle and each projects
injectively. Hence $\sum_x w_m(x)^2\ll L\sum_j |z_j|^2=c_r L$
up to a constant. If $m\le rL$, simply use
$\sup_x w_m(x)\ll P^{o(1)}(1+L/m)$ and the total mass bound.
Multiplying by $m$ costs $O(P^{o(1)}r L^2)$ in this second range.
Now majorize the gcd by the sum of its divisors and sum over
$m\mid g$ to obtain (1).

## 2. The resulting exponents

In the proof of [the original mean square (1)](strip-character-shift.md#1-a-mean-square-over-the-positions-of-the-short-intervals)
each pair $t,t'$ costs $O(U(X+(g,t^2-t'^2))/g)$ over all $I$.
Thus the bound after division by $TX^2$ and the factor $d^2$ is
$$
 \frac{P^{o(1)}}{d^2}
  \left(\frac{L^2}{g}+\frac{rL^2}{gX}+\frac{c_r L}{X}\right)
 \ll 2^{2k}P^{o(1)}
  \left(\frac g{H^2}+\frac{c_r g}{HX}\right).
$$
We used $g\le U$, $d\ge1$ and $X\ge P^{0.125275}\gg r$.
The Gauss phase removed before applying orthogonality only depends
on the character for this fixed $g$. In particular the same phase
works for every rounding frequency. The separated factor sums
also have the same frequencies for all $j$. The shell and smooth
frequency sums converge as in the original estimate.

Cauchy with the $v$ side and normalization by the row mass now give
a relative bound
$$
 \frac{P^{o(1)}}{c_r}
    \left[\left(\frac g{H^2}+\frac{c_r g}{HX}\right)
                    \left(1+\frac gY\right)\right]^{1/2}.
$$
For $g=P^b$, the four exponents after squaring, including
$c_r^{-2}$, are
$$
 b-0.4995,\quad b-a+0.000375,\quad
 2b+a-1.249375,\quad 2b-0.7495.
$$
They are all negative by a fixed margin in the stated range.
For the second one use $a\ge0.3754$ and $b\le0.37475$.
Summing over the rows proves the result. The last exponent
accounts for the new threshold. The third limits the gain
as the two factors approach equal length.
