# Sharpness after subtracting the divisor term

This note uses the estimates in [A divisor term in the critical
Frobenius moment](frobenius-remainder.md), referred to below as (R).
Keep its positive-coefficient normalization $Z$, its ordered sample
at fixed largest coordinate $q$, and its notation

$$
 c_n=\frac{n+1}{2\zeta(n)},\qquad D=\log(e\log(3q)),\qquad
 \nu_q(k)=\frac{q^n}{J_n(q)}\,\frac{\varphi(q/k)}q\,
             \frac{J_{n-1}(k)}{k^{n-1}}\quad(k\mid q).
$$

**Corollary.** Fix $n\ge4$, so there are at least five generators.
Set $r=n-1$ and

$$
 E_n(q)=\mathbf E_q Z^n-(n-1)c_n\log q-
                  \sum_{k\mid q}\nu_q(k)(\log k)^r .
$$

Then $|E_n(q)|\ll_n D^{n-2}$ for all $q\ge2$, and
$E_n(q)\gg_n D^{n-2}$ as $M\to\infty$ along either
$q=(M^2)!$ or the squarefree sequence $q=\prod_{p\le M^2}p$.
Thus the uniform error in (R), equation (1), has the optimal order
even after removing both displayed terms.

## Proof

Let $\mathcal E$ consist of tuples for which $q$ and all but one of
the variable entries have a common divisor at least $q^{2/3}$.
On its complement one needs only a lower bound. In (R), integrate
equation (6) over $1\le L\le q^{1-1/n}$ with measure $n\,dL/L$.
The integrated error is $O_n(D)$ and the overlap with $\mathcal E$
costs $O_n(1)$ by the first estimate of Section 3 there. Every omitted
contribution is nonnegative. In particular

$$
 \mathbf E_q[Z^n\mathbf1_{\mathcal E^c}]
 \ge (n-1)c_n\log q-O_n(D).
$$

For the exceptional part, retain one more term in the harmonic sum
from Section 1 of (R). Write $u=\log k$, $H_m=\sum_{j=1}^m1/j$ and
$\gamma=\lim_m(H_m-\log m)>0$. Indeed comparison with integrals gives
$\gamma\ge1-\log 2$ and $0\le H_m-\log m-\gamma\le 1/m$.
For $d\mid k$ this yields

$$
 H_{k/d}^{\,r}=u^r+r(\gamma-\log d)u^{r-1}
 +O_r\!\left((1+u)^{r-2}(1+\log d)^2+(1+u)^{r-1}d/k\right).
$$

Sum against $\mu(d)/d^r$. Both errors together contribute
$O_r((1+u)^{r-2})$ since $r\ge3$,
$\sum_{d\ge1}(1+\log d)^2/d^r<\infty$ and
$\sum_{d\ge1}d^{1-r}<\infty$. Differentiating the finite product
$\prod_{p\mid k}(1-p^{-s})$ at $s=r$ gives

$$
 X_r(k)=\frac{J_r(k)}{k^r}
 \left[u^r+r\left(\gamma+\sum_{p\mid k}\frac{\log p}{p^r-1}\right)u^{r-1}\right]
 +O_r((1+u)^{r-2}).
$$

In (R), equation (4), the replacement of the power sum costs
$O_n(1)$. The parenthesis containing $\gamma$ is bounded uniformly in
$k$ by convergence of $\sum_{j\ge2}\log j/(j^r-1)$. Thus the
extension from $k\le q^{1/3}$ to all divisors still costs $O_n(1)$
by the exponential estimate (R), equation (2). That same estimate
bounds the sum of the new errors by $O_n(D^{r-2})$. Combining both
parts of the sample and using $r-2\ge1$ gives the one-sided refinement

$$
 E_n(q)\ge r\gamma\sum_{k\mid q}\nu_q(k)(\log k)^{r-1}
           -O_n(D^{r-2}).
$$

On either sequence the interval $[M^{3/2},M^2]$ carries a positive
amount of $\nu_q$ mass uniformly in $M$. Indeed every squarefree
integer there divides both moduli. Their reciprocal sum is
$\gg\log M$, and each has weight
$\nu_q(k)\gg_n \varphi(q)/(qk)\gg1/(k\log M)$ by the
[squarefree construction](frobenius-tail.md). Since $D\ll\log M$
and $D\to\infty$, the lower bound follows. The upper bound is (R),
equation (1).

This proves sharpness in order only. Other contributions of that
order may remain. For $n=3$ the $O_n(D)$ loss on the complement
has the same size as the predicted gain, so this argument gives
no sharpness assertion in that dimension.
