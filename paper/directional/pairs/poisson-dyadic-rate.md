# The jump coefficient varies with the band

We keep the [planar experiment, notation and paper inputs A–C](poisson-dyadic-tail.md).
In particular $w=2^{r-1}$ and $w/(m\log m)\to d_*$. The order used for
the estimate of mixed tuples is always this integer $r$.

## 1. A neighborhood with a variable coefficient

Put
$$
 f(d)=(1+d)\log(1+d)-d\log d,\qquad
 a(d)=d\log(1+1/d),\qquad \theta=a(d_*).
$$
The integral $a(d)=\int_0^1 d/(d+t)\,dt$ increases strictly from
zero to one. For $0<\alpha<1$ let $a(d_\alpha)=\alpha$, and set
$$
 I(\alpha)=f(d_*)-f(d_\alpha)+\alpha\log(d_\alpha/d_*).
$$
This is nonnegative and vanishes only at $\theta$. Indeed
$v\mapsto f(e^v)$ has strictly increasing derivative $a(e^v)$.
In particular $I$ is continuous at $\theta$.

**Corollary.** There exists an open interval $U$ about $\theta$
such that, for $k/m\to\alpha\in U$ and $2^{k-1}<n\le2^k$,
$$
 \Pr(Y_x\ge n)\sim x^2(n/2^k)^{-3} L_k,\qquad
 \frac{\Pr(Y_x\ge 2^k+1)}{\Pr(Y_x\ge 2^k)}
 \sim \frac{4}{d_\alpha m\log m}
 \sim \frac{d_*}{d_\alpha}\,8\,2^{-r}.
$$
For each such sequence the errors are uniform in $n,x$, the shift laws
and the shape cutoff. The statements on the conditional shape, the atom at $2^k$ and
the finite expansion in (3)–(4) of the linked proof continue to hold.
In particular, with $K=\prod_{i\le m}p_i$,
$$
 \log\Pr(Y_x\ge n)=-rk\log2-mI(\alpha)+o(m),\qquad
 \Pr(Y_x\ge n)=K^{-\alpha+o(1)}.
$$
Keeping $rk$ exact in the first display avoids an $o(m\log m)$ rounding
or drift error. The proof gives no numerical width for $U$.

**Proof.** For $v>0$ write $P(v), q_j(v), A(v), V(v)$ for the
normalizer, the tilted masses, their mean and their variance. Use
$v=v_m$ uniquely determined by $A(v)=k$. The same prime sums as in
[§2](poisson-dyadic-tail.md#2-the-free-sign-scale-and-a-local-limit-estimate)
at each fixed $v=d m\log m$ give the limits $f(d)$ for
$m^{-1}\log P(v)$ and $a(d)$ for $m^{-1}A(v)$. Bracketing the solution
between $(d_\alpha\pm\epsilon)m\log m$ for arbitrarily small fixed
$\epsilon>0$ gives $v/(m\log m)\to d_\alpha$. Thus
$V(v)/m\to\int_0^1 td_\alpha/(t+d_\alpha)^2\,dt>0$ and
$m^{-1}\log P(v)\to f(d_\alpha)$.

The elementary argument below, or Fourier inversion at $v$, gives
$q_k(v)\asymp m^{-1/2}$, $\sup_j q_j(v)\ll m^{-1/2}$ and
$q_{k+1}(v)/q_k(v)\to1$. Hence
$$
 \frac{1}{m}\log q_k(w)
 =\frac1m\log q_k(v)+\frac{k}{m}\log(w/v)
       +\frac1m\log\frac{P(v)}{P(w)}\to -I(\alpha),
 \qquad \frac{b_{k+d}}{b_k}\ll v^{-d}.
$$
The last estimate holds for every $-k\le d\le m-k$.
At $d=1$ the ratio is asymptotic to $1/v$.

To specify the slack in the proof, first choose a closed interval
$[a_0,a_1]\subset(0,1)$ with $\theta$ in its interior. Choose
$\delta<\min(a_0,1-a_1)/4$, then $\varepsilon,\lambda$ as in
[§§4–5](poisson-dyadic-tail.md#4-two-external-rows-cannot-often-pass-together),
with $a_0$ in place of $\theta$ in the upper bound on $4\varepsilon$
and $1-a_1$ in place of $1-\theta$ in the bound on $\lambda$.
Fix a positive exponent $c_\varepsilon$ supplied by input B.
Take $U$ inside $(a_0,a_1)$ so that
$$
 I(\alpha)<\tfrac12\min(a_0\log2,c_\varepsilon)
 \qquad(\alpha\in U).
$$
This is possible after fixing the exponents, by continuity. The two
global errors relative to $L_k$ are bounded respectively by
$\exp(m[I(\alpha)-\alpha\log2+o(1)])$ and
$\exp(m[I(\alpha)-c_\varepsilon+o(1)])$.
Every local comparison in §§4–6 uses only ratios $b_{k+d}/b_k$,
so its geometric sums use $v$ in place of $w$. Both are of order
$m\log m$. The exact finite coefficients can still be written with
$w$, since $(4/w)^d q_{k+d}(w)/q_k(w)=4^d b_{k+d}/b_k$.
This proves the expansion. Its leading term and the adjacent ratio
give the stated laws. Finally $\log T=o(m)$ and
$\log K\sim m\log m$ give the logarithmic formulas. The coefficient
calculation holds throughout $0<\alpha<1$. Outside $U$ the global
errors in the probability calculation have not been controlled.

## 2. An elementary substitute for the local limit input

Here only positivity of the entries $p_i$ matters. At a tilted
**integer mean** $A(v)=k$, write $\sigma^2=V(v)$, assume
$\sigma\ge4000$, and put $l=\lfloor\sigma\rfloor$. Then
$l\le\sigma\le1.01l$. The mass $q_j(v)$ is log concave without internal
zeros. This follows by convolving one Bernoulli law at a time,
preserving the cross inequalities $q_i q_{j+1}\le q_{i+1}q_j$ for
$i\le j$. The [finite proof](../../../lean/GrossCrossings/Directional/SignFiberDyadicLocal.lean)
allows endpoints of zero mass.

Make two changes of weight $v\mapsto e^t v$, $t=\pm40/\sigma$.
The [coordinate estimates](../../../lean/GrossCrossings/Directional/SignFiberRetilt.lean)
give variance at most $2\sigma^2$ and mean within $\sigma$ of
$k\pm40\sigma$. By Chebyshev the respective blocks of integers
$$
 [k-45l,k-35l),\qquad [k+35l,k+45l)
$$
each have mass at least $1/2$ under their respective changed laws.
The first starts at a nonnegative index since $\sigma^2\le k$.
On either block Jensen's inequality gives
$$
 \frac{q_j(v)}{q_j(e^t v)}
 =e^{-tj}\frac{P(e^t v)}{P(v)}
 \ge e^{-t(j-k)}\ge e^{-1800}
$$
on the support. Thus both blocks have mass at least
$c=e^{-1800}/2$ under the original tilted law.
See [the change of measure](../../../lean/GrossCrossings/Directional/SignFiberDyadicJensen.lean)
and [the block construction](../../../lean/GrossCrossings/Directional/SignFiberDyadicBlocks.lean).

Writing $N=10l$, log concavity gives
$$
 c/N\le q_k(v),\qquad \sup_j q_j(v)\le 1/(Nc),\qquad
 |q_{k+1}(v)/q_k(v)-1|\le 1/(Nc^2).
$$
For the lower bound take a point of mass at least $c/N$ in each block.
For the upper bound choose, for any $j$, the opposite block at distance
at least $2N$. Moving $j$ and any block index towards each other by
the same number $i<N$ of steps cannot decrease the product of the two
masses. Summing over the
block and then over the distinct $N$ translates of $j$ gives the bound.
For the last inequality, if the ratio exceeds one, sum the increments
on the left block. If it is below one, sum the decrements on the right.
The cross inequalities bound the absolute telescoping change below by
$c$ times the deviation of the ratio from one, and above by the largest
mass. These bounds suffice for §1 even though their constants are very
conservative. They make no estimate of the pointwise normal approximation.
