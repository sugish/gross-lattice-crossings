# A reversal with the number of denominations

Use the [tail variational problem](frobenius-variational.md) with
$n+1$ denominations, $n\ge3$, and write $r=n-2$. Let
$\delta=\int_0^1(1-w(t))\,dt$ be the missing mass of prime divisors.
We optimize $\mathcal M(w)=\max_{b\ge0}\mathbb E K_b(X_w)$ at
**fixed** $\delta$. Write $D=X_1$ and
$B_n=\mathcal M(1)$ for the full-density value.

**Theorem.** Fix $n$ first. For all sufficiently small positive
$\delta$ (which may depend on $n$), the unique maximizing and
minimizing densities, up to null sets, equal one except on a single
interval of length $\delta$ where they vanish.

| Denominations | Gap maximizing the tail | Gap minimizing the tail |
|---|---|---|
| $4$ | Right end | Interior |
| $5$ | Left end | Interior |
| $6$ or more | Left end | Right end |

The left and right intervals are $(0,\delta)$ and $(1-\delta,1)$.
An interior interval shrinks to the unique interior maximum of
the first variation below. The right-end value is exactly
$(1-\delta)^r B_n$ by homogeneity.

The first row is [the four-denomination theorem](frobenius-stability.md).
For $n\ge4$ this proves strict local optimality of full density.
The [high-dimensional theorem](frobenius-global.md) proves global
optimality for all sufficiently large $n$ and treats any fixed
shortage below one in that limit. Global optimality at every
intermediate dimension remains open here.
All rows describe limiting prime profiles. Their interpretation
for squarefree moduli follows from
[the realization theorem](frobenius-variational.md#all-limits).

## 1. The full-density scale

Let $m=n-1$ and $H_m$ be the density of a sum of $m$ independent
uniform variables on $[0,1]$. For $x>0$,

$$
 K_b(x)=x^r H_m(nb/x-1),\qquad
 \Phi(b)=\mathbb E K_b(D).
$$

For the rest of the proof $n\ge4$. The derivative $H_m'$ is positive
on $(0,m/2)$ and negative on $(m/2,m)$, by symmetry and induction
from the triangular density using
$H_m'(u)=H_{m-1}(u)-H_{m-1}(u-1)$.
Write $c=e^{-\gamma}$ and $c\rho$ for the Dickman density. Thus

$$
 \Phi'(b)=c b^r\int_1^n A(y)\rho(by)\,dy,\qquad
 A(y)= n y^{r-1} H_m'(n/y-1).
$$

Here $A$ changes sign exactly once, from negative to positive at
$2n/(n+1)$. By [the log-derivative argument](frobenius-cutoff.md#5-the-unique-scale),
$\rho(b_2 y)/\rho(b_1 y)$ is nonincreasing for $b_2>b_1>0$,
strictly once $b_2y>1$. At any zero of $\Phi'$ we have $nb>1$,
since $\Phi(b)$ is a positive multiple of $b^{r+1}$ up to $1/n$.
The ratio therefore strictly decreases the weighted integral
from zero when $b$ increases, by comparing the two sides of the
sign change. Since $\Phi$ attains a positive maximum, it has a
unique maximizer $b_n$. Moreover $\Phi''(b_n)<0$ by the same
comparison, now multiplying the integrand at its zero by
$y\rho'(b_n y)/\rho(b_n y)$, nonincreasing and strictly decreasing
after $b_n y=1$. Differentiation here uses bounded one-sided
derivatives on compact positive intervals.

## 2. Which end is cheaper to omit?

Put $b=b_n$, $g(t)=\mathbb E K_b(D+t)$ and
$\psi(t)=(g(t)-g(0))/t$ with $\psi(0)=g'(0)$. By homogeneity and
the Poisson identity in [§5 of the variational note](frobenius-variational.md),

$$
 \psi(1)=\int_0^1 g'(t)\,dt=\mathbb E[D K_b'(D)]=r B_n .
$$

We prove the following bounds in §4.

| $n$ | Scale | Derivative tests |
|---|---|---|
| $4$ | $1<b_n<2$ | $g'(0)<r B_n$, $g'(1)<r B_n$ |
| $5$ through $10$ | $1<b_n<2$ | $g'(1)>r B_n$ |
| $n\ge11$ | $b_n>2$ | No further test needed |

Since $b>1$, integration by parts for $0\le t\le1$ gives

$$
 g'(t)=c\int_1^\infty K_b(x+t)\frac{\rho(x-1)}x\,dx>0,\qquad
 g''(t)/c=-K_b(1+t)+\int_1^\infty K_b(x+t)\rho''(x)\,dx.
$$

Here $\rho''$ denotes the ordinary almost-everywhere derivative on
$(1,\infty)$, strictly positive since $\rho'(x)=-\rho(x-1)/x$.
The boundary term accounts for the jump of $\rho'$ at 1.
Thus $g''(t)>0$ when $1+t\le b$. Thereafter
$g''(t)/K_b(1+t)$ is strictly decreasing. Indeed $K_b$ is
log-concave on its support by the convex slice description in
[the variational proof](frobenius-variational.md), so
$K_b(x+t)/K_b(1+t)$ is nonincreasing for every $x>1$.
Between any two such shifts a positive-length piece at the upper
support endpoint is lost, giving strictness after integration.

Consequently $N(t)=t g'(t)-g(t)+g(0)$ starts at zero, increases,
and can only change to decreasing once since $N'=t g''$.
Also $N(1)=g'(1)-r B_n$. For $n\ge5$ this gives
$\psi'(t)>0$ on $[0,1]$, using $N=t^2\psi'$ and
$\psi'(0)=g''(0)/2$. For $n=4$ there is exactly one interior
maximum, with $\psi''<0$ there, and the endpoint comparison gives
the unique minimum at zero.

## 3. Persistence for a small shortage

We record why the [four-denomination proof, §§3–6](frobenius-stability.md)
applies here. As $\delta\to0$ all maximizing scales converge uniformly
to $b_n$ by compactness and the uniform tail estimates in the
variational note. For $b$ near $b_n$ the truncated-power formula
for $K_b$ has exponent $r\ge2$. Its first derivatives in $b$ and $x$
are locally Lipschitz. Each pure second derivative is piecewise
polynomial of uniformly bounded variation on the common bounded
support, with possible jumps when $r=2$. Thus the $O(\delta)$
CDF bound (4) of the stability proof controls its expected value
to $O_n(\delta)$ by integration by parts. All breakpoints of
$x\mapsto K_b(x+t)$ stay away from zero for $0\le t\le1$,
since $b_n>1$. The only possible atom is at zero. Dominated
convergence gives continuous second derivatives after averaging.

It follows that $\Phi_w''$ stays strictly negative near $b_n$, so
the maximizing scale is unique. At this scale let $g_w,\psi_w$
denote the perturbed functions of §2. As $\delta\to0$, $g_w,g_w',g_w''$
converge uniformly to their full-density versions. Hence
$\psi_w,\psi_w'$ do too, by
$\psi_w'(t)=\int_0^1 u g_w''(ut)\,du$. Away from zero the second
derivative of $\psi_w$ also converges uniformly.

The first variation at the maximizing scale is (9) of the stability
proof. The same truncation argument works because the test functions
are uniformly Lipschitz on this compact scale interval. A maximizing
profile must omit the lowest part of $\psi_w$ of length $\delta$,
and a minimizing one must omit its highest part. The strict endpoint
slopes and the negative curvature at the sole interior maximum ensure
exactly the intervals in the table. In the interior case uniqueness
of the interval position follows from (10)–(11) of that proof.
Specifically $g_{1,b}$ is uniformly bounded with Lipschitz first
derivative, so the error in the signed Poisson expansion has
Lipschitz derivative $O_n(\delta^2)$ in the left endpoint. The
negative curvature of $\psi$ makes the main term strongly convex
there with modulus at least a positive constant times $\delta$,
uniformly for the common neighborhood of maximizing scales.
Taking the maximum over that neighborhood preserves strong convexity.
Finally $\min\psi>0$ implies strict local optimality of full density
by integrating the first variation from $w$ to 1 at the optimizing
scale of $w$.

## 4. Verification of the scale and derivative tests

**All $n\ge50$.** Write $m_j=\mathbb E D^j$. The Poisson sum
identity gives $m_0=1$ and

$$
 j m_j=\sum_{k<j}\binom jk m_k .
$$

In particular $m_n\le(n+1)m_{n-1}/2$, by bounding
$\binom nk\le (n/2)\binom{n-1}k$ for $k\le n-2$ and treating the
last term separately. Integrating the uniform-sum density gives
$\int\Phi(b)\,db=m_{n-1}/n$ and
$\int b\Phi(b)\,db=(n+1)m_n/(2n^2)$ over $b\ge0$.
A nonnegative function of height at most $B$ and area $I$ has
first moment at least $I^2/(2B)$, by comparison with
$B\mathbf1_{[0,I/B]}$. Hence

$$
 B_n\ge\frac{m_{n-1}^2}{(n+1)m_n}\ge
 L_n:=\frac{2m_{n-1}}{(n+1)^2}.
$$

For $b\le2$ the slice lies inside a simplex of volume at most
$U_n=(2n)^{n-2}/(n-2)!$. The exact recurrence gives $L_{50}>U_{50}$
and $m_{50}/m_{49}>8$. By log-convexity of moments,
$L_{n+1}/L_n>8((n+1)/(n+2))^2$ for $n\ge50$, whereas
$U_{n+1}/U_n<6(n+1)/(n-1)$ by $(1+1/n)^{n-2}<3$.
The former is larger throughout this range. Thus $b_n>2$.

**Finite ranges.** The integer checks below are reproduced by
[the standalone script](check_frobenius_reversal.py).

```text
python -B -O paper/directional/pairs/check_frobenius_reversal.py
n=4..10: scale intervals and both endpoint tests verified
n=11..49: positive derivative at b=2 verified
n=50: height and moment-ratio comparisons verified
```

At fixed $b\ge1$ the sign of $\Phi'(b)$ is the sign of

$$
 \int_1^n K_1(y)\big((n-1)\rho(by)-\rho(by-1)\big)\,dy ,
$$

by differentiating $c b^{n-1}\int K_1(y)\rho(by)\,dy$.
After dividing by $c b^{n-1}$, the integrands for $\Phi(b)$
and $g'(t)$ at $t=0,1$ are respectively

$$
 K_1(y)\rho(by),\qquad
 K_1(y)\mathbf1_{by>1+t}\frac{\rho(by-1-t)}{by-t},
$$

using zero on the excluded part. For $n=4,\ldots,10$ the sign of
$\Phi'$ is positive at $(j-5)/1000$ and negative at $(j+5)/1000$
for the respective centers

$$
 j=1135,\ 1285,\ 1433,\ 1577,\ 1715,\ 1851,\ 1983 .
$$

The endpoint tests of §2 hold throughout each resulting interval,
where the comparison is to $r\Phi(b)$ at that scale.
For $11\le n<50$ only the positive sign at $b=2$ is needed.
The proof of §1 then locates the maximizer on the correct side.

Here are details of the enclosures. Use mesh $1/N$ with $N=8192$
for the first range and $N=256$ for the second. From
$x\rho(x)=\int_{x-1}^x\rho(t)\,dt$ and monotonicity, the grid
values $R_i=\rho(i/N)$ start at one for $0\le i\le N$ and obey

$$
 \frac{\sum_{j=i-N+1}^{i-1}R_j}{i-1}\le R_i
 \le\frac{\sum_{j=i-N}^{i-1}R_j}i\qquad(i>N).
$$

Propagate each side from previous bounds rounding outwards to
multiples of $10^{-50}$. The total weight of the cell
$[i/N,(i+1)/N]$ under $K_1(y)\,dy$, multiplied by $n!N^{n-1}$,
is $P_i-P_{i+1}$ where

$$
 P_i=\sum_{j=1}^n(-1)^{j-1}\binom nj (nN-ji)_+^{n-1}.
$$

This is direct integration of the truncated powers. On each cell
round the range of $by$ outwards to the grid and apply monotonicity
to the remaining factors. If $by=2$ is crossed at shift 1, use
zero as lower bound and the right limit at 2 as upper bound.
The resulting sums give strict signs using integer comparisons.
