# Stability and the location of missing primes

With four denominations, the [extremal tail](frobenius-cutoff.md)
uses the full density of available prime divisors. How much does a
prescribed shortage cost, and which primes should be omitted?

## 1. Results

Use the [variational notation](frobenius-variational.md) for $n=3$.
Let $0\le w\le1$ be measurable on $(0,1)$ and let $X_w$ be the
sum of Poisson jumps of intensity $w(t)\,dt/t$. Put

$$
 \delta=\int_0^1(1-w(t))\,dt,\qquad
 K_b(x)=\max(0,\min(3(x-b),3b-x)),\qquad
 \Phi_w(b)=\mathbb E K_b(X_w),\qquad
 \mathcal M(w)=\max_{b\ge0}\Phi_w(b).
$$

Write $D=X_1$, $M=M_3=\mathcal M(1)$, and let $b_*$ be its unique
maximizing scale. The cost per unit of missing density is

$$
 g(t)=\mathbb E K_{b_*}(D+t),\qquad
 \psi(t)=\frac{g(t)-g(0)}t\quad(0<t\le1),\qquad
 \psi(0)=g'(0+).
$$

Here $\psi$ denotes a variation of the expected profile. It is
unrelated to the integrated lower bound used in the cutoff proof.

**Theorem 1 (stability).** Uniformly in $w$ and $b\ge0$,

$$
 M-\Phi_w(b)\ \asymp\
 \delta+\min\{1,(b-b_*)^2\}.                                  \tag{1}
$$

For $\Delta=b-b_*\to0$ and $\delta\to0$, one has the expansion

$$
 M-\Phi_w(b)=
 -\frac{\Phi_1''(b_*)}{2}\Delta^2+
 \int_0^1\psi(t)(1-w(t))\,dt+
 O\big(|\Delta|^3+\delta|\Delta|+\delta^2\big).                \tag{2}
$$

The quadratic coefficient is strictly positive. For all sufficiently
small $\delta$ the maximizing scale for $w$ is unique and is
$b_*+O(\delta)$. In particular (2) gives

$$
 M-\mathcal M(w)=\int_0^1\psi(t)(1-w(t))\,dt+O(\delta^2).
 \tag{3}
$$

**Theorem 2 (fixed shortage).** The function $\psi$ has a strict
minimum $M$ at 1 and a unique maximum at a point $t_*\in(0,b_*)$.
For every sufficiently small $\delta>0$, among densities with this
shortage the following hold up to changes on null sets.

* The unique maximizer of $\mathcal M$ is
  $w=\mathbf 1_{(0,1-\delta)}$, with value exactly $(1-\delta)M$.
* The unique minimizer has $w=1$ except on a single interval of
  length $\delta$ where $w=0$. The left endpoint is $t_*+O(\delta)$
  and the minimum equals $M-\delta\psi(t_*)+O(\delta^2)$.

Thus the two extreme slopes for a small loss of prime density are
different. The optimum at fixed shortage is a local result in
$\delta$. These formulas do not assume the same optimizers for
arbitrary shortages.

**Interpretation for integer moduli.** Along sequences with

$$
 \frac{1}{\log\log q}\sum_{p\mid q}\frac{\log p}{p}
       \ \longrightarrow\ 1-\delta,
$$

the largest and smallest possible limits of $C_3(q)/\log\log q$
are exactly the two values of Theorem 2 for small fixed $\delta$.
Every intermediate value occurs, even along squarefree moduli.
In fact all limit measures of prime profiles have that mass, all
such measures occur, and $\mathcal M$ is continuous on their convex
set by [the variational theorem](frobenius-variational.md#all-limits).
Uniqueness identifies the limiting prime profile along each extremal
sequence. This argument takes $q\to\infty$ at a fixed shortage and
gives no rate for individual finite moduli.

## 2. Shape of the first variation

Use $c=e^{-\gamma}$ and the Dickman density $c\rho$, extended by
zero on the negative half-line. We only need the coarse bounds
$0.96<b_*<0.97$ and $0.36<M<0.37$, certified by the
[rational scale calculation](check_frobenius_scale.py).
In this section write $b=b_*$ and $H=3b/2$.
With $F$ the distribution function of $D$, differentiation gives

$$
 \begin{aligned}
 \Phi_1'(b)&=3\big(F(3b)-2F(3b/2)+F(b)\big),\\
 \Phi_1''(b)&=3c\big(3\rho(3b)-3\rho(H)+\rho(b)\big),\\
 g'(t)&=4F(H-t)-3F(b-t)-F(3b-t).
 \end{aligned}
$$

Here $\rho(b)=1$, $\rho(H)=1-\log H>3/5$ and
$\rho(3b)\le\rho(5/2)\le (1-\log(3/2))/(5/2)<1/4$ by
the integral recurrence. Hence $\Phi_1''(b)<0$.
The second derivative is locally Lipschitz near $b_*$.

By (1) of the cutoff proof,
$g'(0)=2(F(H)-F(b))>M$. Indeed the mass of $[0.97,1.44]$ alone is
at least $(14/25)(0.03+0.44-0.44^2/2)$.
We have $g(1)=2g(0)$ by §5 of the variational note. Away from $t=b$,

$$
 g''(t)/c=3\rho(b-t)-4\rho(H-t)+\rho(3b-t).
$$

This starts strictly positive since $4\log H>1$. It decreases
strictly on $(0,H-1)$, where the derivative of this expression is
$-4/(H-t)+\rho(3b-t-1)/(3b-t)<0$. It is strictly negative on
$(H-1,b)$ and $(b,1)$. Thus $g'$ first increases and then decreases.
The function $g(t)-g(0)-Mt$ vanishes at both endpoints and starts
with positive derivative, so it is strictly positive inside and
has strictly negative derivative at 1. In particular $\psi(1)=M$
is its unique minimum in the quotient, and $\psi'(1)<0$.

The function $N(t)=t^2\psi'(t)=t g'(t)-g(t)+g(0)$ starts
at zero and has derivative $tg''(t)$ almost everywhere. It therefore
has exactly one zero $t_*$ in $(0,1)$, strictly on its decreasing
side. In fact $t_*<b$ since

$$
 g'(b)=4F(b/2)-F(2b)
 \le c(2b-1)^2/2 < M < \psi(b).
$$

For the penultimate estimate use
$\rho(x)\ge 1-(x-1)_+$ up to 2, so $c\le2/3$.
Thus $\psi''(t_*)=g''(t_*)/t_*<0$, with a continuous second derivative
in a neighborhood of $t_*$. This proves the shape assertions.

## 3. Uniform control of the law

Write $W=X_w$, $F_w(x)=\Pr(W\le x)$, and take an independent
complementary Poisson sum $Y$ so $D=W+Y$ and $\mathbb E Y=\delta$.
For $\delta>0$ and $h\ge0$, independence and Markov's inequality give

$$
 \tfrac12\Pr(x-h<W\le x)
 \le \Pr(x-h<D\le x+2\delta)\le c(h+2\delta).
$$

Integrating in $h$ against the law of $Y$ proves

$$
 0\le F_w(x)-F(x)\le6c\delta\quad\text{for every real }x.       \tag{4}
$$

This also holds at $\delta=0$. On the open positive half-line the
law has a density $f_w$ satisfying

$$
 x f_w(x)=\int_{[x-1,x)} w(x-u)\,dF_w(u)
          =x c\rho(x)+O(\delta) \quad\text{a.e.}              \tag{5}
$$

For the identity apply the Poisson sum formula of §5 of the
variational note, extending $w$ by zero outside $(0,1)$.
The only possible atom is at zero. The integral with $w=1$ in
the integrand differs from $F(x)-F(x-1)$ by $O(\delta)$ by (4).
In the missing part, $u\le\delta$ contributes at most
$F_w(\delta)=O(\delta)$. For $u>\delta$ the same identity gives
$f_w(u)\le F_w(u)/u\le 7c$ almost everywhere, so the rest is
$O(\delta)$ as well. These estimates do not require pointwise
density convergence at the origin.

Define $g_{w,b}(t)=\mathbb E K_b(W+t)$ and
$\psi_{w,b}(t)=(g_{w,b}(t)-g_{w,b}(0))/t$ for $t>0$.
From the formula for $g'$ and (4),

$$
 \|g_{w,b}'-g'\|_\infty\ll\delta+|\Delta|,\qquad
 \sup_{0<t\le1}|\psi_{w,b}(t)-\psi(t)|\ll \delta+|\Delta|.     \tag{6}
$$

Derivatives in the norm are taken almost everywhere. The functions
$g_{w,b}$ are Lipschitz, so the second estimate follows by integration.
The same estimate holds for $\psi_{w,b}'-\psi'$ in essential supremum
on any closed interval away from zero. Near $t_*$, all three arguments
$b-t,3b/2-t,3b-t$ stay away from zero for $b$ close to $b_*$.
By (5), $\psi_{w,b}'$ there is Lipschitz with

$$
 \|\psi_{w,b}''-\psi''\|_\infty\ll\delta+|\Delta|.             \tag{7}
$$

Indeed the CDFs in $g_{w,b}'$ are absolutely continuous there with
bounded densities, and $\rho$ is locally Lipschitz at positive
arguments. Likewise
$\Phi_w'(b)=3(F_w(3b)-2F_w(3b/2)+F_w(b))$ differs from
$\Phi_1'(b)$ by $O(\delta)$, and near $b_*$
$\Phi_w''(b)=\Phi_1''(b)+O(\delta)$ almost everywhere.

## 4. Integration of the first variation

For any two admissible densities $u,v$ put $w_s=(1-s)u+sv$.
For fixed $b$ the exact identity is

$$
 \Phi_v(b)-\Phi_u(b)=
 \int_0^1\int_0^1\psi_{w_s,b}(t)(v(t)-u(t))\,dt\,ds.          \tag{8}
$$

First take $v-u$ supported away from zero. The differing Poisson
intensities are finite there, and differentiation of the absolutely
convergent Poisson series gives the integrand, by designating one
jump as in §5 of the variational note. Equivalently, split $v-u$
into positive and negative parts and apply the addition and removal
formulas there. For general $v$ set it equal to $u$ below $\epsilon$
and let $\epsilon\downarrow0$. The changed law can be coupled to the
original with mean absolute error at most $\epsilon$, using the
common part of the intensities. The integrand converges at each
$t>0$ and is bounded by 3 by the Lipschitz bound on $K_b$.
This proves (8). The same reasoning gives the derivative along the
segment, including one-sided derivatives at its endpoints, since
the integral in $t$ is continuous in $s$ and $b$ by dominated
convergence.

Apply (8) with $u=w,v=1$. Uniformly in $b$,
$|\Phi_w(b)-\Phi_1(b)|\le3\delta$. Near $b_*$, (6) in (8) and
Taylor's theorem for $\Phi_1$ give (2). By uniqueness at $\delta=0$
and the decay of $\Phi_1$ at infinity, all maximizing scales for
small $\delta$ belong to a single fixed compact neighborhood of $b_*$
that we may take arbitrarily small. On this interval $\Phi_w'$ is
absolutely continuous, and $\Phi_w''$ is bounded above by a strictly
negative constant almost everywhere by §3. Hence there is a unique
maximizer $b_w$. The bound on the first derivative shows that
$|b_w-b_*|\ll\delta$, proving (3).

Locally (1) follows from (2), since $\min\psi=M>0$ and the remainder
is $o(\delta+\Delta^2)$ as $\delta+|\Delta|\to0$.
Away from this neighborhood the gap is bounded below by compactness
and the unique optimizer of the cutoff theorem. Here one uses weak
compactness of the densities, continuity of $\delta$ and $\Phi_w(b)$
and uniform decay at large $b$, as established in the variational
note. Boundedness gives the other inequality, proving Theorem 1.

## 5. Extremal shapes for a small fixed shortage

Both extrema exist by the same compactness. For small $\delta$ let
$w$ be an extremizer, $b=b_w$. For any other $v$ with shortage
$\delta$ the one-sided derivative of $\mathcal M$ along the segment
from $w$ to $v$ is

$$
 \int_0^1\psi_{w,b}(t)(v(t)-w(t))\,dt.                         \tag{9}
$$

Indeed for $w_s=(1-s)w+sv$ the maximizing scales converge to $b$
as $s\downarrow0$ by uniqueness and continuity on the common compact
interval. Bound the increment of the maximum below by the increment
at $b$ and above by that at $b_{w_s}$. The continuity after (8)
gives the same derivative for both bounds.

Let $e=1-w$ denote the missing density. At a maximum of $\mathcal M$,
(9) says that $e$ **minimizes** the integral of $\psi_{w,b}$ against
densities between zero and one of mass $\delta$. At a minimum of
$\mathcal M$ it **maximizes** that integral. Such a linear integral
is minimized by filling from the lowest level and maximized by
filling from the highest. For instance if $\{t:\psi_{w,b}(t)<z\}$
has measure $\delta$ with a null level set at $z$, its indicator
is the unique minimizer. Subtract the indicator from any admissible
competitor and integrate the difference against $\psi_{w,b}-z$.
The product is nonnegative and strictly positive on any discrepancy
off the level set. The analogous proof works for upper levels.

By §2 the unperturbed cost has a unique minimum at 1 with
$\psi'(1)<0$. By (6) the perturbed cost is strictly decreasing
on a fixed left neighborhood of 1 for small $\delta$ (its derivative
is uniformly negative almost everywhere there). Its bottom portion
of length $\delta$ is confined to that neighborhood by uniform
convergence and the strict minimum at 1. It is therefore exactly
$(1-\delta,1)$ up to endpoints. This forces the unique maximizing
density claimed in Theorem 2. For that density $X_w$ has law
$(1-\delta)D$ by a change of scale in the jump process. Homogeneity
of $K$ proves the exact value.

Likewise the unperturbed cost has a unique maximum at $t_*$ with
$\psi''(t_*)<0$. Its perturbed top portion of length $\delta$ is
confined to a fixed small open interval about $t_*$ by (6). There
$\psi_{w,b}'$ is Lipschitz with strictly negative derivative bounded
away from zero almost everywhere by (7). The level sets there
have measure zero and the desired top portion is a single interval
of length $\delta$ by continuity and strict concavity. Its peak lies
within $O(\delta)$ of $t_*$ by the derivative estimate following
(6) and $|b-b_*|\ll\delta$. The entire interval therefore lies
within that distance. This proves the shape of every minimizer and
its value by (3).

## 6. Uniqueness of the missing interval

We finish by proving that two different intervals cannot minimize.
For $s$ close to $t_*$ put $I_s=(s,s+\delta)$ and
$V(s,b)=\Phi_{1-\mathbf 1_{I_s}}(b)$. Restrict $s,b$ to small
fixed compact neighborhoods of $t_*,b_*$ respectively. For all
sufficiently small $\delta$ these neighborhoods contain the left
endpoints of all minimizing intervals and every maximizing scale
for any such $s$.

Removing the finite Poisson intensity on $I_s$ gives the exact series

$$
 V(s,b)=e^{\lambda_s}
 \sum_{j=0}^\infty\frac{(-1)^j}{j!}
 \int_{I_s^j}g_{1,b}(t_1+\cdots+t_j)\prod_{i=1}^j\frac{dt_i}{t_i},
 \qquad \lambda_s=\int_{I_s}\frac{dt}t .                    \tag{10}
$$

The zero term inside the sum is $\Phi_1(b)$. In fact the sum in
(10) is finite since $js\ge 3b$ forces its term to vanish by
the support of $K_b$ and nonnegativity of $D$. To verify (10), the
law of $D$ is the convolution of the reduced law and the law of
the missing jumps. For $\nu=\mathbf 1_{I_s}\,dt/t$ the latter law
is $e^{-\lambda_s}\sum_{j\ge0}\nu^{*j}/j!$, with $\nu^{*0}$ a
point mass at zero. Convolution with
$e^{\lambda_s}\sum_{j\ge0}(-1)^j\nu^{*j}/j!$ cancels this factor
by the binomial formula. Both series converge absolutely in total
variation, proving the identity.

The function $g_{1,b}$ is bounded with bounded Lipschitz first
derivative, uniformly in the chosen $b$ interval, since $D$ has a
bounded density. In (10) substitute $t_i=s+u_i$ for $0<u_i<\delta$.
If $s\ge s_0>0$, the supremum of each summand, its first derivative
in $s$ and the Lipschitz constant of that derivative are bounded
in total by

$$
 C_{s_0}(1+j)^2(\delta/s_0)^j/j!.
$$

Indeed differentiating the argument of $g_{1,b}$ costs a factor
$j$, and the product of the reciprocals has logarithmic derivative
bounded by $j/s_0$ and second logarithmic derivative bounded by
$j/s_0^2$. Integrating over the fixed box gives the estimate.
The same three bounds for $\lambda_s$ are $O(\delta)$.
Keeping terms through first order in (10) gives

$$
 V(s,b)=\Phi_1(b)-\int_0^\delta\psi_{1,b}(s+u)\,du
              +O_{C^{1,1}_s}(\delta^2).                      \tag{11}
$$

The notation bounds the remainder, its first derivative and the
Lipschitz constant of its first derivative by $O(\delta^2)$.
By (7) for $w=1$ and the strictly negative curvature at $t_*$,
the second derivative in $s$ of the displayed main term is at least
$c_0\delta$ for a fixed $c_0>0$ after shrinking the neighborhoods.
Thus $V(s,b)-(c_0\delta/4)s^2$ is convex in $s$ for sufficiently
small $\delta$, since its derivative is absolutely continuous with
nonnegative derivative almost everywhere. Taking the supremum over
the common interval of $b$ preserves this convexity. The maximum
over $b$ of $V(s,b)$ is consequently strictly convex in $s$ there
and has at most one minimizing interval. This proves Theorem 2.
