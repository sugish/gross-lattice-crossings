# The second variation of the four-denomination tail

We use the notation and results of the [stability theorem](frobenius-stability.md).
For the most damaging small shortage of prime density, allowing the
threshold to move **reverses the sign of the quadratic term**.
The intervals of missing primes are strictly nested near zero shortage.

## 1. The quadratic expansion

Write $h=1-w$, $\delta=\int_0^1 h$, and $g_b(v)=\mathbb E K_b(D+v)$
for the full law $D=X_1$. For $0<t,u\le1$ put

$$
 \psi_{1,b}(t)=\frac{g_b(t)-g_b(0)}t,\qquad
 J_b(t,u)=\frac{g_b(t+u)-g_b(t)-g_b(u)+g_b(0)}{tu}.
$$

Write $\psi,J$ for these functions at $b_*$ and $\dot\psi$ for the
$b$ derivative there. Define the adjusted kernel

$$
 J_{\rm eff}(t,u)=J(t,u)-
 \frac{\dot\psi(t)\dot\psi(u)}{\Phi_1''(b_*)}.
$$

**Proposition.** Uniformly over measurable $0\le h\le1$ as
$\delta\downarrow0$ and over $b$ in a fixed small neighborhood of $b_*$,

$$
 \Phi_w(b)=\Phi_1(b)-\int\psi_{1,b}h
   +\tfrac12\iint J_b(t,u)h(t)h(u)\,dt\,du+O(\delta^3).
 \tag{1}
$$

All integrals here and below are on the unit interval in each variable.
For the optimized value one has

$$
 \mathcal M(w)=M-\int\psi h
   +\tfrac12\iint J_{\rm eff}(t,u)h(t)h(u)\,dt\,du+O(\delta^3).
 \tag{2}
$$

In particular, by Theorem 2 of the stability note the minimizing $h$
for $\mathcal M(1-h)$ at fixed small mass is supported within
$O(\delta)$ of $t_*$, the unique maximum of $\psi$. Since
$\psi'(t_*)=0$ and $J_{\rm eff}$ is locally Lipschitz there, the minimum is

$$
 M-\delta\psi(t_*)+\tfrac12\delta^2 J_{\rm eff}(t_*,t_*)+O(\delta^3).
 \tag{3}
$$

## 2. Uniform remainder at the corners

Along $w_s=1-sh$ for $0\le s\le1$, set
$G_s(v)=\mathbb E K_b(X_{w_s}+v)$. Denote by $J^{(s)}_b$ the kernel
above formed with $G_s$ in place of $g_b$. We claim

$$
 \|J^{(s)}_b-J_b\|_\infty\ll\delta,\qquad \|J_b\|_\infty\ll1.
 \tag{4}
$$

Indeed by (4)–(5) of the stability note the CDF differs from that
of $D$ by $O(\delta)$ everywhere and the density differs by $O(\delta)$
almost everywhere on every fixed compact subinterval of $(0,\infty)$.
The three slope jumps of $K_b$ therefore give
$\|G_s'-g_b'\|_\infty\ll\delta$ on $[0,2]$ in essential supremum.
A possible atom at zero affects only isolated shifts in this formula.
If $t\ge b_*/4$, integrate the derivative difference on $[t,t+u]$
and $[0,u]$, then divide by $tu$. The case $u\ge b_*/4$ follows by
symmetry. For $t,u<b_*/4$ all three shifted knots stay uniformly
positive on $[0,t+u]$. Here $G_s'-g_b'$ is absolutely continuous
with derivative $O(\delta)$ almost everywhere by the density estimate.
Integrating this derivative over the rectangle of side lengths $t,u$
at the sum of the two coordinates gives the required bound after
division by $tu$. The bounded density of $D$ makes $g_b'$ Lipschitz
on the whole line, giving the second assertion of (4).

First take $h$ supported away from zero. Twice differentiating the
finite-intensity Poisson series for the changing part, as in (8) of
the stability proof, gives

$$
 \left.\frac{d}{ds}\Phi_{w_s}(b)\right|_{s=0}=-\int\psi_{1,b}h,
 \qquad
 \frac{d^2}{ds^2}\Phi_{w_s}(b)=\iint J_b^{(s)}(t,u)h(t)h(u)\,dt\,du.
$$

Each derivative inserts a negative forward difference of the bounded
test function divided by the jump size. The series and both differentiated
series converge absolutely for each fixed lower cutoff. Integration
with (4) proves (1) with an error constant independent of that cutoff.
Now replace general $h$ by $h\mathbf1_{[\epsilon,1]}$ and let
$\epsilon\downarrow0$. The change of the expectation is at most
$3\epsilon$ by coupling and both displayed terms of (1) converge by
boundedness of their kernels. This avoids differentiating through
the corners of $K_b$ for an arbitrary law.

Put $\Delta=b-b_*$. Uniformly in the shift variables,

$$
 \psi_{1,b}=\psi+\Delta\dot\psi+O(\Delta^2),\qquad
 J_b=J+O(|\Delta|).
$$

For the first estimate when $t\ge b_*/4$, use the bounded density of
$D$ to see that $\partial_b g_b$ is Lipschitz in $b$. When $t<b_*/4$,
integrate $g_b'$ in the shift variable and use the local Lipschitz
bound on the density at the positive shifted knots to Taylor expand
$g_b'$ in $b$. For the second estimate repeat the two cases of (4)
using the Lipschitz CDF of $D$ globally and its locally Lipschitz
density away from zero.

The optimizing $\Delta$ is $O(\delta)$ by Theorem 1 of the stability
note. In this range the terms in (1) depending on $\Delta$ reduce to

$$
 \tfrac12\Phi_1''(b_*)\Delta^2-\Delta\int\dot\psi h+O(\delta^3).
$$

Here $\Phi_1''$ is locally Lipschitz and $\Phi_1''(b_*)<0$.
Completing the square supplies an upper bound and testing
$\Delta=(\int\dot\psi h)/\Phi_1''(b_*)$ gives the matching lower
bound. This proves (2).

## 3. The sign change

Let $c=e^{-\gamma}$. The following strict bounds use rational
arithmetic only.

$$
 \begin{aligned}
 0.283575 &< t_* <0.283578,\\
 -0.30 &< J(t_*,t_*)/c <-0.29,\qquad
 0.34 < J_{\rm eff}(t_*,t_*)/c <0.36 .
 \end{aligned}
$$

Thus for the same minimizing profile the coefficient at the fixed
scale $b_*$ in (1) is negative, whereas the coefficient in (3) is
positive.

For reproduction use the [interval check](check_frobenius_variation.py)
and its [scale routines](check_frobenius_scale.py) from the repository root.

~~~text
python -B -O paper/directional/pairs/check_frobenius_variation.py
~~~

The check brackets $b_*$ by $0.96430112998,0.96430112999$ using the
balance equation of the [cutoff proof](frobenius-cutoff.md).
For $T(x)=\mathbb E(x-D)_+$ one has

$$
 g_b(v)=3T(b-v)-4T(3b/2-v)+T(3b-v).
$$

For $x\ge0$ the scale routines enclose $T(x)/c=xF(x)-G(x)$, where
$F,G$ here integrate $\rho(y),y\rho(y)$ from zero to $x$.
All of $T,F,G$ are increasing there. Differentiation uses
$T'/c=F$ and $T''/c=\rho$ at positive arguments. The signs of
$t g'_{b_*}(t)-g_{b_*}(t)+g_{b_*}(0)$ at the two indicated endpoints
are respectively positive and negative, enclosing the unique interior
zero from the stability proof. Substitution gives the kernel bounds.

## 4. A convergent expansion of the worst gap

**Corollary.** For small positive $\delta$ the center $r$ of the
minimizing missing interval, its maximizing scale $b$, and the minimum
value extend real analytically to $\delta=0$. Their values there are
$t_*,b_*,M$. The minimizing intervals are strictly nested as the
shortage grows from zero.

**Proof.** Write $U(r,b,\delta)=V(r-\delta/2,b)$ in
[the stability proof, (10)](frobenius-stability.md), with the shortage
shown explicitly. The bounds $0.283<t_*<0.284$ and $0.964<b_*<0.965$
imply by direct interval subtraction

$$
 \ell b_*-jt_*\notin\{0,1,2,3\}
 \qquad(\ell=1,3/2,3,\quad 0\le j\le10).
$$

Higher terms vanish near these parameters since $11t_*>3b_*$.
The function $T$ of §3 is zero on negative arguments and real
analytic between successive nonnegative integers by the delay equation
for its second derivative $c\rho$. Substitute $t_i=r+\delta u_i$
with $-1/2\le u_i\le1/2$ in each term. All arguments of $T$ stay in
fixed analytic pieces and all denominators stay away from zero.
Thus the resulting finite expression, with factors $\delta^j$ and
prefactor $(r+\delta/2)/(r-\delta/2)$, extends analytically across
zero by integration of locally uniformly convergent power series
on the fixed cubes.

Centering the interval makes the first moments in $u_i$ vanish.
By (1) and analyticity near these parameters,

$$
 U=\Phi_1(b)-\delta\psi_{1,b}(r)+\tfrac12\delta^2 J_b(r,r)+O(\delta^3).
$$

At zero the system $U_b=0$, $U_r/\delta=0$ extends to
$\Phi_1'(b)=0$, $-\partial_r\psi_{1,b}(r)=0$. Its Jacobian in $(b,r)$
is triangular with nonzero diagonal $\Phi_1''(b_*),-\psi''(t_*)$.
The analytic implicit function theorem applies. The optimizers converge
to this point by the stability theorem and satisfy both equations by
interior optimality and uniqueness of the maximizing scale, as in (9)
of that proof. This identifies them with the analytic branch.

Differentiating the two stationary equations at zero gives

$$
 \beta=b'(0)=\frac{\dot\psi(t_*)}{\Phi_1''(b_*)},\qquad
 \tau=r'(0)=\frac{\partial_1 J(t_*,t_*)-\dot\psi'(t_*)\beta}{\psi''(t_*)}.
$$

The [same check](check_frobenius_variation.py) gives
$-0.56<\beta<-0.54$ and $0.19<\tau<0.21$. Thus the left and right
endpoints have respective derivatives $\tau-1/2<0$ and $\tau+1/2>0$.
By continuity these signs persist for all sufficiently small positive
shortages. $\square$
