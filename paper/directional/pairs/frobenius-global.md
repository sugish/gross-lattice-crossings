# Large dimensions: a Gaussian profile and global optimization

The two results here concern the [tail variational problem](frobenius-variational.md).
The first gives an asymptotic on a common scale. The second compares
densities strictly and exactly for large finite dimension. Its proof
does not use the Gaussian asymptotic.

Write $n+1$ for the number of denominations, $r=n-2$ and $m=n-1$.
For measurable $0\le w\le1$ on $(0,1)$ let $X_w$ be the sum of the
points of a Poisson process with intensity $w(t)\,dt/t$, and let
$D=X_1$. If $H_j$ is the density of the sum of $j$ independent
uniform variables on $[0,1]$, then

$$
 K_b(x)=x^r H_m(nb/x-1),\qquad
 \Phi_w(b)=\mathbb E K_b(X_w),\qquad
 \mathcal M(w)=\max_{b\ge0}\Phi_w(b).
$$

Set $K_b(0)=0$. The kernel vanishes for $b\le0$.
Write $B_n=\mathcal M(1)$ and $M_n=\max_w\mathcal M(w)$.
These are limiting prime-profile problems. We take the modulus
limit at each fixed $n$ before studying $n\to\infty$.

## Part I. A moving scale

**Theorem 1.** Set

$$
 \lambda=\log(r+1),\quad a=r/\lambda,\quad
 b_\theta=\frac{(n+1)a}{2n}(1+\theta/\sqrt r),\quad
 A_n(w)=\int_0^1(e^{\lambda t}-1)(1-w(t))\,\frac{dt}t .
$$

As $n\to\infty$, uniformly over all admissible $w$ and all real $\theta$,

$$
 \frac{\sqrt n\,\Phi_w(b_\theta)}{\mathbb E D^r}
 =\sqrt{\frac3{2\pi}}\,e^{-A_n(w)} e^{-3\theta^2/8}+o(1).     \tag{1}
$$

The error is absolute on the displayed scale. In particular

$$
 B_n\sim\sqrt{\frac3{2\pi n}}\,\mathbb E D^r,\qquad
 \frac{\mathcal M(w)}{B_n}=e^{-A_n(w)}+o(1)                   \tag{2}
$$

uniformly in $w$. Thus $\mathcal M(w)/B_n\to1$ precisely when
$A_n(w)\to0$. The maximizing scale for full density has $\theta=o(1)$.
A sequence with $A_n(w)\to\infty$ may have a maximum much smaller
than the error in (1).

The full-density estimate (3) also follows from Hayman's coefficient
formula via [Cantón et al., Theorem 5.5](https://arxiv.org/pdf/2205.09577#page=18).
Indeed the coefficients of the logarithm of the moment generating
function are $1/(j\,j!)$ for $j\ge1$, satisfying (5.12) there with
rates $3/4$ and $1$. The saddle is $\lambda$ and the coefficient
variance is $\lambda(r+1)$. Stirling's formula gives (3) since
$V+1\sim V$. The local limit in (6) is classical. We give the
arguments to track a common scale across varying measurable densities.

### 1. Weighting by a high power

Put

$$
 L=\mathbb E e^{\lambda D}
 =\exp\left(\int_0^1(e^{\lambda t}-1)\frac{dt}t\right),\qquad
 V=\lambda-1+\lambda/r,\qquad m_r=\mathbb E D^r .
$$

We first show

$$
 m_r\sim (a/e)^r L/\sqrt V.                                   \tag{3}
$$

Tilt the law of $D$ by $e^{\lambda D}/L$, writing expectation
under the tilt as $\mathbb E_\lambda$. The jump intensity becomes
$e^{\lambda t}\,dt/t$ by the Poisson exponential formula. This
follows directly by dividing the Laplace transforms. Under this
tilt $Z=\lambda(D-a)/\sqrt r$ has mean zero and variance
$(\lambda^2/r)\int_0^1 t e^{\lambda t}\,dt=V$.
Its characteristic function is

$$
 \varphi(u)=\exp\int_0^1
  (e^{iu\lambda t/\sqrt r}-1-iu\lambda t/\sqrt r)
   e^{\lambda t}\,\frac{dt}t .
$$

For $|u|\le r^{1/12}$, $|\varphi(u)|\le e^{-Vu^2/3}$ for large $r$,
using $1-\cos z\ge z^2/3$ near zero. For fixed $v$ we have
$\varphi(v/\sqrt V)\to e^{-v^2/2}$. In fact the cubic remainder in
the exponent is $O(|u|^3\lambda^2/\sqrt r)$.

Define $W_r(z)=(1+z/\sqrt r)_+^r e^{-\sqrt r z}$.
Uniformly on the real line,

$$
 W_r(z)=e^{-z^2/2}+O(r^{-1/4}).
$$

On $|z|\le r^{1/12}$ this follows by Taylor expansion of the logarithm.
On either outer interval use monotonicity away from zero.
For each fixed real $v$, Gaussian Fourier inversion gives

$$
 \sqrt V\,\mathbb E_\lambda[W_r(Z)e^{ivZ}]
 =\frac{\sqrt V}{\sqrt{2\pi}}\int_{\mathbb R}
           e^{-(u-v)^2/2}\varphi(u)\,du+o(1)
 \longrightarrow e^{-v^2/2}.                                 \tag{4}
$$

Indeed $|u|>r^{1/12}$ is negligible by the Gaussian alone. In the
remaining integral substitute $u=y/\sqrt V$ and use the bound
$e^{-y^2/3}$. Since $D^r e^{-\lambda D}=(a/e)^r W_r(Z)$, taking
$v=0$ proves (3). Under weighting by $D^r/m_r$, $Z$ therefore
converges in law to a standard normal.

### 2. Uniformity under omissions

The tilt for $X_w$ has normalizing constant $Le^{-A_n(w)}$.
If $A_n(w)\ge\log\lambda$, the bound $W_r\le1$ gives

$$
 \frac{\mathbb E X_w^r}{m_r}\le(1+o(1))\sqrt V e^{-A_n(w)}=o(1)
$$

uniformly. Otherwise couple the tilted $X_w$ with the tilted $D$
by adding the independent complementary jumps. Their expected sum
is $\int_0^1 e^{\lambda t}(1-w(t))\,dt\le1+A_n(w)$.
Consequently the mean absolute difference between the two centered
scaled variables, using the same $a,\lambda$, is at most
$\lambda(1+\log\lambda)/\sqrt r=o(1/\sqrt V)$.
In (4) the Gaussian approximation to the integrand as a function
of $Z$ is Lipschitz for each fixed $v$. Hence (4) holds for the
tilted $X_w$ as well along every sequence with $A_n(w)<\log\lambda$.
On such sequences

$$
 \mathbb E X_w^r=(1+o(1))e^{-A_n(w)}m_r,\qquad
 Z_w=\lambda(X_w-a)/\sqrt r\ \Longrightarrow\ N(0,1)
 \quad\text{under weighting by }X_w^r/\mathbb E X_w^r .      \tag{5}
$$

### 3. The slice factor

Uniformly in $x\in\mathbb R$,

$$
 \sqrt m H_m(m/2+\sqrt m\,x)
 =\sqrt{6/\pi}\,e^{-6x^2}+o(1).                               \tag{6}
$$

Indeed the centered scaled sum has characteristic function
$\operatorname{sinc}(t/(2\sqrt m))^m$, with
$\operatorname{sinc}(u)=\sin(u)/u$. It converges in $L^1$ to
$e^{-t^2/24}$. For $|t|\le 2\sqrt m$ use a Gaussian majorant from
the Taylor expansion and continuity. On the complement change
variables to $u=t/(2\sqrt m)$ and bound the integral by
$2\sqrt m\,\sup_{|u|\ge1}|\operatorname{sinc}(u)|^{m-2}$
times the integral of $\operatorname{sinc}^2$. Fourier inversion
proves (6).

In (5) the argument of (6) for $b_\theta$ is

$$
 \frac{n b_\theta/X_w-1-m/2}{\sqrt m}
 =\frac{n+1}{2\sqrt{mr}}\,
   \frac{\theta-Z_w}{1+Z_w/\sqrt r}.
$$

The event $X_w=0$ has zero weight. For bounded $Z_w$ one can replace
this argument inside $e^{-6x^2}$ by $(\theta-Z_w)/2$ with $o(1)$
error uniform in $\theta$, since the multiplicative factor converges
uniformly and $x^2e^{-6x^2}$ is bounded. Use tightness for the rest.
The expectations of $e^{-3(\theta-Z_w)^2/2}$ converge uniformly
in $\theta$ to the Gaussian convolution. This follows by Fourier
inversion and dominated convergence against the integrable Gaussian
transform. The convolution equals $\tfrac12 e^{-3\theta^2/8}$.
Equations (5) and (6) now give (1). For $A_n(w)\ge\log\lambda$
the uniform bound in (6) and the negligible moment ratio already
suffice. Maximizing proves (2).

## Part II. Exact optimization in high dimension

**Theorem 2.** For all sufficiently large $n$, the unique global
maximizer of $\mathcal M(w)$ is $w=1$ up to null sets.
In particular $M_n=B_n$. There is also a constrained statement.
Fix any $\eta>0$. For $n$ sufficiently large depending on $\eta$,
simultaneously for all $0\le\delta\le1-\eta$, among densities
with $\int_0^1(1-w)=\delta$ the unique maximizer and minimizer are

$$
 w_{\rm max}=\mathbf1_{(\delta,1)},\qquad
 w_{\rm min}=\mathbf1_{(0,1-\delta)} .
$$

This extends the last row of [the reversal theorem](frobenius-reversal.md)
from a neighborhood of zero shortage to any fixed compact portion
of $[0,1)$. The minimum equals $(1-\delta)^r B_n$ by scaling.

### 4. Lower bounds uniform in the density

Let $u=n/\log n$. For all densities of mass at least $\eta$ with
$0<\eta\le1$, there are constants $\alpha,\beta>0$ depending only
on $\eta$ such that, for large $n$,

$$
 \mathcal M(w)\ge(\alpha u)^r,\qquad b\ge\beta u
 \quad\text{at every maximizing scale } b .                  \tag{7}
$$

Indeed the jump intensity on $[\eta/2,1]$ lies between $\eta/2$
and $\log(2/\eta)$. Take exactly $k=\lfloor u\rfloor$ such jumps
and require the independent remaining sum to be at most two.
This event has probability at least
$e^{-\log(2/\eta)}(\eta/2)^k/(2k!)=\exp(-n+o_\eta(n))$
by Markov's inequality and the factorial estimate. Here
$\eta k/2\le X_w\le k+2$. For fixed $x>0$ the kernel in $b$ is
supported on $[x/n,x]$ and integrates to $x^{n-1}/n$. Thus
$(k+2)\mathcal M(w)$ is at least the event probability times
$(\eta k/2)^{n-1}/n$. This proves the first bound in (7).
The second follows from the simplex bound
$K_b(x)\le(nb)^r/r!\le(3eb)^r$ for $n\ge3$.

Choose a sufficiently large fixed $A$ depending on $\alpha$, and
put $Y=Au$. Uniformly over all $w$, $0\le t\le1$,

$$
 \mathbb E[(X_w+t)^r\mathbf1_{X_w+t>Y}]
 \le e^{-n}(\alpha u)^r                                      \tag{8}
$$

for large $n$. In fact $X_w+t\le D+1$ in the usual coupling.
For $z\ge Y$ the function $z^r e^{-\sigma z}$ is decreasing
when $\sigma=(\log n)/2$ and $A>2$. The expectation is at most

$$
 Y^r\exp(-\sigma Y+\sigma+e^\sigma-1),
$$

since $(e^{\sigma t}-1)/t\le e^\sigma-1$ on $(0,1]$.
It suffices to choose $\log(A/\alpha)-A/2<-2$.
The proof of (8) uses only the size of $\alpha$.

### 5. Two derivatives of the slice

Fix $C\ge1$ and take $n$ sufficiently large depending on $C$.
Then throughout $0<x\le C b$,

$$
 xK_b'(x)\ge K_b(x),\qquad x^2K_b''(x)\ge K_b(x).             \tag{9}
$$

For a proof put $s=nb/x-1$. By convolution and differentiation
of the truncated powers,

$$
 \begin{aligned}
 x^{1-r}K_b'(x)&=n H_r(s-1)-H_r(s),\\
 x^{2-r}K_b''(x)&=n^2 H_{r-1}(s-2)-(3n-1)H_{r-1}(s-1)
                       +H_{r-1}(s).
 \end{aligned}                                                \tag{10}
$$

For example, differentiating $x^{j-1}H_j(s-k)$ gives
$x^{j-2}((j+k+1)H_{j-1}(s-k-1)-(k+1)H_{j-1}(s-k))$ by the
truncated-power expansion. For $v>0$ the ratio
$H_j(v)/v^{j-1}$ is nonincreasing. Indeed dilating the section back
to the simplex of sum one changes the coordinate caps to $1/v$.
If $x\le C b$ then $s-2\ge n/(2C)$ for large $n$. Thus for
$j=r$ or $r-1$, and $s-2\le v_0\le v\le s$,

$$
 H_j(v)\le e^{4C} H_j(v_0).
$$

This inequality includes zero values on the right. For $j=r$ use
$v_0=s-1$ to bound both $H_r(s)$ and the one-step convolution
$H_m(s)$ in terms of $H_r(s-1)$. For $j=r-1$ use $v_0=s-2$
to bound $H_{r-1}(s-1)$ and the two-step convolution $H_m(s)$.
Substitution proves (9) once $n$ dominates the fixed exponential.
For $x$ outside the support the inequalities cause no problem.

For every $x>0$, $0\le H_j\le1$ by convolution. Thus (10) also
gives $K_b'(x)\ge-x^{r-1}$ and $K_b''(x)\ge-3n x^{r-2}$.
Taking $C\ge A/\beta$ and using $b\ge\beta u$ in (7) yields,
for all $x\ge0$,

$$
 \begin{aligned}
 YK_b'(x)&\ge K_b(x)-2x^r\mathbf1_{x>Y},\\
 Y^2K_b''(x)&\ge K_b(x)-(3n+1)x^r\mathbf1_{x>Y}.
 \end{aligned}                                               \tag{11}
$$

At zero the kernel vanishes in a neighborhood. For fixed $n$
large enough both derivatives exist continuously by the
truncated-power formula.

### 6. A strict comparison, including multiple optimizing scales

Suppose $w,b$ satisfy (7) with $g(0)=\mathcal M(w)$ for
$g(t)=\mathbb E K_b(X_w+t)$. Equations (8) and (11) imply on
$0\le t\le1$,

$$
 Yg'(t)\ge g(t)-\epsilon g(0),\qquad
 Y^2g''(t)\ge g(t)-\epsilon g(0),\qquad
 \epsilon=(3n+1)e^{-n}<1 .
$$

The first inequality gives
$g(t)\ge g(0)(\epsilon+(1-\epsilon)e^{t/Y})$ by an integrating
factor. Thus $g'>0$ and $g''>0$ throughout. It follows that

$$
 \psi_{w,b}(t)=\frac{g(t)-g(0)}{t}
$$

is strictly positive and strictly increasing on $(0,1]$.

For the unconstrained optimum, choose a maximizing pair $(w,b)$
by compactness. Its value is at least $B_n$, so both estimates
(7) apply with the constants obtained for $\eta=1$, regardless of
the mass of $w$. The first variation toward density one at fixed
$b$ is $\int_0^1\psi_{w,b}(t)(1-w(t))\,dt$, strictly positive
unless $w=1$ almost everywhere. This proves the global assertion.

For fixed shortage, if $v$ moves mass strictly to the right of $w$
in the sense that

$$
 \int_0^x v(t)\,dt\le\int_0^x w(t)\,dt
 \quad(0\le x\le1)
$$

with equality at 1 and strict inequality somewhere, consider
$w_s=(1-s)w+sv$. At every $s<1$ choose any maximizing scale $b_s$.
Equation (7) applies on the whole segment. The right derivative of
$\Phi_{w_s}(b_s)$ with the scale **held fixed at $b_s$** is

$$
 \int_0^1\psi_{w_s,b_s}(t)(v(t)-w(t))\,dt>0.
$$

This is the finite-intensity first variation with truncation at zero
as in [the stability proof, (8)](frobenius-stability.md).
The kernel at fixed scale is bounded and Lipschitz. The sign follows
by integration by parts since $\psi_{w_s,b_s}'(t)>0$ and the primitive
of $v-w$ is continuous and negative on some interval.

Hence the continuous function $s\mapsto\mathcal M(w_s)$ has strictly
larger values immediately to the right of each $s<1$. Its maximum
on any closed subinterval of positive length can occur only at the
right endpoint. This proves strict increase without differentiating
the maximum itself. Among densities of mass $1-\delta$ the two
indicators in the theorem attain the two extreme cumulative integrals.
Equality of all cumulative integrals implies equality almost
everywhere. This completes the proof.
