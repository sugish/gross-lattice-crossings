# Four denominations: the unique extremal prime profile

Here we solve the [tail variational problem](frobenius-variational.md)
for $n=3$. There are three varying denominations and one fixed maximum.
The parameter $b$ below scales the moving tail threshold.
The [supercritical moment problem](frobenius-optimization.md) optimizes
a different functional.

**Theorem.** The unique maximizing density in the tail problem is
$w=1$ almost everywhere on $(0,1)$. Write $D=X_1$ for a Dickman
random variable with density $e^{-\gamma}\rho(x)$. Then

$$
 M_3=\mathbb E K_{b_*}(D),\qquad
 K_b(x)=\max\{0,\min(3(x-b),3b-x)\}.
$$

The maximizer $b_*$ is the unique positive solution of

$$
 \Pr(b<D<3b/2)=\Pr(3b/2<D<3b).                  \tag{1}
$$

The [rational enclosures](check_frobenius_scale.py) give
$0.96430112998259769021 < b_* < 0.96430112998259769023$ and
$0.36329475067749148748 < M_3 < 0.36329475067749148754$.

**Arithmetic consequence.** In (1)–(5) of the variational note, a
sequence $q\to\infty$ has $C_3(q)/\log\log q\to M_3$ exactly when

$$
 \sum_{p\mid q}\frac{\log p}{p}\sim\log\log q.
$$

Indeed every limit measure in that note has density at most one on
$[0,1]$, so full mass forces the uniform measure and conversely.
Uniqueness and compactness give the equivalence. In particular primorials
are asymptotically extremal, by the elementary prime sum there and
$\sum_{p\le y}\log p\asymp y$ (Chebyshev). For an individual threshold
$R=R(q)$ to attain the same positive limiting value after normalization,
one needs in addition
$\log(q^{2/3}/R)/\log\log q\to b_*$. These conditions suffice by (4)
of that note. Necessity follows from the same uniform limit, the
vanishing of the profile at both ends, and uniqueness of $b_*$.

The proof below includes a short exact rational subdivision in §4.
The [four-endpoint proof](frobenius-cutoff-short.md) gives an
alternative algebraic check in Lean.
The [replay](check_frobenius_cutoff.py) covers a compact rectangle.
No sample of moduli or numerical optimization is used in the proof.

## 1. A lower benchmark

The Dickman density is recalled in
[Cellarosi–Sinai, pp. 5–6](https://arxiv.org/pdf/1010.0035#page=5).
In our convention $\rho$ is zero for negative arguments, equals one on
$[0,1]$ and satisfies $x\rho'(x)=-\rho(x-1)$ for $x>1$.
Equivalently $x\rho(x)=\int_{x-1}^x\rho(t)\,dt$ for $x>0$.
These identities also follow from the Poisson sum formula in §5 of the
variational note. In particular $\rho$ is positive on the whole positive
half-line by the integral identity. Put $C=14/25$. We use only

$$
 e^{-\gamma}>C,\qquad M_3\ \ge\ \mathbb E K_1(D)>9/25.       \tag{2}
$$

For the first bound, $\gamma\le H_{24}-\log24-1/50$ with $H_j$ the
harmonic sum. Indeed the difference between $H_N-\log N$ and its limit
is at least $\sum_{j>N}1/(2j^2)\ge 1/(2(N+1))$ by integrating $1/x$ on
successive unit intervals. With $z=H_{24}-1/50$ one checks
$\sum_{i=0}^{24}z^i/i!+2z^{25}/25!<300/7$, an upper bound for $e^z$.

For $1\le x\le3$ the delay equation gives

$$
 \rho(x)=1-\log x+
 \int_2^{\max(2,x)}\log(t-1)\,\frac{dt}t .
$$

Integrating against $K_1$, whose two slopes meet at $3/2$, gives

$$
 \int_1^3 K_1(x)\rho(x)\,dx=
 \frac{15}4-\frac92\log2+
 \int_0^1\frac{(1-u)^2\log(1+u)}{2(2+u)}\,du.
$$

The last integral is at least $2033/138240$. Replace $\log(1+u)$ and
$1/(2+u)$ by their nonnegative Taylor lower bounds of degrees four
and three respectively, then integrate the polynomial.
Using $\log2<0.69315$ gives (2). For example expand
$2\operatorname{arctanh}(1/3)$ through degree eleven and bound the
rest by $2(9/8)/(13\cdot3^{13})$.

## 2. The first possible loss of prime mass

Fix any maximizing pair $(w,b)$. Write $X=X_w$, let $F$ denote its
distribution function, and put

$$
 H=3b/2,\qquad g(t)=\mathbb E K_b(X+t).
$$

By [§5 of the variational note](frobenius-variational.md),
$g(0)=M_3$, $g(1)=2g(0)$, $g'(0+)>0$, and $w=1$ almost everywhere
where $g(t)>g(0)$ on $(0,1)$. We will show that $g$ cannot return to
$g(0)$ within the first half of this interval.

Whenever $w=1$ almost everywhere on $(0,a)$, the variable $X$ is
the sum of $aD$ and an independent compound Poisson variable on
$[a,1]$ (jump intensity $w(t)\,dt/t$). It has a bounded density $f$,
constant with value $\theta$ on $(0,a)$, satisfying

$$
 f(x)\ge \theta\rho(x/a),\qquad
 x f(x)=\int_0^1 w(t) f(x-t)\,dt\le F(x)-F(x-1).       \tag{3}
$$

Extend $f,F$ by zero on negative arguments. The first inequality
retains just the event of no jumps in $[a,1]$. The identity follows
by testing the Poisson sum formula against bounded functions.
In particular $F(x)/x$ is nonincreasing on $x>0$ and $\theta\ge F(x)/x$.
Also $F(x)\ge\Pr(D\le x)$ since one can add the missing Poisson
intensity to $X$. All these facts apply at a maximizing pair since
$w=1$ near zero.

**Why half suffices.** If $w=1$ almost everywhere on $(0,1/2)$
then $f$ is nonincreasing. In fact, for $1/2<x<1$ there is at most
one jump above $1/2$ contributing at $x$, hence

$$
 f(x)=\theta\left(1-\log(2x)+\int_{1/2}^x w(t)\,\frac{dt}t\right).
$$

The density is locally absolutely continuous on $(0,\infty)$.
For detail, the compound Poisson law apart from its atom at zero
has a bounded density, by the convolution series of its bounded
finite jump density. Convolving this part with the density of $D/2$,
a function of bounded variation on the line, gives a Lipschitz
function. The atom contributes a locally absolutely continuous
function away from zero. For $x>1$ differentiation of (3) now gives
$f'(x)_+\le\int_1^x f'(u)_+\,du$ almost everywhere. Integrating,
or multiplying the primitive by $e^{-x}$, proves the assertion.

For a nonincreasing density integration by parts gives

$$
 g'(t)=-\theta K_b(t)+\int_0^\infty K_b(t+x)(-f'(x))\,dx .
$$

Thus $g$ is nondecreasing up to $b$. On $b<t<3b$ the quotient
$g'(t)/K_b(t)$ is nonincreasing, since $K_b(t+x)/K_b(t)$ is
nonincreasing for every $x\ge0$ by log-concavity of the triangle.
As $g(1)>g(0)$, necessarily $1<3b$. Hence $g(t)>g(0)$ for
$0<t\le1$, using $g'(0+)>0$ on the initial side and the minimum
at an endpoint of $[b,1]$ if $b<1$. This forces $w=1$ throughout,
up to a null set.

It therefore suffices to rule out a first return
$g(a)=g(0)$ with $0<a\le1/2$. If it exists, (3) holds for this $a$
by the first variation.

## 3. Inequalities at a hypothetical first return

Differentiating the objective with respect to $b$ at a maximizing
pair gives

$$
 p:=F(H)-F(b)=F(3b)-F(H)>0,
$$

since the slopes in $b$ on the two pieces are $-3,3$ and the law has
no atoms. Put $P=F(H)$. As $F(b)\ge 2P/3$, we have $3p\le P\le1-p$,
so $p\le1/4$. Each of the two intervals adjacent to $H$ of length
$s\le H$ has probability at most $Ps/H$, again by monotonicity of
$F(x)/x$. Consequently the integral of the distance from $H$ over
each of the two events defining $p$ is at least
$\int_0^{Hp/P}(p-Ps/H)\,ds=Hp^2/(2P)$. Subtracting the losses from
the peak of height $H$ at slopes $3$ and $1$ gives

$$
 \frac9{25}<M_3\le 2Hp-\frac{2Hp^2}{P}
 \le 2Hp\,\frac{1-2p}{1-p}\le H/3 .                      \tag{4}
$$

The last inequality uses $p\le1/4$. Thus $H>27/25$, $b>18/25>a$.
Put $y=b/a>36/25$, and for $z\ge a$ define

$$
 A(z)=\frac1a\int_0^a (F(z)-F(z-s))\,ds .
$$

Integrating the derivative in the shift variable gives

$$
 0=\frac{g(a)-g(0)}a=2p+3A(b)-4A(H)+A(3b).
 \tag{5}
$$

We will keep the positive term $3A(b)$ and drop only $A(3b)$.

**Left endpoint.** Put
$\ell(v)=\min(1,\max(2-v,(13/5-v)/2,0))$ for $v\ge0$. Then
$\rho(v)\ge\ell(v)$ since for $v\ge1$ one has
$\rho(v)\ge 1-\log v$, and the two affine lower bounds follow by
taking tangents at 1 and 2 with $\log2<7/10$. Define

$$
 \psi(y)=\int_0^1 z\,\ell(y-1+z)\,dz .
$$

By (3) and $\theta\ge F(b)/b\ge C\min(1,b)/b$ we obtain

$$
 A(b)=a\int_0^1 z f(b-a+az)\,dz\ge
 C\min(1,b)\frac{\psi(y)}y .                              \tag{6}
$$

The function $\psi$ is nonnegative and nonincreasing. For exact
evaluation set $J(v)=\int_0^1 z(v-z)_+\,dz=(v_+^3-(v-1)_+^3-3(v-1)_+^2)/6$. Then
$\psi(y)=(J(18/5-y)+J(12/5-y))/2-J(2-y)$, by expanding $\ell$.

**Middle point.** Write $h=\min(H,11/4)$ and
$d(H)=h-1-(h-2)_+^2/2$. For $H-a\le t\le H$,

$$
 F(t-1)\ge C\,\big(d(H)-(H-t)\big).
$$

Indeed $\rho(v)\ge 1-(v-1)_+$ for $0\le v\le7/4$, and
$F(t-1)\ge\Pr(D\le t-1)$. This gives the bound $C d(t)$ up to
$t=11/4$, including negative right-hand sides for $t<1$.
For larger $t$ use monotonicity of $F$. Now $d$ is nondecreasing
and 1-Lipschitz. Integrating
$-(F(t)/t)'\ge F(t-1)/t^2$ from (3) yields, for $0\le s\le a$,

$$
 F(H-s)\ge\frac{H-s}{H} P+
 C\left(\frac{s}H d(H)-s+(H-s)\log\frac H{H-s}\right).
$$

The loss $s-(H-s)\log(H/(H-s))$ is at most
$s^2/(2H)+s^3/(6H(H-a))$, by the power series with coefficients
$1/(j(j-1))$ for $j\ge2$ in the variable $s/H$, times $H$.
Averaging this bound, or using just $F(H-s)\ge (H-s)P/H$, gives

$$
 A(H)\le\frac{a}{2H}(1-p-R),\qquad
 R=C\left(d(H)-\frac a3-\frac{a^2}{12(H-a)}\right)_+ .
 \tag{7}
$$

Here $R$ denotes a correction in the estimate, independent of
the tail-threshold notation in the statement.

## 4. A rational certificate

Equations (5)–(7) require

$$
 2p+3C\min(1,2H/3)\frac{\psi(y)}y
 \ \le\ \frac{4(1-p-R)}{3y},
 \qquad a=\frac{2H}{3y}\le\frac12 .                      \tag{8}
$$

For $H\ge11/4$ we have
$R\ge C(47/32-1/6-1/108)>7/10$.
The right side of (8) is then at most $(3/10)/H$ since
$4/(3y)=2a/H$. This contradicts $2p>(9/25)/H$ by (4).
For $H\le11/4$ and $y\ge11$ we already have
$2p>(9/25)/(11/4)>4/33$. Thus it remains to exclude

$$
 [27/25,11/4]\times[36/25,11]\quad\text{in }(H,y).
$$

Here is the entire subdivision test. On a closed subrectangle
$[H_0,H_1]\times[y_0,y_1]$ discard the box if $4H_0>3y_1$.
Otherwise form the bounds

$$
 \begin{aligned}
 u&=9/(50H_1),\qquad p_0=u,\qquad
 p_{j+1}=u(1-p_j)/(1-2p_j)\quad (0\le j<3),\\
 a_1&=\min(1/2,2H_1/(3y_0)),\\
 R_0&=C\left(d(H_0)-a_1/3-a_1^2/(12(H_0-a_1))\right)_+,\\
 L_0&=C\min(1,2H_0/3)\,\psi(y_1)/y_1 .
 \end{aligned}
$$

Equation (4) gives $p\ge p_3$ by iteration of an increasing function.
The other bounds are $a\le a_1$, $R\ge R_0$ and $A(b)\ge L_0$.
The right side of (8) is nonnegative in the hypothetical case, by
(7). Discard the box whenever

$$
 2p_3+3L_0>4(1-p_3-R_0)/(3y_0).
$$

For any remaining box bisect the $H$ interval if
$5(H_1-H_0)>y_1-y_0$, and bisect the $y$ interval otherwise.
Apply the test to both closed halves. Starting at depth zero, these
rules discard every box in 4,928 leaves at maximum depth 22.
The standalone [fraction check](check_frobenius_cutoff.py) implements
the displayed recursions, including a failure exit at depth 30.
Run from the repository root with standard Python.

```text
python -B -O paper/directional/pairs/check_frobenius_cutoff.py
Dickman benchmark verified, 4928 leaves, maximum depth 22
```

This contradicts a first return. Section 2 now proves that every
maximizer has the full prime density.

## 5. The unique scale

It remains to check (1) for the full density. We give the short
monotonicity argument to avoid assuming a shape property of the
Dickman density. Put $v(x)=-(\log\rho(x))'$ for $x>0$, with $v=0$
up to 1. For $x>1$,

$$
 v(x)=\frac{\rho(x-1)}{\int_{x-1}^x\rho(t)\,dt}
      =\frac1x+
        \frac{\int_{x-1}^x v(t)\rho(t)\,dt}
             {\int_{x-1}^x\rho(t)\,dt}.
$$

The second equality follows by integrating $-\rho'$.
Hence for $x>1$ away from 2,

$$
 \frac{v'(x)}{v(x)}
 =v(x)-1/x-v(x-1)
 =\frac{\int_{x-1}^x (v(t)-v(x-1))\rho(t)\,dt}
        {\int_{x-1}^x\rho(t)\,dt}.
$$

This is positive on $(1,2)$ and has a positive right limit at 2
by strict increase there and $v(1+)=1$. On $(2,\infty)$ the
derivative is continuous, and a first zero would have a strictly
positive right-hand side by strict increase up to that point.
Thus $v$ increases strictly after its jump at 1.

Consequently for $b_2>b_1>0$ the ratio $\rho(b_2 t)/\rho(b_1 t)$
is nonincreasing in $t>0$, strictly once $b_2 t>1$, by logarithmic
differentiation. Integrating on $1<t<3/2$ and $3/2<t<3$ shows that
the ratio of right to left probabilities in (1) equals 3 for
$b\le1/3$ and decreases strictly thereafter. Indeed the ratio of
densities on the upper interval has smaller weighted mean than on
the lower one when $3b_2>1$. A maximizing pair exists and must
satisfy (1), so there is exactly one solution. $\square$
