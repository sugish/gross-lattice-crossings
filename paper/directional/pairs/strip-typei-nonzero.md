# Reducing the nonconstant rounding modes to one second moment

Use [the single-row construction](strip-balanced-i.md), including
the full rounding condition $C_r(j)$, $\eta=1/1000$ and a sufficiently
small fixed roughness exponent $\kappa>0$. Put
$D_*=(2R^8)^{0.376}\asymp R^{3.008}$. We prove the maximal Type I bound
at $D_*$, with the original rounding condition. The proof combines
the reduction here with [a second moment for the nonzero modes](strip-harmonic.md).
Specifically, (1) below holds with $\sigma=0.003>2\eta$.
This closes [the rounding test](strip-balanced.md) at $\theta=0.376$.
The argument uses no distribution hypothesis on prime values of $N$.

## 1. The required second moment

Use $e(z)=\exp(2\pi i z)$, $e_f(z)=e(z/f)$ and Fourier transforms
with negative sign. Fix a smooth cutoff $\Psi$ supported in $(-1,1)$
equal to one on $[-1/2,1/2]$. Let $V_i$ be smooth functions supported
in the same fixed compact sets as $W_i$, with derivatives of order $j$ bounded by
$O_j(R^{j\epsilon/2})$, for arbitrarily small fixed $\epsilon>0$.
Write
$$
 A=2 R^\epsilon U/H,\qquad U\le D_*,\qquad
 1\le |k|\le R^{\eta+\epsilon},\qquad
 d_{\rm full}(a)=\prod_{p^e\parallel |a|,\ e\ge2}p^e .
$$
Use the set
$$
 \mathcal A=\{a\in\mathbb Z:R^{0.99}<|a|\le A,\quad
 d_{\rm full}(a)<R^{0.04},\ (a,q)<R^{0.02},\ r\nmid a\}.
$$
For odd $f\sim U$ put
$$
 \begin{aligned}
 S_f(k)=\sum_{\substack{a\in\mathcal A\\(a,f)=1}}
 \sum_{b\in\mathbb Z}
 &\widehat V_2(aH/f)
 \widehat V_1((b-2kf/r)H/f)\,
 \Psi((b-2kf/r)/A)\\
 &{}\cdot\left(\frac af\right)
 e_f\left(\overline{4a}\,q(4a^2+2ab+b^2)\right).
 \end{aligned}
$$
If $(f,r)=1$ the phase also equals
$e_f(\overline{4ar^2}\,q(4a^2r^2+2arc+c^2))$ with $c=rb-2kf$.
The original formula permits extending a nonnegative square to
all odd $f$, even when $r\mid f$.

**Reduction.** Suppose for some fixed $\sigma>2\eta$ and all
sufficiently small fixed $\epsilon>0$ we have, uniformly as above
when $A>R^{0.99}$,

$$
 \frac1U\sum_{\substack{U\le f<2U\\(f,2qr)=1}}|S_f(k)|^2
                      \ll U R^{-\sigma}.                 \tag{1}
$$

Then [the maximal estimate (1)](strip-balanced-i.md) holds with
$D_*$ in place of $D$ for some $\delta>0$. This includes all
positive $m\le D_*$, arbitrary fixed powers of $\tau(m)$, and
intervals chosen independently for every $m$.

## 2. Smoothing only the rounding test

As in [the common-divisor estimate](strip-balanced-i.md#1-the-main-mass-and-common-divisors),
we may discard $(m,2q)>1$ from the original sum. Also discard $r\mid m$.
For each $j$ the condition $r\mid N(j,l)$ selects one class of $l$
since $(r,q)=1$. Thus these terms cost
$\ll R^{o(1)}H(H/r+1)$ for the first sequence and
$\ll M_r R^{o(1)}(1/r+1/Y_r)$ for the second by the divisor bound.

On the circle convolve the interval indicator
$\mathbf1_{\|z-1/2\|\le R^{-\eta}}$ with a smooth probability bump
of radius $R^{-\eta-\epsilon/2}$ and evaluate at $z=2j/r$.
The new function takes values in $[0,1]$. Each period of $r$
consecutive $j$ has $O(1+rR^{-\eta-\epsilon/2})$ indices where
the values can differ, since $r$ is odd. Write $C^*(j)$ for the
new weight. Before any further partition, replacing $C_r$ by $C^*$
changes the mass in absolute value by at most
$$
 O\big(H^2(R^{-\eta-\epsilon/2}+1/r)+rH\big).
$$
This estimate also holds for the sum of absolute changes to the
first sequence. It controls the comparison sequence since its
dependence on $M_r$ is linear and the window has bounded normalized
mass. Summing over all divisors with the fixed weights costs
$R^{o(1)}$, so this change saves a power relative to $M_r$.

The Fourier expansion of $C^*(j)$ into $e(2kj/r)$ has coefficient
sum $O(\log R)$ and negligible tail beyond $|k|\le R^{\eta+\epsilon}$.
Indeed the interval coefficients are $O(1/(1+|k|))$ and the bump
gives rapid decay in $|k| R^{-\eta-\epsilon/2}$.
Its constant coefficient is $2R^{-\eta}$.

## 3. Removing small and exceptional frequencies

On a smooth input rectangle and for a single rounding harmonic,
consider the error in replacing the divisibility test by $1/m$,
$$
 E_m(k)=\sum_{j,l}V_1(j/H)V_2(l/H)e(2kj/r)
            \big(\mathbf1_{m\mid N(j,l)}-1/m\big).
$$
The [constant mode](strip-typei-zero.md) already supplies a power
saving over $H^2$ for $k=0$, before multiplication by its coefficient.
For $k\ne0$ apply Poisson summation to the single class of $l$.
The zero frequency cancels up to a negligible smooth summation error.
For a nonzero frequency write it as $ga$ with $g$ its gcd with $m$,
and put $m=gf$. Then $(a,f)=1$. Before completing the $j$ sum,
the summand is
$$
 \frac H{gf}\widehat V_2(aH/f)
 e_f(3qa\overline4)
 \sum_j V_1(j/H)e(2kj/r)e_f(aj-a\bar q j^2).
$$
On each block $f\sim U$ truncate $|a|\le A$ by smooth decay, so
$U\ge H/(2R^\epsilon)$ is necessary. The discarded tails here
and below cost less than any prescribed negative power of $R$
after summation, since the Fourier weights allow integration by
parts with derivative cost $O_j(R^{j\epsilon/2})$.

The complement of $\mathcal A$ in $0<|a|\le A$ has
$O(R^{0.99})$ members for $\epsilon$ small. Indeed
$A\ll R^{1.009+\epsilon}$. A common divisor with $q$ at least
$R^{0.02}$ costs at most $O(A\tau(q)R^{-0.02})$ indices,
and multiples of $r$ cost $O(A/r)$. For the squarefull condition,
every squarefull integer is $u^2 v^3$ with $v$ squarefree. Thus
there are $O(\sqrt X)$ up to $X$ by summing over $v$, and their
reciprocals above $R^{0.04}$ sum to $O(R^{-0.02})$. Counting
multiples gives the desired estimate.

For each such fixed $a$ write
$$
 T_{a,f}=\sup_{I,\beta}
 \left|\sum_{j\in I}e_f(-a\bar q j^2)e(\beta j)\right|,
$$
where $I$ ranges over subintervals of $[4H,5H]$ and
$\beta\in\mathbb R$. As in
[the rectangle calculation](strip-balanced-i.md#2-divisibility-on-rectangles),
$$
 \sum_{\substack{f\sim U\\(f,q)=1}} T_{a,f}^2
             \ll R^{o(1)} H(U+H).
$$
Indeed after differencing at $1\le b\ll H$ and grouping by the
least residue $z$ of $2ab\bar q$ modulo $f$, the exceptional
identity $2ab=qz$ is impossible since $0<|2ab|\ll AH=o(q)$.
Partial summation costs $O(R^{\epsilon/2})$ for $V_1$.
Consequently Cauchy over $f$ bounds the contribution to
$\sum_m|E_m(k)|$ from all removed $a$ on this block by
$$
 R^{O(\epsilon)+o(1)}
 \frac{H R^{0.99}}{gU}\sqrt{UH(U+H)}
 \ll R^{O(\epsilon)+o(1)}\frac{R^{3.9885}}g .
$$
Summation over $g$ and dyadic blocks is harmless since
$M_r\asymp R^{3.997}$.

## 4. The remaining frequencies

For $a\in\mathcal A$ complete the $j$ sum modulo $f$ exactly as
in [the constant-mode proof](strip-typei-zero.md#1-reductions-and-the-completed-sums).
The twist $e(2kj/r)$ replaces $\widehat V_1(bH/f)$ by
$\widehat V_1((b-2kf/r)H/f)$. It leaves the complete Gauss sum
unchanged, with phase $3qa/4+q(a+b)^2/(4a)$ modulo $f$.
The cutoff $\Psi$ costs a negligible error by rapid decay.
Up to a unit factor depending only on $f,q$, the contribution for
this $g,f$ is therefore
$$
                    \frac{H^2}{gf\sqrt f}\,S_f(k).
$$
In the sum of absolute errors we may enlarge each dyadic block
to the whole interval $[U,2U)$. By (1) and Cauchy its cost is
$\ll H^2 R^{-\sigma/2}/g$. Since $\sigma/2>\eta$ this saves a
power relative to $M_r$ after summation over $g$, dyadic blocks
and rounding harmonics with their Fourier coefficients.

Finally take smooth nonnegative partitions on the two input intervals
at mesh $R^{-\epsilon/2}$ and set $V_i$ equal to $W_i$ times one
cell cutoff. There are $O(R^\epsilon)$ cell pairs. Choose $\epsilon$
sufficiently small in terms of the strict margins above. On each
cell the divisibility error just proved is measured against the
actual unrestricted smoothed weight on that cell divided by $m$.
Return to the positive weight $C^*$ before majorizing an endpoint
cell by its full divisible mass. As in
[the interval argument](strip-balanced-i.md#3-the-interval-maximum),
the total unrestricted mass in endpoint cells per $m$ is
$O(M_r R^{-\epsilon/2})$, since at each $j$ only
$O(HR^{-\epsilon/2}+1)$ values of $l$ occur there. The comparison
integral and the estimate of the unrestricted distribution in that
proof remain valid for $C^*$ since it is bounded, has period $r$
and its mean is $2R^{-\eta}+O(1/r)$ by bounded variation.
The total progression error is $O(D_* M_r/Y_r)$ before divisor
powers, still a power saving. Thus the interval maximum, the fixed
divisor weights and the change back to $C_r$ all preserve a power
saving, as claimed.
