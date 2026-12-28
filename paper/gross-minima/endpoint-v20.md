# Positive high-frequency variance at the endpoint

At $\alpha=2/7$ a sufficiently localized smooth test has positive
variance over the integers even after all small denominators have been
removed. This concerns the actual coefficients, including interference
between different minors. The proof uses positivity of the original
count and a bound on the low frequencies.

## Statement

Use the primitive blocks, parity and intervals of the
[distinct-minor reduction](diagonal-v20.md), with a fixed box $\Omega$
of positive volume and fixed subdivision parameter. At the endpoint
$$
 R=(2\inf I)^{1/3},\quad h=(\inf I)^{-2/7},\quad
 H=Rh,\quad U=R\sqrt h,\quad T=H^2U,\quad N=RU^2 .
$$
In particular $Th=2$, $H\asymp R^{1/7}$ and $U\asymp R^{4/7}$.
Fix $0<\tau<1/3$ and put $Q=U^2H^\tau$.
Let $F_\phi(n)$ be the weighted congruence count in §1 of that note
and $G_\phi$ its Fourier sum over reduced denominators $d>Q$.
Write $\mathbb E_I$ for the uniform average over $I\cap\mathbb Z$
and $\operatorname{Var}_I G=\mathbb E_I|G-\mathbb E_I G|^2$.

**Proposition.** There is a constant $C$ independent of the test such
that for every fixed nonnegative $\phi\in C_c^\infty(\mathbb R^2)$,
uniformly over the intervals as $P\to\infty$,
$$
 \sqrt{\operatorname{Var}_I G_\phi}
 \ \ge\ \left(\frac{|\Omega|}{14\zeta(3)}
              \int_{\mathbb R^2}\phi^2\right)^{1/2}
          -C\int_{\mathbb R^2}\phi-o_\phi(1).
 \tag{E1}
$$
For example, take $\phi(v)=\psi(v/\varepsilon)$ for a fixed nonzero
nonnegative smooth bump $\psi$. The first term scales as $\varepsilon$
and the second as $\varepsilon^2$. Choose $\varepsilon>0$ sufficiently
small **before** taking the limit. The variance is then bounded away
from zero on every interval.

## Proof

Put $m=|I\cap\mathbb Z|\asymp N$ and $c_\Omega=|\Omega|/(14\zeta(3))$.
For each block of minor $D$ and each allowed vector, the condition on
$n$ singles out one residue modulo $D$. It occurs $m/D+O(1)$ times.
As $D/m\ll H^{-1}$, for either $\xi=\phi$ or $\xi=\phi^2$ we obtain
$$
 \mathbb E_I F_\xi=M_0(\xi)(1+O(H^{-1})),\qquad
 M_0(\xi)=c_\Omega\int\xi+o_\xi(1).
$$
The constant-term calculation in [§3](diagonal-v20.md#3-the-constant-and-very-small-denominators)
uses only $H,U\to\infty$ by powers and $h\to0$ by a power.
Pointwise $F_\phi^2\ge F_{\phi^2}$ by nonnegativity, so
$\|F_\phi\|_{2,I}\ge(c_\Omega\int\phi^2)^{1/2}-o_\phi(1)$.

For the subtraction take $0<\eta<1/700$, $z=R^{\eta/10}$, and write
$F_\phi=L+M+G_\phi$, splitting at $z$ and $Q$, with the constant in $L$.
Use the weight $w$ of [(5)](diagonal-v20.md#4-an-exact-spacing-identity)
and the probability average
$$
 \mathbb E_w f=(8N)^{-1}\sum_{n\in\mathbb Z}w(n-n_0)f(n).
$$
Its mass is one by (5), and $\|f\|_{2,I}\ll\|f\|_{2,w}$
since $w\gg1$ on $I$. The estimates in
[§5](diagonal-v20.md#5-removing-every-repeated-fraction) give
$\|M\|_{2,w}=o_\phi(1)$ also at this endpoint. Indeed the squared
norm is bounded up to a factor $R^{o(1)}$ by
$z^{-1}+H^{-1}+H^{3\tau-1}(1+H^2/U)$, which tends to zero by a power.

For $1<d\le z$, let $T_d$ count the blocks with $d\mid D$.
Write $\tau_0(d)$ for the divisor count. For each $a,u$ there are
$O(1+H\gcd(a,d)/d)$ choices of $b$, and
$\sum_a\gcd(a,d)\ll H\tau_0(d)$ by summing over divisors of $d\le H$.
Thus $T_d\ll T\tau_0(d)/d$ with no $R^{o(1)}$ loss.
By the residue-class estimate in §3 and the
[complete Gauss sum](return-haar-v19.md#2-the-low-frequencies-cancel-at-primes),
each combined coefficient at $j/d$ has leading term bounded by
$$
 \frac h4\left(\int\phi\right)T_d d^{-1/2}.
$$
The sum of absolute errors over all these frequencies is
$O_\phi(Th z^2(h+z/U))=o_\phi(1)$.
Distinct reduced fractions in $L$ are separated by at least
$z^{-2}>1/(8N)$, so (5) gives exact orthogonality. Including the
constant term and using at most $d$ frequencies per denominator,
the squared $L^2(\mathbb E_w)$ norm of the leading terms is at most
$$
 C_1 (\textstyle\int\phi)^2
 \left(1+\sum_{d\ge2}\frac{\tau_0(d)^2}{d^2}\right)
$$
with $C_1$ independent of $\phi$. The series converges by the divisor
bound. Hence $\|L\|_{2,I}\le C\int\phi+o_\phi(1)$.

Finally $\mathbb E_I L=M_0(\phi)+o_\phi(1)$. Each nonconstant
exponential has interval average $O(z/m)$ by the geometric sum,
and the $O(z^2)$ coefficients are individually $O_\phi(Th)$.
Together with the estimates for $M$ and $F_\phi$ this gives
$\mathbb E_I G_\phi=o_\phi(1)$. The reverse triangle inequality for
$G_\phi-\mathbb E_I G_\phi=F_\phi-L-M-\mathbb E_I G_\phi$ proves (E1).

## Scope

For the localized tests above, $\mathbb E_w|G_\phi|^2/(Th)^2$ also
stays bounded away from zero by interval comparison. Each frequency
has distance at least $1/D>1/(8N)$ from zero for large $R$, so
$\mathbb E_w G_\phi=0$ exactly. In the notation of (7)–(8) this second moment
is the **sum** of the diagonal and the signed correlation, divided by
$(Th)^2$. The lower bound leaves the sign of the correlation open.

The residue counts in the proof average over all integers. Restricting
to primes removes that input. A positive second moment alone can also
be concentrated on a sparse set. This argument yields neither a lower
bound for the variance on primes nor a limiting distribution there.
