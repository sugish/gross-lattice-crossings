# Dyadic prime counts with an exceptional character

Throughout, $Q$ tends to infinity through eight times odd
squarefree integers with $P^+(Q)\le K_0\log Q$ for fixed $K_0$. Write
$L=\log Q$. We use the short character sum and the log-free estimate
[(2) and (3) of the coset note](smooth.md).
All characters tested on the units modulo $Q$ are real. For analytic
arguments we take their primitive inducers, including $\zeta$ for the
principal character. No Riemann hypothesis is assumed.

## Statement

Fix $0<b<B$. For a coset $E=gH$ of the units modulo $Q$, suppose the
quotient by $H$ has exponent dividing two. Write $h$ for the index.
Uniformly in such $E$ and $Q^b\le x\le Q^B$ we obtain

$$
 \#\{x<p\le2x:p\bmod Q\in E\}
 =(1+o(1))\,\frac{x}{h\log x}\big(1-s_E x^{-\delta_1}\big)
 =x^{1-o(1)}. \tag{1}
$$

The exceptional term is omitted when there is no exceptional zero.
Otherwise write $\beta_1=1-\delta_1$ for that zero and $\chi_1$ for
the corresponding character. Then $s_E=\chi_1(g)$ if $\chi_1$ is
trivial on $H$, and $s_E=0$ otherwise. All uniformity assertions involving
Siegel's theorem are ineffective.

For the exception convention use
[Klurman, Mangerel and Teräväinen, Lemma 12.3](https://arxiv.org/pdf/1909.12280#page=58)
with parameter twice their large constant divided by $\log\log(10Q)$.
This is eventually below $0.001$ and $P^+(Q)$ is below the required
power of $Q$. There is a width $w\asymp(\log L)/L$ such that all zeros
with real part at least $1-w$ and height at most $Q$ in absolute value
are excluded except possibly one simple real zero of a real character.
Inducing characters only inserts Euler factors with zeros on $\Re s=0$.
The possible exception cannot come from $\zeta$, which has a pole at
one and no zero in a fixed punctured neighborhood of one.

## 1. Repulsion with an arbitrarily small exponent

Suppose the exception exists. For each fixed $\nu>0$ there are
$\eta_0,d_0,c_\nu>0$ such that every other nontrivial zero
$\rho_2=1-\delta_2+i\gamma$ of any of the primitive functions in question
with $0\le\delta_2\le d_0$ and $|\gamma|\le Q^{\eta_0}$ satisfies

$$
 \delta_1 L\ \ge\ c_\nu \exp(-\nu\delta_2 L). \tag{2}
$$

This includes other zeros of the exceptional function and zeros of
$\zeta$. The exponents $\eta_0,d_0$ may be very small. The proof below
uses the classical Deuring–Heilbronn power-sum method. The saving in the
exponent comes from estimating the number of nearby zeros in a disk of
small **fixed** radius by short character sums.

### A bound for the sum of squared inverse distances

Let $G$ be a product of $\zeta$ and at most three nonprincipal primitive
real Dirichlet functions of conductors dividing $Q$. Put $F(s)=(s-1)G(s)$.
For every sufficiently small fixed $\epsilon>0$ we can choose constants
$0<\alpha<1/8$ and $0<\eta_0<1$ so that at
$s_0=1+\alpha+i\tau$, $|\tau|\le Q^{\eta_0}$,

$$
 \sum_{F(\rho)=0}\frac{\alpha^2}{|s_0-\rho|^2}
 \le\epsilon\alpha L. \tag{3}
$$

The sum includes multiplicities and trivial zeros. To see the order of
choices, first take a large fixed $R$ and a small fixed $\kappa\in(0,1)$.
The proof of the character sum (2) in the coset note gives
$|\sum_{n\le u}\chi^*(n)|\ll_\kappa uQ^{-c}$ for $u\ge Q^\kappa$
for every nonprincipal primitive $\chi^*$ of conductor dividing $Q$,
by using its primitive estimate before the inclusion and exclusion.
We may take $0<c<1/4$. Next choose $\alpha$ so small that
$r=R\alpha<\min(1/8,c/16)$, and $\eta_0<\min(\kappa r,c/8)$.

On $|s-s_0|\le 2r$ split the series for $L(s,\chi^*)$ at $Q^\kappa$
and $Q^2$. Its first part is $O_r(Q^{2\kappa r})$. Partial summation
with the short sum in the middle and the period bound $Q$ on the tail
gives a combined error

$$
 \ll_{\kappa,r}(1+Q^{\eta_0})L
 (Q^{-c+4r}+Q^{-1+4r})=o(1).
$$

The integral formula for $\zeta(s)$ with the fractional part gives
$|(s-1)\zeta(s)|\ll(1+|s|)^2$ here. At the center each Euler product
has absolute value at least $1/\zeta(1+\alpha)$ and $|s_0-1|\ge\alpha$.
Jensen's formula with outer radius chosen in $(3r/2,2r)$
to avoid boundary zeros and inner radius $r$ therefore bounds the number
of zeros in $|s-s_0|\le r$ by
$O(\kappa r L)+O_{\kappa,r,\alpha}(1)$, with an absolute first constant.
Each contributes at most one to (3).

For the remaining nontrivial zeros put $s_1=1+r+i\tau$. The real-part
identity from the Hadamard product of each completed primitive function
gives

$$
 \sum_{\rho\ {\rm nontrivial}}\Re\frac{1}{s_1-\rho}
 \ll L+1/r.
$$

For clarity, complete each function, also multiplying by $s(s-1)$ for
$\zeta$. Its real logarithmic derivatives at zero and one are opposite
by the functional equation. Pairing $\rho$ with $1-\bar\rho$ in the
Hadamard product gives $\Re B=-\sum_\rho\Re(1/\rho)$ for the linear
exponential coefficient. This cancels the constant in the real
logarithmic derivative. The conductor and gamma terms cost $O(L)$, the Euler product
derivative costs at most $-\zeta'(1+r)/\zeta(1+r)=O(1/r)$, and for
$\zeta$ the pole terms cost $O(1/r)$. See the
[primitive Hadamard product and logarithmic derivative](https://people.math.harvard.edu/~elkies/M229.18/pnt_q.pdf)
and the local zero count in the coset note. Since $|s_1-\rho|\le
2|s_0-\rho|$ for these far zeros, each real part is at least
$r/(4|s_0-\rho|^2)$. The trivial zeros on the nonpositive real axis
contribute $O(\alpha^2)$ to (3) by their integral spacing. The total is

$$
 \ll (\kappa R+1/R)\alpha L+O_{\kappa,r,\alpha}(1)
$$

with an absolute coefficient on the growing term. Choose $R$ large
in terms of $\epsilon$, then $\kappa$ small in terms of $\epsilon,R$,
then $\alpha,\eta_0$ as above. Increasing the threshold for $Q$ proves
(3).

### Power sums

For a nonempty absolutely summable family $(z_j)$ with
$D=\max|z_j|>0$, put $M=\sum_j|z_j|/D$. For some integer
$1\le m\le41M$ we have

$$
 \Re\sum_j z_j^m\ge D^m/8. \tag{4}
$$

This is a version of the [Lagarias–Montgomery–Odlyzko power-sum
lemma, see Thorner and Zaman, Theorem 7.1](https://msp.org/ant/2017/11-5/ant-v11-n5-p04-p.pdf#page=38).
Here is an elementary proof. Set $u_j=z_j/D$, $u_1=e^{i\theta}$ after
relabeling, $K=\lceil40M\rceil$, $a_m=1-m/(K+1)$ and
$A(u)=\sum_{m=1}^K a_m\Re(u^m)$. Fejér positivity on the unit circle
and harmonicity give $A(u)\ge-1/2$ in the disk. Using the geometric
series also for $|u|<1/2$ gives $A(u)\ge-2|u|$. In

$$
 \sum_{m=1}^K a_m(1+\cos m\theta)\Re\sum_j u_j^m
$$

the first term indexed by $j$ contributes
$A(u_1)+A(1)/2+A(u_1^2)/2\ge K/4-3/4$.
Every other contribution is at least $-4|u_j|$. The result is at
least $K/8$ and the weights on $m$ sum to at most $K$, proving (4).

### Positivity and the exceptional term

Use stars for primitive inducers. If the target is a zero of $\zeta$
or $L(s,\chi_1^*)$, take $G=\zeta L(s,\chi_1^*)$. Otherwise take

$$
 G=\zeta L(s,\chi_1^*)L(s,\chi_2^*)L(s,(\chi_1\chi_2)^*),
$$

where $\chi_2$ is the target character. The logarithm of $G$ has
nonnegative Dirichlet coefficients. At an unramified prime the factor
for power $j$ is $(1+\chi_1^*(p)^j)(1+\chi_2^*(p)^j)$ in the four-factor
case. If exactly one character ramifies, its product with the other
ramifies. If both ramify, only the product can still contribute besides
$\zeta$. Thus the coefficient stays nonnegative. The two-factor case is
immediate.

Set $\sigma=1+\alpha$. For $s=\sigma,\sigma+i\gamma$ form the concatenated
family $z=(\alpha/(s-\rho))^2$ over all zeros of $F=(s-1)G$, deleting
the exceptional zero once at each point. Use both copies even if
$\gamma=0$. For every $m\ge1$,

$$
 \Re\sum z^m\le
 \Re\sum_{s=\sigma,\sigma+i\gamma}
 \alpha^{2m}\big((s-1)^{-2m}-(s-\beta_1)^{-2m}\big)
 \le4m\delta_1/\alpha. \tag{5}
$$

Indeed $F$ is entire of order at most one, so differentiating its
Hadamard product $2m$ times logarithmically gives the absolutely
convergent sum over all zeros, with any zero at zero included.
The real part of the sum of the $2m$-th derivatives of $\log G$ at
the two points is nonnegative by $1+\cos(\gamma\log n)\ge0$.
This gives the first inequality after division by $(2m-1)!$.
Integrate the derivative of $(s-u)^{-2m}$ for $\beta_1\le u\le1$
to get the second.

Take $d_0=\alpha$. The target contributes
$(1+\delta_2/\alpha)^{-2}\ge1/4$ to the family. Hence (3) at both
points gives $M\le8\epsilon\alpha L$. Equations (4) and (5) give,
for some $m\le328\epsilon\alpha L$,

$$
 \tfrac18\exp(-656\epsilon\delta_2 L)
 \le \tfrac18 D^m\le4m\delta_1/\alpha\le1312\epsilon\delta_1 L.
$$

Taking $656\epsilon\le\nu$ proves (2).

## 2. Summing the remaining zeros

Put $\lambda=\min(1,\delta_1 L)$ in the exceptional case and
$\lambda=1$ otherwise. The
[Siegel bound for a real zero](https://people.math.harvard.edu/~elkies/M259.02/free_q.pdf#page=5)
at conductor dividing $Q$ gives $\lambda\gg_\xi Q^{-\xi}$ for
every fixed $\xi>0$. See also [Thorner and Zaman, (1.2)](https://arxiv.org/pdf/2108.10878#page=2).
If the zero is outside the narrower range $\delta_1<1/(13\log(3Q))$,
then $\lambda$ already has a positive absolute lower bound. We must save $o(\lambda)$ in the normalized
explicit formula. A bare prime number theorem for the principal
character would not suffice for this step.

Use (2) with $\nu=b/4$ and the coset note's density estimate with
$a=b/4$. After decreasing $\eta>0$ and $r_0>0$ if necessary, we have
for $0\le r\le r_0$

$$
 \#\{(\chi,\rho):\Re\rho\ge1-r,\ |\Im\rho|\le Q^\eta\}
 \ll_b Q^{ar}, \tag{6}
$$

now **including the principal character**, with all zeros nontrivial.
In fact [Pintz, Corollary 1, (2.10)](https://arxiv.org/pdf/1804.05552#page=3)
gives $N(1-r,T)\ll T^{4r}$ for $\zeta$ when $r\le1/8$ and $T\ge3$.
Take $r_0\le\min(1/8,d_0)$ and $\eta\le\min(1,\eta_0,a/4)$.

Fix $f$ real, smooth and compactly supported in $(0,\infty)$, with Mellin
transform $\widehat f(s)=\int f(t)t^{s-1}dt$. For the zeros counted
in (6) at $r_0$, excluding $\beta_1$ if present, let $u$ be the
smallest value of $(1-\Re\rho)L$. If there are none, skip this sum.
Otherwise $u\ge wL\to\infty$. Partial summation in (6), using
$x\ge Q^b$, gives

$$
 \sum_{\rho\ {\rm remaining\ near\ one}}
 |\widehat f(\rho)x^{\rho-1}|
 \ll_{b,B,f}e^{-(b-a)u}=o(\lambda).
$$

Indeed one can sum over $u+j\le(1-\Re\rho)L<u+j+1$ for integers
$j\ge0$, capping the upper endpoint at $r_0L$. In the exceptional
case (2) gives $\lambda\gg_b e^{-\nu u}$ and $b-a>\nu$.

All other nontrivial zeros cost $O_{b,f}(Q^{-c_1})$ for some
$c_1>0$ after summing over all real characters. As in the coset note,
use the decay $\widehat f(s)\ll_f(1+|\Im s|)^{-2}$ in the closed
critical strip, the unit-interval zero count, and $Q^{o(1)}$
characters. The two contributions are
$Q^{o(1)}(Q^{-\eta}+Q^{-br_0})$. Siegel's bound absorbs both.

## 3. Returning to the dyadic count

Apply [Helfgott, Lemma 4.1, (4.1)–(4.3)](https://arxiv.org/pdf/1305.2897#page=31)
at zero additive frequency to each primitive inducer, including conductor
one. The weight vanishes near zero, so the term involving its value
at zero vanishes. The remaining errors per character, including omitted
prime powers on induction, are
$O_f(1+L/\sqrt x+\omega(Q)\log(2x))$. After summing and dividing
by $x$, these are $o(\lambda)$. Character orthogonality now gives

$$
 \frac h x\sum_{n\bmod Q\in E}\Lambda(n)f(n/x)
 =\widehat f(1)-s_E x^{-\delta_1}\widehat f(1-\delta_1)+o(\lambda).
$$

The exceptional sign is the coefficient of $\chi_1$ in $h\mathbf1_E$.
Since $\delta_1\le w=o(1)$,
$\widehat f(1-\delta_1)-\widehat f(1)=O_f(\delta_1)=o(\lambda)$.
The factor $1-s_E x^{-\delta_1}$ is at least
$(1-e^{-b})\lambda$ by concavity. Thus the error is relative to
the possibly diminished main term.

Take fixed nonnegative smooth lower and upper approximations to
$\mathbf1_{(1,2]}$ with integrals arbitrarily close to one. Apply
the last estimate first with these weights fixed, then let their
integral errors tend to zero. The prime powers with exponent at least
two cost $O(\sqrt x\log^2 x)=o(x\lambda/h)$ because
$h=Q^{o(1)}$. On $(x,2x]$ the weight $\log p$ is uniformly
$(1+o(1))\log x$. This proves (1).

## Formal checks and use

[FejerPower](../../../lean/GrossCrossings/Directional/FejerPower.lean),
[FejerBound](../../../lean/GrossCrossings/Directional/FejerBound.lean) and
[FejerInfinite](../../../lean/GrossCrossings/Directional/FejerInfinite.lean)
give the power-sum estimate for summable families. The formal proof
uses a stronger radial bound and also permits 17 in place of 41.
[DHNumeric](../../../lean/GrossCrossings/Directional/DHNumeric.lean)
checks the deduction of (2) from the mass and positivity inputs,
including the two heights. The character estimates, analytic identities
and zero counts are paper arguments. See [the application to the
lower edge](all-primes.md).
