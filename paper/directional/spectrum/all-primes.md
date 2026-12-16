# How often the maximum approaches one sixth

Use $Z_p=B(p)/p$ and $t_n=(1+1/n)/6$. For fixed $C>0$ put

$$
 A_C(X)=\#\{p\le X:(Z_p-1/6)\log p<C\},\qquad
 U_C(X)=\frac{\log(X/A_C(X))\log\log X}{\log X},
 \qquad a_C=\frac{17\log2}{24C}.
$$

The [earlier counting argument](windows.md) gives $\liminf U_C=a_C$.
Here we give an all-interval estimate, and identify the possible
difference between the two limits in terms of real zeros. The first
two results below use classical analytic inputs. A separate corollary
makes explicit what changes with a uniform zero gap.

## Theorem

For **every** fixed $C>0$, as $X\to\infty$,

$$
 A_C(2X)-A_C(X)=X^{1-o(1)}.
 \tag{1}
$$

For $n>20$ let $S_n$ consist of $5,11,31,59,79$ and the primes of
[$A_n$ in the finite-size test](rate.md), with inclusive endpoints.
Write

$$
 R_n=24\prod_{q\in S_n}q,\qquad N_n=|S_n|-5,\qquad
 E_n=\sup\left(\{0\}\cup
 \left\{\log\frac1{n(1-\beta)}:
 \begin{array}{c}
 0<\beta<1,\ L(\beta,\chi)=0,\\
 \chi\text{ real primitive nonprincipal},\
 \operatorname{cond}(\chi)\mid R_n
 \end{array}\right\}\right).
$$

Then, in the extended reals,

$$
 \limsup_{X\to\infty}U_C(X)
   = a_C+\frac1{6C}\limsup_{n\to\infty}\frac{E_n\log n}{n}.
 \tag{2}
$$

All finite intermediate values between the lower and upper limits
are cluster values. In particular convergence for one $C$ is equivalent
to convergence for every $C$, and to $E_n=o(n/\log n)$.

## 1. Which zeros can decrease the count?

The common conditions of the two [branches](windows.md#uniform-residue-criterion)
pick out precisely the **square subgroup** of the units modulo $R_n$.
In fact, $(-6/q)=+1$ at all five fixed primes, and $-1$ at the four
classes $13,17,19,23\bmod24$ in the moving test. Thus $(p/q)=+1$
throughout $S_n$. The squares of units modulo 24 form the trivial group.
The index is $h_n=2^{8+N_n}$. The first branch, sufficient on its own,
adds $(p/7)=-1$ and has index $2h_n$ modulo $7R_n$.

By the fixed progression prime number theorem,

$$
 \log R_n\sim 17n/4,\qquad N_n\sim17n/(4\log n).
$$

Siegel's bound gives $E_n=o(n)$, by first taking an arbitrary fixed
positive exponent in the conductor bound and then letting it decrease.
For $\log x\sim6Cn$, the number of primes in $(x,2x]$ in **either**
the common subgroup or the sufficient first branch is

$$
 \asymp_C \frac{x\exp(-E_n)}{h_n\log x}.
 \tag{3}
$$

Indeed both moduli satisfy the [dyadic coset theorem](repulsion.md).
The real characters at issue descend to the quotient by squares. If
$E_n>0$, a real zero with $\delta=1-\beta=e^{-E_n}/n<1/n$ is within
the exceptional region for **both** moduli, whose widths are
$\asymp(\log n)/n$. Uniqueness applies after induction. Its character
is positive on both sets. The factor $1-\exp(-\delta\log x)$ is
comparable to $e^{-E_n}$. If $E_n=0$, an exceptional character of
conductor dividing $R_n$ has $\delta\ge1/n$, so the factor stays
bounded below. An exceptional character involving 7 is negative
on the first branch, giving a factor between one and two. This
explains why 7 does not enter (2).

## 2. The two bounds

For (1), take $m=\lceil\log(2X)/(6C)\rceil$. The first branch at
$m$ implies the strict inequality throughout the interval, since
$X>(36m+1)^4$ eventually. Its count in (3) is $X^{1-o(1)}$.
Using $(X/2,X]$ instead and $m=\lceil\log X/(6C)\rceil$ gives

$$
 \log(X/A_C(X))\le N_m\log2+E_m+O_C(\log m).
$$

This proves the upper bound in (2). Conversely put

$$
 H_n=E_n+2N_n+(\log n)^2=o(n),\qquad X_n=\exp(6Cn+H_n).
$$

For $\exp(6Cn)<p\le X_n$ the target implies $Z_p<t_n$, hence the
common square conditions. Apply (3) on consecutive descending dyadic
intervals from $X_n$ until the lower endpoint first reaches or goes
below $\exp(6Cn)$. Uniformly in this sum $\log x\sim 6Cn$.
Summing the geometric series gives

$$
 A_C(X_n)\le e^{6Cn}+O_C\left(\frac{X_n e^{-E_n}}{n\,2^{N_n}}\right).
$$

The first term is negligible by the choice of $H_n$. Thus
$\log(X_n/A_C(X_n))\ge N_n\log2+E_n-O_C(\log n)$.
Since $\log X_n\sim6Cn$, this proves the reverse bound even for an
infinite upper limit. On integer arguments the change in $U_C$
at one step tends to zero, since $A_C$ increases by zero or one
and tends to infinity. Interpolation to real arguments costs $o(1)$.
Crossing any fixed intermediate value now proves the cluster assertion.

## 3. Consequences of a uniform gap

Suppose every real zero as above at sufficiently large conductor $d$
satisfies $(1-\beta)\log d\ge c$ for some absolute $c>0$.
Small conductors can be absorbed by decreasing $c$.
Since $\log d\le\log R_n\le 5n$ eventually, $E_n\le\max(0,\log(5/c))$.
Consequently

$$
 \boxed{\displaystyle A_C(X)
  =X\exp\left[-(a_C+o(1))\frac{\log X}{\log\log X}\right].}
 \tag{4}
$$

This input is precisely of the strength supplied by the recent preprints
[Banks, Theorem 1.1](https://arxiv.org/pdf/2610.15483#page=2),
[Kerr, Theorem 1](https://arxiv.org/pdf/2610.21099#page=1)
or [Guo, Theorem 1.1](https://arxiv.org/pdf/2610.30476#page=2).
See also the [OpenAI statement](https://github.com/openai/math/blob/main/preprints/Uniform-exclusion-of-Landau-Siegel-zeros-October-1-2026/build/paper.tex#L62-L68).
These are external inputs. We make the dependency explicit so (1)–(2)
can be checked separately. For (4) alone one can retain the one real
zero in the [smooth-modulus proof](smooth.md) and use its absolute
$o(1)$ error, since the main factor is now bounded below for fixed $C$.
A constant gap in units of $1/\log d$ need not make that factor tend to
one. For a **relative** asymptotic without the factor see
[the half-plane version](half-planes.md).

[CountInterval](../../../lean/GrossCrossings/Directional/CountInterval.lean)
checks the intermediate-value argument under counting hypotheses.
[GapTransfer](../../../lean/GrossCrossings/Directional/GapTransfer.lean)
checks the real-zero weight estimates given the external zero bounds.
The analytic prime estimates and the external theorems are not proved
by those modules.
