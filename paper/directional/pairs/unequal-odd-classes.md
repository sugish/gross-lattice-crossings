# The optimal second term in prescribed odd classes

Use the [unequal-minimum maximum](unequal-sharp.md) $U(p)$ and put
$\Delta(p)=Cp^{3/4}-U(p)$, $D_0=4/(13\sqrt3)$.

**Proposition.** Fix $\alpha\in\{7,11,19,23\}$, any finite set $S$
of primes $\ell\ge5$ and signs $\epsilon_\ell\in\{1,-1\}$.
Under [Hypothesis H](https://doi.org/10.4064/aa-4-3-185-208)
there are infinitely many primes $p$ with

$$
 p\equiv\alpha\pmod{24},\qquad
 \left(\frac p\ell\right)=\epsilon_\ell\quad(\ell\in S),
 \qquad
 \frac{\Delta(p)}{\sqrt p}=D_0+O(p^{-1/8}).
$$

Thus $D_0$ is the lower limit even with these restrictions, by
the unconditional lower bound. Only the final simultaneous
prime-values step uses Hypothesis H.

**Proof.** Use $t=1$ in the [fourth-term construction](unequal-fourth.md).
Write $P=P_{1,D}$ and

$$
 G(T)=13T^4+2T^2-3,\qquad
 F(T)=48P(T)=G(T)^2+4(T+1-D)G(T)-12(T+1)^2.
$$

Take $(D,a)=(8,11)$ for $\alpha\equiv3\bmod8$ and $(12,7)$ for
$\alpha\equiv7\bmod8$. Start with $r=a+48n$. Then
$r\equiv3\bmod4$, $v=G(r)/12$ is an odd integer, and $m=r+1$
is divisible by four. Hence

$$
 P(r)=3v^2+(m-D)v-(m/2)^2\equiv 3-D\pmod8,
$$

since $mv\equiv(m/2)^2\bmod8$. In particular $P(a+48n)$ is an
integer polynomial, by expanding $F$ at $a$. Modulo three it is
$P(a)+F'(a)n$ with $F'(a)\equiv2(1+a(1-D))\equiv1\bmod3$
in both cases. Fix $n\bmod3$ to give $P(r)\equiv\alpha\bmod3$.

For each $\ell\ge5$, both nonzero quadratic signs of $P(r)$ occur
with $r\ne0\bmod\ell$. The short check below covers $\ell<73$.
For $\ell\ge73$ the polynomial $F$ cannot be a scalar times a square
over $\mathbb F_\ell$. Its leading coefficient is $13^2$, so such
a representation would give $F=(G+V)^2$ with $\deg V<4$.
Comparison of $F-G^2$ forces $\deg V=1$. Then

$$
 (2V-4(T+1-D))G=-12(T+1)^2-V^2.
$$

The right side has degree at most two, forcing $V=2(T+1-D)$,
but then its quadratic coefficient is $-16$. This contradiction
also excludes scalar squares for $P$. For the quadratic character
$\chi$ extended by zero at zero,
[Weil's bound, Theorem 3.7](https://people.cs.uchicago.edu/~laci/papers/span1.pdf#page=14)
gives $|\sum_{r\in\mathbb F_\ell}\chi(P(r))|\le7\sqrt\ell$
since there are at most eight distinct roots. If one sign were
absent on nonzero inputs, the absolute sum would be at least
$\ell-1-8-1=\ell-10>7\sqrt\ell$.

By the Chinese remainder theorem choose a progression
$r=b+144(\prod_{\ell\in S}\ell)j$ preserving the conditions at
two and three and realizing the chosen signs on nonzero inputs.
The polynomial product $rP(r)$ in $j$ has no fixed prime divisor.
Every prime dividing the step sees two units by construction.
For any other prime the progression runs through all residues,
so the sign argument again supplies a unit input and output.
The two integer polynomials have positive leading coefficients and
are irreducible over $\mathbb Q$ by the
[irreducibility theorem](unequal-irreducible.md) and linear substitution.
The local checks imply primitivity. Hypothesis H now gives infinitely
many simultaneous primes $r,P(r)$. Along them equation (1) of the
[fourth-term theorem](unequal-fourth.md) gives the asserted error.

**Small-prime check.** This uses $48F(r)=48^2P(r)$ so that the
quadratic signs agree. The output is `8 18` and `12 18`.

~~~python
from math import isqrt

def f(r, D):
    g = 13*r**4+2*r*r-3
    return g*g+4*(r+1-D)*g-12*(r+1)**2

for D in (8, 12):
    count = 0
    for l in range(5, 73):
        if any(l % i == 0 for i in range(2, isqrt(l)+1)):
            continue
        signs = {pow(48*f(r, D), (l-1)//2, l) for r in range(1, l)}
        if not {1, l-1} <= signs:
            raise ArithmeticError((D, l))
        count += 1
    print(D, count)
~~~
