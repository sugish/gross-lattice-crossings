# Two smooth tests at the prime endpoint

At $\alpha=2/7$, two fixed smooth tests cannot both have vanishing
high-frequency error on the primes. A fixed restriction on the binary
block also gives a lower bound **after subtracting the sample mean**.
The two assertions concern different statistics.

## Statement

Use the [primitive box count](diagonal-v20.md#1-parameters-and-coefficients)
with a fixed positive-volume box $\Omega$, a fixed parity of $v$, and
the intervals partitioning $(P,2P]$. On each interval use the
[endpoint scales](endpoint-v20.md#statement), so $Th=2$. For a test
$\xi$, let $F_\xi$ count the solutions of $2p+Q_C(v)\equiv0\bmod D$
with weight $\xi(v/U)$. Let $G_\xi$ be its Fourier sum at reduced
denominators $d>Q=U^2H^\tau$, with $0<\tau<1/3$ fixed. Both functions
use the parameters of the interval containing $p$.

Average uniformly over **all primes** $P<p\le 2P$, writing
$\mathbb E_P$ for this average and
$\operatorname{Var}_P X=\mathbb E_P|X-\mathbb E_P X|^2$.
For a nonzero nonnegative $\phi\in C_c^\infty(\mathbb R^2)$ put
$$
 \mathbf F=(F_\phi,F_{\phi^2}),\qquad
 \mathbf G=(G_\phi,G_{\phi^2}),\qquad
 (A,B)=\frac{|\Omega|}{14\zeta(3)}\left(\int\phi,\int\phi^2\right).
$$
Assume $A^2<B$. This holds for $\phi(v)=\psi(v/\varepsilon)$ with
any fixed nonzero nonnegative smooth compactly supported $\psi$ and
sufficiently small **fixed** $\varepsilon$, since both integrals scale
as $\varepsilon^2$. For $0<c\le1$ define $r(c)>0$ by
$$
 (cA+r(c))^2=cB-r(c).
$$

**Proposition.** For the full box,
$$
 \liminf_{P\to\infty}\mathbb E_P
       \big(|G_\phi|^2+|G_{\phi^2}|^2\big)\ \ge\ r(1)^2 .
 \tag{P1}
$$
For the second assertion restrict the blocks, before taking Fourier
coefficients, to
$$
 a\equiv b\equiv-1,\qquad u\equiv\pm1\pmod3 .
$$
Use superscript $(3)$ for these restricted counts and sums. Then
$$
 \liminf_{P\to\infty}\left(\operatorname{Var}_P G_\phi^{(3)}
               +\operatorname{Var}_P G_{\phi^2}^{(3)}\right)
        \ \ge\ \tfrac14 r(2/13)^2 .
 \tag{P2}
$$

## Proof

For either family the two counts $x,y$ at any prime satisfy $x^2\ge y$
by expansion and nonnegativity. Hence
$$
 \|(x,y)-c(A,B)\|_2\ge r(c).
 \tag{P3}
$$
Indeed a smaller distance would imply $x^2<(cA+r(c))^2=cB-r(c)<y$.
The positive root exists and is unique since $(cA)^2<cB$.

We claim the following approximations in the prime sample, with
$\mathbf m=(A,B)$ and $J(p)=\mathbf1_{\{p\equiv2\bmod3\}}$.
$$
 \mathbf G=\mathbf F-\mathbf m+o_{L^2(P)}(1),\qquad
 \mathbf G^{(3)}=\mathbf F^{(3)}-\tfrac{2}{13}J\mathbf m
                      +o_{L^2(P)}(1).
 \tag{P4}
$$
Here $L^2(P)$ uses $\mathbb E_P$. Take $0<\eta<1/700$,
$Y=R^\eta$ and $z=R^{\eta/10}$. The range $z<d\le Q$ saves a power
in mean square over the integers of each interval by the
[endpoint estimate](endpoint-v20.md#proof). Its proof uses upper bounds
on block and collision counts, valid also for the restricted family.
Summing over the partition and restricting this nonnegative squared
error to primes costs only $O(\log P)$ by the prime number theorem.
For $d\le z$ the [complete-cell calculation](diagonal-v20.md#3-the-constant-and-very-small-denominators)
gives $\mathbf m+o(1)$ uniformly at primes for the full family.

Here are the changes for the restriction. The constant is
$\mathbf m/13+o(1)$ because the allowed triples occupy two of the
$3^3-1$ nonzero classes modulo three, each of equal density by the
same content sieve and the Chinese remainder theorem. For $1<d\le z$
the leading block coefficient uses the
[normalized Gauss sum](return-haar-v19.md#2-the-low-frequencies-cancel-at-primes)
$B_C(j,d)$, proportional to the Jacobi symbol $(j/d)$ on units.
If $q^2\mid d$ for a prime $q$, translating $j$ by $d/q$ preserves
the units and this symbol, while multiplying $e_d(jp)$ by
$e_q(p)\ne1$. The sum over $j$ vanishes. For squarefree $d$ with
a prime factor other than three, scale all three block entries by a
unit equal to $1$ modulo three and of Jacobi symbol $-1$ modulo $d$.
Such a unit exists by the Chinese remainder theorem. It preserves the
allowed classes and negates $B_C(j,d)$. This cancellation takes place
on complete cells of period $2r\operatorname{lcm}(3,d)$ for the
remaining content divisors $r\le Y$ coprime to $6d$. The period grows
by at most a factor of three, so the boundary and sieve errors in the
complete-cell calculation still save a power.

Every selected block has $3\mid D$ and
$Q_C(v)\equiv-(x+uy)^2\bmod3$ for $v=(x,y)^t$.
Combining $d=1,3$ multiplies the restricted constant by
$$
 3\,\Pr_{v\bmod3}\big((x+uy)^2=2p\bmod3\big)=2J(p)
$$
by orthogonality, proving (P4). If $J=0$ the same congruence rules out all vectors,
so $\mathbf F^{(3)}=0$ on that class.

Equation (P1) follows from (P3), (P4) and the triangle inequality.
For (P2) put $\mathbf X=\mathbf F^{(3)}-(2/13)J\mathbf m$.
This vector vanishes on $J=0$ and has norm at least $r(2/13)$ on
$J=1$. For two independent draws $p,p'$ from the prime sample,
$$
 \mathbb E_P\|\mathbf X-\mathbb E_P\mathbf X\|_2^2
 =\tfrac12\mathbb E_{p,p'}\|\mathbf X(p)-\mathbf X(p')\|_2^2
 \ge \Pr(J=0)\Pr(J=1)\,r(2/13)^2 .
$$
Both proportions tend to $1/2$ by the
[prime number theorem in fixed progressions](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/fixed%20progressions.pdf#page=2)
on the whole dyadic interval. Centering contracts the $L^2$ norm, so
(P4) and the triangle inequality give (P2).

The main term in (P1) is prescribed by the low frequencies. Its
agreement with the empirical mean of the counts is unknown here.
In (P2) the subtraction depends on the residue of the prime. Neither
bound gives a positive empirical variance for the original unrestricted
counts, a limiting law for Gross lattices, or a prime analogue of the
single-test [integer variance bound](endpoint-v20.md).
