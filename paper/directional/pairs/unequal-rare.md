# How often can unequal minima approach the upper curve?

Use the [upper curve](unequal-third.md) and the
[fourth-term notation](unequal-fourth.md). Thus $U(p)$ is the
largest first primitive excess over ordered pairs with unequal
minima, $x=\lambda p^{1/8}$ and

$$
 E_p=Cp^{3/4}-D_0\sqrt p-U(p),\qquad
 J_p=\frac{E_p-(11/6)x^3}{x^2}.
$$

**Theorem.** Put $R=P^{1/8}$ and count primes $P<p\le2P$.
Uniformly for $1\le A,B\le R$,

$$
 \#\{p:E_p\le Ax^3\}\ll \frac{A^3R^2}{(\log R)^2}, \tag{1}
$$

$$
 \#\{p:J_p\le B\}\ll \frac{BR}{\log R\,\log(2B)}. \tag{2}
$$

For each **fixed** real $B$ there is a stronger estimate

$$
 \#\{p:J_p\le B\}\ll_B \frac{R}{(\log R)^2}. \tag{3}
$$

All three are unconditional. In particular, by dyadic summation the
counts up to $X$ for fixed positive $A,B$ are respectively
$O_A(X^{1/4}/(\log X)^2)$ and $O_B(X^{1/8}/(\log X)^2)$.
The dependence on $B$ in (3) need not be uniform. We do not infer
that prime inputs occur infinitely often on any one branch.

## 1. Averaging the modulus

Write $G(T)=13T^4+2T^2-3$ and $d(r)=G(r)/3$ as in the
[fourth-term proof](unequal-fourth.md). We use

$$
 \sum_{\substack{3<r\le Y\\r\ \mathrm{prime}}}
 \frac{d(r)}{\varphi(d(r))}\ll\frac Y{\log Y}.
 \tag{4}
$$

Indeed the summand is at most

$$
 3\sum_{\substack{a\mid d(r)\\(a,6)=1}}\frac{\mu^2(a)}{\varphi(a)}.
$$

For squarefree $a\le\sqrt Y$ coprime to six, $G(r)=0\bmod a$
restricts $r$ to at most $4^{\omega(a)}$ reduced residues. At
every prime dividing $a$, $G$ is nonzero as a polynomial and has
nonzero constant term. By
[Brun–Titchmarsh, Montgomery and Vaughan, Theorem 2](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3)
on $(1,Y]$ with $Y-1>a$ for large $Y$, the contribution is

$$
 \ll \frac Y{\log Y}\sum_{a\ge1}
 \frac{\mu^2(a)4^{\omega(a)}}{\varphi(a)^2}
 \ll \frac Y{\log Y}.
$$

The Euler factors are $1+4/(\ell-1)^2$. For larger squarefree
divisors use $\varphi(a)\ge\sqrt a$ when $(a,6)=1$. Their
contribution per $r$ is at most $3Y^{-1/4}\tau(d(r))\ll Y^{-1/8}$
by the elementary divisor bound $\tau(n)\ll n^{1/32}$. This proves
(4).

## 2. The third term and a moving fourth term

For uniformity, suppose (1) fails by an unbounded factor along
some sequence $P\to\infty$. Pass to a subsequence with $A/R$
convergent. If its limit is positive, the condition implies
$Cp^{3/4}-U(p)\ll\sqrt P$. The
[earlier gap count, equation (3)](unequal-sharp.md) gives
$O(R^5/(\log R)^2)$ primes, a contradiction. It remains to take
$A=o(R)$.

For any maximizing pair counted here, $E_p=o(\sqrt p)$ by the
[square-root bound](unequal-sharp.md#the-upper-endpoint-for-unequal-minima).
Thus [isolation, Section 1](unequal-isolation.md#1-equality-at-the-next-order)
and [the rounding argument](unequal-third.md#1-the-cost-of-the-final-rounding)
apply with $r\asymp R$ prime, $k=r^2$, $d=d(r)$, $W=k-1$,
$b=(4k-1)/3$ and $m,D=o(k)$ as there. Although (4) of the
upper curve proof can be stronger than our assumption, its
equations (5)–(10) use only $E_p=o(\sqrt p)$ and the resulting
isolation parameters. In particular

$$
 \begin{aligned}
 E_p&\ge km-20k/39+o(k),\\
 E_p&\ge (b-k)(D-m)+bm^2/d+d\delta(1-\delta)-20k/39+o(k).
 \end{aligned}
$$

Since $m\ge0$, $D>0$, $b-k\asymp R^2$, $d\asymp R^4$ and
$0\le\delta\le1/2$, these bounds give

$$
 m,D\ll AR,\qquad \delta\ll A/R.
$$

Equation (7) there yields an integer $n$ with
$|m-nr-mW/d|=2r\delta$. Thus

$$
 m=nr+t,\qquad |n|,|t|\ll A
$$

for an integer $t$, since $mW/d\ll A/R$.
These estimates hold uniformly on this subsequence. Otherwise
selecting a violating prime at each step would contradict the
same argument on that sequence of primes.

Fix $r,n,t$. Equation (5) there gives, with $q=d/4$ an integer
and $m$ even,

$$
 p=3q^2+(m-D)q-(m/2)^2.
 \tag{5}
$$

More generally when $1\le D\ll H$ with $1\le H\ll R^2$, this puts
$p$ in a single residue class modulo $q$ in an interval of length
$O(Hq)$. The class must be reduced if there is such a prime since
$p>q$. Enlarge to length $\asymp Hq$ and at least $2Hq>q$,
keeping a positive starting point since $Hq\ll R^6=o(P)$ and
we count only $p>P$. We obtain by Brun–Titchmarsh

$$
 \#\{p\text{ in (5)}\}
 \ll \frac H{\log(2H)}\frac{q}{\varphi(q)}
 \le \frac H{\log(2H)}\frac{d}{\varphi(d)}.
$$

Use $H=AR$, sum over $O(A^2)$ choices for $(n,t)$ and apply (4)
to the primes $r\asymp R$. This gives (1), contradicting the
hypothetical sequence.

For (2) use the same subsequence argument with $B/R$. A positive
limit is covered by (1) with a fixed $A$ since $x\asymp R$.
For $B=o(R)$ the threshold is $E_p\le(11/6+o(1))x^3$.
As in [the two discrete minimizations](unequal-third.md#2-two-discrete-minimizations),
$n,t$ are bounded and

$$
 \frac{E_p}{r^3}\ge
 \max\left(n,\frac{13}6|t|-\frac n3\right)+O(1/r).
$$

The same parity conditions hold. Since $x^3=r^3+O(r)$, only
$n=1$ and $t=\pm1$ remain. Equation (11) there, valid with
$D=O(r)$, gives $J_p\ge D/3-O(1)$ and hence $D\ll B$.
Apply the estimate following (5) with $H=B$ and sum by (4).
This gives (2).

## 3. Sieve for a fixed fourth term

For fixed $B$ the [finite list](unequal-fourth.md#2-exhaustion-at-bounded-fourth-term)
leaves only finitely many $(t,D)$, with $p=P_{t,D}(r)$ prime and
$r\equiv-t\bmod4$ prime. Split $r=48n+a$ over **all** reduced
residue classes modulo $48$ with the required sign modulo four.
As $4\mid d(a)$ and $4\mid a+t$, the two polynomials

$$
 48n+a,\qquad P_{t,D}(48n+a)
$$

have integer coefficients. A fixed prime divisor of their product
allows only finitely many simultaneous primes, since one of the two
values must equal that divisor. A factorization over $\mathbb Q$
of the degree-eight polynomial likewise leaves only finitely many
prime values by [the factor argument](unequal-fourth.md#3-local-obstructions-and-irreducibility).

For the remaining classes the two polynomials are distinct,
irreducible and primitive with positive leading coefficients, and
their product has no fixed prime divisor. Apply the upper sieve of
Halberstam and Richert, Theorem 5.3, as stated in
[Bordignon and Lee, equation (2)](https://arxiv.org/pdf/2211.11012#page=1)
with $g=2$ and $n\ll R$. This gives (3) on summing the finite list.
It requires neither a prime-values conjecture nor the separate
proof of irreducibility for all branches.
