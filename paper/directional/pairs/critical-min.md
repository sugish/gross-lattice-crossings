# The lower limit at total degree nine halves

Keep the notation and the three sampling laws of the
[typical-pairs note](typical-pairs.md). In particular $D_p=(2p)^{2/3}$ and
$Z=\max(h_X,h_Y)/D_p$. Expectations over pairs at a fixed prime are
denoted by $\mathbb E_p$. Set $s=9/2$.

**Proposition.** In each fixed reduced residue class modulo $m$ there
is a sequence of primes tending to infinity along which

$$
 R_p=\mathbb E_p[Z^s\,\mathbf 1_{\{Z>2\}}]\longrightarrow0
 \tag{1}
$$

for all three sampling laws at once. For any fixed $\epsilon>0$ the
condition $R_p<\epsilon$ for all three laws holds for a positive
proportion of the primes of that class in $(X,2X]$ for every sufficiently
large $X$. The proportion may depend on $m$ and $\epsilon$.
Consequently, for each fixed $a,b\ge0$ with $a+b=s$, even restricting
the primes to that class,

$$
 \liminf_{p\to\infty} M_p(a,b)=\mathbb E[U^a]\mathbb E[V^b].
$$

The same lower-limit equality with the corresponding Haar moment holds
for the $s$-th powers of the normalized minimum, maximum and first
distinguishing degree $4J/D_p$. The proof of (1) is arithmetic.
The identification of the lower limits uses Pham's equidistribution
theorem as in the typical-pairs note.

## 1. Keep the dependence on the plane determinant

Write $\chi_D(n)=(D/n)$ for the Kronecker character of any negative
order discriminant $D$, including induced characters. Define

$$
 \mathcal F_p(k)=
 \{f\ge1:f^2\mid16k,\ -16kp/f^2\equiv0,1\pmod4\},
 \qquad
 C_p(k)=\sum_{f\in\mathcal F_p(k)}
 \frac{L(1,\chi_{-16kp/f^2})}{f}.
$$

We will use the following upper bound with an absolute implied constant
common to the three laws, for all sufficiently large primes:

$$
 R_p\ll p^{-1/4}+
 \sum_{1\le k\le p^{1/3}} k^{-4}\tau(k)^4 C_p(k).
 \tag{2}
$$

Here $\tau$ is the divisor function. The use of the order discriminant
in $C_p(k)$ retains the Euler factors at primes dividing the conductor.
Indeed

$$
 h(D)=\frac{w_D\sqrt{|D|}}{2\pi}L(1,\chi_D),
$$

where $w_D\le6$ counts units of the order. This follows from
Dirichlet's class number formula for fundamental discriminants and
[Herrero, Menares and Rivera-Letelier, (2.17)](https://arxiv.org/pdf/2002.03232#page=13).
For $D=D_0m^2$ with $D_0$ fundamental, the factors multiplying the
primitive $L$-value are exactly
$\prod_{\ell\mid m}(1-\chi_{D_0}(\ell)/\ell)$. In particular the
summands of $C_p(k)$ are positive.

To prove (2), put $H_0=2D_p>3p^{2/3}$. For $H_0\le H<p$, let
$N_p(H)$ count ordered pairs with $h_X>H$. The proof of the tail bound
in Section 3 of the typical-pairs note, before summing over $k$, gives

$$
 N_p(H)\ll p^{1/4}(p/H)^4+
  \sum_{k<2p/H}\tau(k)^4\sqrt{kp}\,C_p(k).
$$

The first term uses the short-axis estimate there with
$\epsilon=1/4$. In the other term a plane of determinant $4kp$
has at most $(\tau(k)2^{\omega(k)})^2\le\tau(k)^4$ ordered pairs
of completions, allowing nonsaturation on the second side.
The class number bound for the number of plane classes is
$\sum_{f^2\mid16kp}h(-16kp/f^2)$, omitting invalid discriminants.
Here $k<2p/H_0<p^{1/3}$, so $f^2\mid16k$.

Each ordered pair has probability $O(p^{-2})$. Applying the same bound
in both directions, and using $D_p^s=(2p)^3$ and $h_X,h_Y<p$, gives

$$
 R_p\ll p^{-5}
 \left(H_0^s N_p(H_0)+\int_{H_0}^p sH^{s-1}N_p(H)\,dH\right).
$$

The first term of the bound for $N_p(H)$ contributes
$O(p^{-5+1/4+4+s-4})=O(p^{-1/4})$. The weight of a given $k$
inside parentheses is at most $(2p/k)^s$ times its summand.
This proves (2).

By periodicity and partial summation,
$L(1,\chi_D)\ll\log(2|D|)$, also for induced characters. In consequence
the part of the sum in (2) with $k>T\ge1$ is

$$
 \ll\log(2p)\sum_{k>T} k^{-4}\tau(k)^4\tau(16k)
 \ll \log(2p)\,T^{-5/2}.
 \tag{3}
$$

The last step uses $\tau(k)^4\tau(16k)\ll k^{1/2}$. Thus
$R_p\ll\log(2p)$ pointwise, and for $X<p\le2X$ we can discard
$k>\log X$ with an $o(1)$ error, uniformly in the prime.

## 2. A progression suppressing the small indices

Choose a reduced lifting of our residue class to $M_0=\operatorname{lcm}(m,8)$.
Fix a real $S>2$ and set $K=\lceil S\rceil$. Choose a finite set
$\mathcal T$ of primes $q\nmid M_0$ satisfying

$$
 q\equiv1\pmod{8\,\operatorname{lcm}(1,\ldots,K)},\qquad
 S\le\prod_{q\in\mathcal T}(1+1/q)\le 2S .
$$

This uses divergence of the sum of prime reciprocals in this fixed
progression, by partial summation from the prime number theorem in
arithmetic progressions, for example
[Thorner and Zaman, Section 1.2](https://arxiv.org/pdf/2108.10878#page=3).
Stop when the product first reaches $S$.
Fix one reduced residue $c$ modulo $M=M_0\prod_{q\in\mathcal T}q$
in our chosen class modulo $M_0$ with $(c/q)=-1$ for every $q\in\mathcal T$.
The Chinese remainder theorem gives such a residue.

Average over primes $X<p\le2X$ with $p\equiv c\bmod M$, writing this
average as $\langle\cdot\rangle_X$. **Keep $S,K,\mathcal T,M,c$ fixed
as $X$ tends to infinity.** For $k\le\log X$ and $f\in\mathcal F_p(k)$,
put $A=16k/f^2$. Validity of the discriminant $-Ap$ is constant on
the progression, and $A\le16\log X$. The
[progression average for quadratic $L$-values](critical-max.md#prime-average) gives
uniformly in these $A$

$$
 \left\langle L(1,\chi_{-Ap})\right\rangle_X=
 \prod_{\ell\mid M}\left(1-\frac{(-Ac/\ell)}{\ell}\right)^{-1}
 \prod_{\ell\nmid MA}(1-\ell^{-2})^{-1}+o_M(1).
 \tag{4}
$$

The symbol at $2$ is the Kronecker symbol. The factors over $M_0$
contribute $O_m(1)$ and the second product is at most $\zeta(2)$.
If $k\le K$, each
$q\in\mathcal T$ exceeds $K$ and $(-A/q)=1$. Indeed $-1$ and $2$
are squares modulo $q$, and for every odd prime $\ell\mid k$,
quadratic reciprocity gives $(\ell/q)=(q/\ell)=1$. Removing the square
$f^2$ does not affect these signs. Thus $(-Ac/q)=-1$ for every $q$
and the main term of (4) is $O_m(S^{-1})$. For larger $k$, some $q$
may divide $A$ and no sign condition is needed. The main term is
$O_m(S)$ because

$$
 \prod_{q\in\mathcal T}(1-1/q)^{-1}
 =\prod_{q\in\mathcal T}(1+1/q)
  \prod_{q\in\mathcal T}(1-q^{-2})^{-1}\le2S\zeta(2).
$$

Both implied constants are independent of $S$. There is no uniformity in $M$
required of the error in (4).

## 3. Passing to primes and to the lower limit

Sum (4) with the nonnegative weights in (2). For each $k$ the sum
of $1/f$ over the allowed $f$ is at most $\tau(16k)$. By (3) and
the convergence of $\sum k^{-4}\tau(k)^4\tau(16k)$,

$$
 \limsup_{X\to\infty}\langle R_p\rangle_X
 \ll_m S^{-1}+S K^{-5/2}\ll_m S^{-1}.
$$

The right side of (2) is a common nonnegative majorant, up to one
absolute factor, for the three sampling laws. The same bound holds for
its progression average. For each $S$ and all sufficiently large $X$,
Markov's inequality therefore gives all three $R_p\ll_m S^{-1}$ on at
least half the primes in this progression. These primes form a positive
proportion of the primes in the original class, since the relative
frequency of the progression tends to $\varphi(m)/\varphi(M)$.
Choosing $S$ sufficiently large for a given $\epsilon$ proves the
proportion claim. Choosing increasing primes as $S$ runs through the
positive integers greater than two proves (1).

For $x,y\ge0$ consider $x^ay^b$, $\min(x,y)^s$ or $\max(x,y)^s$,
with factors of exponent zero omitted. Clipping both arguments at
two gives a bounded continuous function. Its expectation at
$(h_X/D_p,h_Y/D_p)$ tends to the full Haar expectation, since both
limiting coordinates are supported below two. The difference from the
unclipped expectation lies in $[0,R_p]$. This proves the lower-limit
statements. For the degree statistic use
$0\le4J/D_p-\min(h_X,h_Y)/D_p<4/D_p$. The change of the $s$-th moment
is $O(D_p^{-1}(1+\mathbb E_p Z^{s-1}))=o(1)$ by the subcritical
bound in the typical-pairs note.
