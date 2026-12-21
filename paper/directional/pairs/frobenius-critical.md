# Critical moments with a fixed largest denomination

This note uses the notation of [the fixed-modulus tail estimate](frobenius-tail.md).
Fix $n\ge2$, write $\beta=1-1/n$, and sample $a=(a_1,\ldots,a_n)$
uniformly from $[1,q]^n\cap\mathbf Z^n$ subject to $\gcd(a_1,\ldots,a_n,q)=1$.
Here $q\ge2$ is any integer. Repeated entries, including $q$, are allowed.
Let $f$ be the largest integer with no representation by $(a,q)$ using
**strictly positive** integer coefficients and put

$$
 Z=f/(q\prod_i a_i)^{1/n}.
$$

**Theorem 1.** Uniformly over all moduli,
$\mathbf E_q Z^n\asymp_n\log q$.

The proof below is elementary given the finite counting estimates in the
tail note. In particular, the logarithm does not acquire the extra
factor that the worst threshold in Theorem A alone would allow.

## 1. Integration before taking a supremum

Put $L=q^\beta/R$, $Y=c_n L$ with the constant of Section 3 of the
tail note. Write $w_k=\varphi(q/k)/q$ for $k\mid q$.
These are the probabilities for $G=\gcd(t,q)$, with $t$ uniform modulo $q$.
For $R\ge1$ and any nonnegative integer $B$, retain only boxes with
$\max_i j_i\ge B$, where $q/2^{j_i+1}<a_i\le q/2^{j_i}$.
The two estimates in that section give

$$
 R^n\Pr_q(Z>R,\ \max j_i\ge B)
 \ll_n \eta_B\mathbf1_{Y\ge1}+
 \sum_{k\mid q}w_k H_k(Y),\qquad
 \eta_B=\sum_{b\ge B}(b+1)^n2^{-b},
 \tag{1}
$$

where the nonnegative functions $H_k$ can be chosen to satisfy

$$
 H_k(Y)=0\quad(Y<k^{1/n}),\qquad
 H_k(Y)\ll_n (1+\log k)^{n-2}\min(1,(k/Y)^{1/2}).
 \tag{2}
$$

Indeed, the nonzero error at a smallest row contributes
$O_n(2^{-\max j_i})$ per box. It requires
$1\le\delta q\min A_i=Y2^{s/n-\max j_i}\le Y$ with $s=\sum j_i$.
For a zero error, the estimate before summing in $s$ is

$$
 H_k(Y)\ll_n(1+\log k)^{n-2}
 \sum_{\substack{s\ge0,\ J=Y2^{s/n}\ge k\\ k\le Y^n}}
 (1+\log(J/k))\,k/J .
$$

This geometric sum proves (2). Thus $Z\le c_n q^\beta$ after enlarging
$c_n$ if needed. More importantly,

$$
 \int_0^\infty\sum_{k\mid q}w_k H_k(Y)\,\frac{dY}{Y}
 \ll_n\mathbf E(1+\log G)^{n-1}
 \ll_n (1+\log\log(3q))^{n-1}=o(\log q). \tag{3}
$$

For the last inequality use the exponential moment of $\log G$ at
$1/(2\log(e\log(3q)))$ in Section 5 of the tail note.
The identity $\mathbf E_q Z^n=n\int_0^\infty R^n\Pr_q(Z>R)\,dR/R$
with $B=0$ now gives the upper bound. For later use (1) also shows
that discarding $\min_i a_i\le 2^{-B}q$ costs at most
$O_n(\eta_B\log q)+o(\log q)$ in this moment.

## 2. The exact weight of a direction

Set $M=\mathbf Z a+q\mathbf Z^n$. For any primitive $b\in\mathbf Z^n$
let $v=\gcd(q,a\wedge b)$, where the gcd uses all the two-row minors,
and $k=q/v$. Then

$$
 M\cap\mathbf R b=\mathbf Z k b . \tag{4}
$$

Indeed, any integer vector on the line is an integer multiple of $b$
by Bézout. For any $x\in\mathbf Z^n$ the condition $x\in M$ is equivalent
to $a\wedge x\equiv0\bmod q$, by contracting with a Bézout vector for
$a$ modulo $q$. Apply this to $x=j b$. In particular $k b\equiv t a\bmod q$
for some integer $t$.

Write $p_q(k)$ for the probability that this least multiplier is $k$.
It is independent of $b$. An invertible integer change of coordinates
takes $b$ to the first coordinate vector and preserves the uniform
measure on primitive residue vectors. Then
$v=\gcd(q,a_2,\ldots,a_n)$. The following weights sum to one:

$$
 \nu_q(k)=q^{n-1}p_q(k)k^{-n}
   =\frac{\varphi(q/k)}{q}
      \frac{\prod_{p\mid k}(1-p^{1-n})}
           {\prod_{p\mid q}(1-p^{-n})},
 \qquad \nu_q(k)\le \zeta(n)/k. \tag{5}
$$

For the count, write $(a_2,\ldots,a_n)=v c\bmod q$.
The vector $c$ modulo $k$ is primitive, and the first coordinate is
coprime to $v$. This gives
$k^{n-1}\prod_{p\mid k}(1-p^{1-n})\cdot k\varphi(v)$ choices.
For the sum, the numerator of the fraction averaged with weight
$\varphi(q/k)/q$ equals $\mathbf E\prod_{p\mid G}(1-p^{1-n})$.
Independence over primes and $\Pr(p\mid G)=1/p$ give the denominator.

## 3. A disjoint lower bound

Let $L$ run over powers of $8$ in $[q^{1/4},q^{1/3}]$.
For each $k\mid q$, $k\le L$, use positive primitive $b$ with
$L/8<k\|b\|_\infty\le L$. There are $\gg_n(L/k)^n$ such vectors.
In fact, with $N=\lfloor L/k\rfloor$, at least $N^n/4$ vectors in
$[1,N]^n$ are primitive by $\sum_{j\ge2}j^{-n}\le3/4$.
The omitted inner box contains at most $(N/4)^n$.

Require $q=kv$, $v=\gcd(q,a\wedge b)$ as in (4).
There is no overlap, even between different layers. Two witnesses
$kb\equiv ta$ and $k'b'\equiv t'a\bmod q$ imply
$q\mid kk'(b_i b'_j-b_j b'_i)$ for each $i,j$.
All these integers have absolute value at most $2q^{2/3}<q$ for
large $q$, hence vanish. Positive primitive vectors on the same line
are equal by Bézout. The gcd then recovers $v$ and $k$, and the
half-open shell recovers $L$.

Conditionally on any such $b,k$, a positive proportion of $a$ have
$\min_i a_i\ge c q$ for $c=1/(4n)$. To see this, multiply $a$ by a
uniform unit modulo $q$, preserving the condition. For each $i$,
$r_i=q/\gcd(a_i,q)\ge q/L$ because $\gcd(a_i,q)\mid k b_i$.
The new $a_i/q$ is uniform on the reduced residues divided by $r_i$,
by surjectivity of reduction of units. Inclusion-exclusion bounds
the probability below $c$ by $c+O(\tau(r_i)/\varphi(r_i))=c+o(1)$
uniformly. Here $\tau(r)=r^{o(1)}$ and $r/\varphi(r)\le\tau(r)$.
Apply the union bound.

Consequently this layer accounts for probability at least

$$
 \gg_n\sum_{k\mid q,\ k\le L} (L/k)^n p_q(k)
 =\frac{L^n}{q^{n-1}}\sum_{k\mid q,\ k\le L}\nu_q(k)
 \gg_n\frac{L^n}{q^{n-1}},
$$

since the missing mass is $\le\zeta(n)\tau(q)/L$.
On the layer $D=\min_{0\ne x\in M}\max_i|x_i|/a_i\le L/(cq)$,
so $fD\ge q/3$ from the tail note gives $Z\gg_n q^\beta/L$.
Each layer therefore contributes $\gg_n1$ to the moment.
Their number is $\asymp\log q$. The lower bound for bounded $q$ follows
from $Z\ge1$. This proves Theorem 1.
