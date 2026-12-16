# Matching the comparison sequence to the quadratic rows

We give the comparison input (b), the divisor moment in (w), and
the localized substitute for the pointwise part of (w) in the
[Ford–Maynard sieve](https://arxiv.org/pdf/2407.14368#page=12).
The [direct transfer](strip-balanced-transfer.md) only needs
the comparison for primes and triples. We include the other checks
to compare with the original framework.
These checks do not establish Type I or Type II cancellation.

## 1. Rows and weights

Let $x=2P$, $L=\log P$, $R=P^{1/8}$, $\eta=1/1000$ and
$H=R^{2-\eta}$. For a prime $r$ put

$$
 q=q(r)=\frac{13r^4+2r^2-3}{12},\qquad
 Z_r=3q^2,\qquad Y_r=4qH .
$$

Use any set $\mathcal R$ of such primes with
$1.2P\le Z_r\le1.8P$, $P^-(q)>R^\kappa$ and
$|\mathcal R|\gg R/L^{A_0}$ for fixed $\kappa>0,A_0>0$.
The [row supply](strip-balanced-supply.md) allows $A_0=5$
and sufficiently small $\kappa$. Here $r\asymp R$, $q\asymp R^4$
is odd, and the centres have spacing $\gg R^7$.

Let $W_1,W_2$ be fixed smooth nonnegative functions of integral one,
compactly supported in $(4,5)$ and $(1,2)$ respectively. Set

$$
\begin{aligned}
 u_r(j,l)&=W_1(j/H)W_2(l/H)
 \mathbf1_{\|2j/r-1/2\|_{\mathbb R/\mathbb Z}\le R^{-\eta}},\\
 N(r,j,l)&=Z_r+4q(j-l)-4j^2,\qquad
 M_r=\sum_{j,l\in\mathbb Z}u_r(j,l),\qquad
 \mathcal M=\sum_{r\in\mathcal R}M_r,\\
 W(z)&=\int_{\mathbb R} W_1(s)W_2(s-z)\,ds .
\end{aligned}
$$

These are the [first quadratic box](strip-quadratic.md#1-the-two-boxes)
with common scale $R$ and its difference density. In particular $W$
has integral one and compact support in $(2,4)$. Use the full box
before any geometric exclusions. Define

$$
\begin{aligned}
 a_n&=\frac P{\mathcal M}\sum_{r\in\mathcal R}
       \sum_{N(r,j,l)=n} u_r(j,l),\\
 b_n&=\frac{4P}{\mathcal M}\mathbf1_{n\equiv3\bmod4}
       \sum_{r\in\mathcal R}\frac{M_r}{Y_r}
       W\left(\frac{n-Z_r}{Y_r}\right),\qquad w_n=a_n-b_n .
\end{aligned}
$$

Equivalently these are $P/\mathcal M$ times the row sums of
$A_{r,n},B_{r,n}$ in [the Type I estimate](strip-balanced-i.md).
Both sequences lie in disjoint row windows inside $(P,2P]$ since
$Y_r\asymp R^{6-\eta}=P^{0.749875}$. Distinct inputs within a row
give distinct $N$ since $0<4j^2<q$ for large $R$, so $-N\bmod q$
determines $j$, then $l$.

Each period of $r$ consecutive $j$ contains
$2rR^{-\eta}+O(1)$ allowed residues. The same holds on any fixed
progression of step coprime to $r$, counting a period of $r$ terms.
Partial summation gives

$$
 M_r=2H^2R^{-\eta}\left(1+O(R^{-1+2\eta})\right).
$$

Indeed the weighted count in $j$ has error $O(H/r+r)$ and the
sum over $l$ is $H+O(1)$. Applied to bounded Lipschitz tests of
$(N-Z_r)/Y_r=(j-l)/H-j^2/(qH)$, the same argument gives the law
$W(z)\,dz$ with error $O(R^{-1+2\eta})$ after division by $M_r$,
since $j^2/(qH)\ll H/q$. This explains the real density in $b_n$.

## 2. Two local obstructions

Every $N$ is $3\bmod4$. A constant comparison $b_n=1$ fails
Type II by taking the first factor even. The odd comparison
$2\mathbf1_{2\nmid n}$ fails by taking both factors $1\bmod4$.
In each case both factors can lie between $1.1\sqrt P$ and
$1.2\sqrt P$, giving discrepancy $\gg P$ in the balanced range.

Even the restriction to $3\bmod4$ alone leaves a Type I obstruction
if one uses **all** prime rows in the indicated interval. For primes
$r>3$ the following table follows by reducing $12q$ modulo $27$
and dividing by $3$ before inverting $4$.

| $r\bmod 27$ up to sign | 1 | 2 | 4 | 5 | 7 | 8 | 10 | 11 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $q\bmod 9$ | 1 | 2 | 3 | 6 | 8 | 4 | 7 | 5 | 0 |

The weights of $j,l$ are asymptotically uniform modulo nine by
the period count above. If $3\nmid q$, exactly one class of $l$
works for each $j$ to give $9\mid N$. If $3\parallel q$ one
needs $3\mid j$ and $3\mid l$. If $9\mid q$ one needs only
$3\mid j$. By the prime number theorem modulo $27$ and the
uniform asymptotic for $M_r$, the fraction of mass with $9\mid N$
would tend to

$$
 \frac89\cdot\frac19+\frac19\cdot\frac13=\frac{11}{81},
$$

whereas the model $b_n$ has fraction $1/9+o(1)$ by smooth
summation. Thus $m=9$ alone would contradict (I). With rough
$q$, every fixed modulus $d$ is eventually coprime to $q$.
For fixed $j$, varying $l$ then gives the uniform distribution
among residues $3\bmod4$ modulo $4d$, since the step is $-4q$.
This removes the fixed-modulus obstruction.

## 3. Prime-product regularity

Take $\theta=\gamma=0.38$, $\nu=0.24$, so $\theta+\nu=0.62$.
For every test of (b.2), each coordinate is at least $0.24$
and every proper subsum avoids $[0.38,0.62]$. Four coordinates
are impossible since a pair would have sum between $0.48$ and
$0.52$, and five already exceed one. We check the
[prime-product box estimate](strip-regular.md#2-prime-tuples-in-boxes)
in [the fixed class](strip-classes-b.md) for each row with
$h_r=Y_r/P\asymp P^{-0.250125}$.

* For two coordinates the larger exceeds $0.62$. Its dyadic
  length $M$ is at least $P^{0.619}$ for large $P$. For every
  fixed $A>0$, $h_rM L^{-A-2}\ge M^{0.595}$ because
  $0.619(1-0.595)=0.250695>0.250125$. This absorbs the logarithm
  in [Thorner–Zaman, §1.2](https://arxiv.org/pdf/2108.10878#page=3)
  with $\epsilon=0.01$, since $7/12+0.01<0.595$. The large-variable
  argument applies, including the single prime estimate for (b.1).
* For three coordinates all are below $0.38$, since the other two
  have sum at least $0.48$. The two largest each exceed $0.31$.
  Take them as separate groups of dyadic length at least $P^{0.30}$.
  Truncate at $P^{0.27}$, which exceeds $1/h_r$ by a power.
  Both mean squares are still $O(M^2L)$ for length $M$. The spare
  prime has length at least $P^{0.23}$. Its Perron estimate remains
  valid through $P^{0.27}$ with the same height $P^3$, including
  the nonprincipal twist by
  [Khale, Theorem 1.1](https://arxiv.org/pdf/2210.06457#page=1).

This gives box error $O_A(Y_r L^{-A})$. The
[convex cutoff](strip-regular.md#3-the-convex-cutoff) gives the
additive error $E=O(1/L)$ in (b.2), uniformly in the centre.
Summing with the displayed nonnegative coefficients preserves
this error. Each unscaled window in the progression has prime
mass asymptotic to $Y_r/(2L)$, hence
$\sum_p b_p\sim 2P/L$, giving (b.1).

## 4. The signed error

For $\zeta=\min(0.1,\kappa/16)$ and $m\le P^\zeta$ we have

$$
 \sum_{n:\,m\mid n}(a_n+b_n)\ll P/m .
$$

Even $m$ give nothing. For odd $m$, roughness gives $(m,q)=1$.
At fixed $j$ the admissible $l$ lie in one class modulo $m$
and contribute $O(H/m)$ since $H\gg P^\zeta$. The same estimate
on the comparison side follows from $O(Y_r/m)$ integers per
row before scaling.

For each $n\le2P$ remove all prime factors above $P^\zeta$ with
multiplicity. There are $O_\zeta(1)$ of them. Greedily group the
remaining prime factors into products at most $P^\zeta$, starting
a new group when the next factor would exceed the bound. Adjacent
groups have combined product above $P^\zeta$, so their number is
bounded by a constant $J=J(\zeta)$. By submultiplicativity, for
each fixed $A>0$,

$$
 \tau(n)^A\ll_{A,\zeta}
 \sum_{\substack{m\mid n\\m\le P^\zeta}}\tau(m)^{AJ}.
$$

Indeed one can bound the product over the groups by the largest
factor raised to the number of groups. The Euler product bound
for $\sum_{m\le P^\zeta}\tau(m)^{AJ}/m$ gives
$\sum_n|w_n|\tau(n)^A\ll P L^{O_{A,\zeta}(1)}$.

Since at most one row contributes to a given integer,

$$
 b_n\ll \frac{P L^{A_0}}{R Y_r}\ll P^{0.125125} L^{A_0}
 \le x^{0.13}
$$

for large $P$ on that row. This gives $w_n\ge-x^{0.13}$,
weaker than the original pointwise part of (w). In the
[localized boundary estimate](strip-mean.md#6-the-pointwise-hypothesis-in-the-polytope-argument)
use $\rho=0.13$ and $\sigma=\nu=0.24$. Its error is
$S_4\ll x^{0.89+o(1)}$, below $x^{1-\nu/10}=x^{0.976}$.
This justifies the modified use of (w) only in the indicated
polytope argument.
