# The distribution of the comparison mean at the partner transition

The [critical-width theorem](critical-width-v21.md) detects a positive
weight of rows with small comparison mean. Here we compute its whole
limiting distribution. The random variable is the **row mean used for
comparison** $L_D$. Determining the law of the integer count $K_{D,j}$
at critical width is a different problem.

## 1. A product with the same two local parameters

Fix the rectangular box and vector test of the
[energy calculation](critical-width-v21.md#1-full-denominator-energy-on-arbitrary-sets-of-source-minors).
In particular $\beta=6/7$, $H=Rh$, $U=R\sqrt h$, $T=H^2U$ with
$h\asymp R^{-6/7}$. Let $M$ count **all** even-even-odd triples
$(a,b,u)$ in this box before imposing primitivity. Thus
$M/T\to |\Omega|/8$. Write $m_D$ for the multiplicity of the odd
determinant $D=ab-u^2$ among primitive blocks. Put
$$
 \rho_D=\varphi(D)/D,\quad A_D^*=\sum_{(E,D)=1}m_E\rho_E,\qquad
 L_D=\ell (X/D) A_D^*,\quad \ell=b_0-a_0>0
$$
for $X>0$ and an interval $(a_0 X,b_0 X]$ with fixed $0<a_0<b_0$.
The source probability on $D$ is proportional to
$W_D=\sum_{j\bmod D} W_{D,j}$ as in the cited theorem.

All primes in the following products are odd. Define
$$
 c_p=1-p^{-2}-p^{-3}+p^{-4},\quad C=\prod_p c_p>0,\qquad
 f_p=\frac{1-1/p}{c_p}=\frac1{1+1/p-1/p^3}.
$$
Let $B_p$ be independent Bernoulli variables with
$\Pr(B_p=1)=1-f_p$. The factor when a prime is selected is $f_p$,
which also equals its probability of *not* being selected.

**Theorem.** As $R\to\infty$,
$$
 \frac{L_D}{\ell XMC/R^2}\ \Longrightarrow\
 Y=\prod_p f_p^{B_p},\qquad
 \mathbb E Y^k=\prod_p\big(f_p+(1-f_p)f_p^k\big)
 \quad(k=0,1,2,\ldots).                                      \tag{1}
$$
The law is atomless with support $[0,1]$. The normalization in (1)
matters. If $XT/R^2\to\lambda\in(0,\infty)$, then the unscaled mean
converges in distribution to $\ell\lambda C|\Omega|Y/8$.
Comparability alone need not give a single unscaled limit.

## 2. Uniform counting in a short determinant box

We prove a counting formula in a slightly wider range. Let the three
coordinate intervals have lengths $O(H),O(H),O(U)$ with
$1\le H\le U$, $a,b>0$ and $E=ab-u^2>0$ throughout. All sizes are
bounded by a fixed power of $R$. The argument permits shorter or
empty intersections. Here $T=H^2U$ and $M$ counts all triples of
the prescribed parity in the particular box or intersection, before
primitivity. For any odd integer $D\ge1$ of polynomial
size and real weights $0\le t_p\le1$ with $|1-t_p|\le C_0/p$
for $p\nmid D$, set $t_p=0$ at $p\mid D$. Then
$$
 \sum_{\substack{(a,b,u)\ {\rm in\ box,\ prescribed\ parity}\\
                  (a,b,u)=1}}\prod_{p\mid E}t_p
 = M\prod_p [1-1/p+(1/p-1/p^3)t_p]
   +O\!\left(T H^{-1} R^{o(1)}\right).                       \tag{2}
$$
Here $(a,b,u)=1$ means primitive, the parity is even-even-odd
and the constants may depend on $C_0$ and the box bounds.

**Proof.** Over $\mathbb F_p$ exactly $p^2$ triples satisfy $p\mid E$.
For $a\ne0$ choose $a,u$ and solve for $b$. For $a=0$ one needs
$u=0$ and $b$ is free. The all-zero triple is the only nonprimitive
one modulo $p$. Thus the combined local weight is
$$
 1+(t_p-1){\bf1}_{p\mid E}-t_p{\bf1}_{p\mid a,b,u}.
$$
Its average gives the factor in (2). In its product expansion let
$r\mid D$ collect the determinant conditions at primes of $D$,
$d$ the other determinant conditions and $c$ the common-coordinate
conditions. These odd indices are squarefree and pairwise coprime,
and $(cd,D)=1$. The coefficient has absolute value at most
$C_1^{\omega(d)}/d$ for $C_1=\max(1,C_0)$, and the CRT density is
$1/(rdc^3)$.

For $m=rdc\le H$ the discrepancy in each allowed residue triple,
relative to the scale $T/m^3$, is $O(m/H)$ by interval counting.
The parity conditions are already in $M$ and multiplication by two
permutes residues. The accumulated error is at most
$$
 \ll \frac{T}{H}\sum_{r\mid D}\sum_{c,d\le H}
        \frac{C_1^{\omega(d)}}{c^2d}
 \lesssim T/H ,
$$
where $\lesssim$ allows $R^{o(1)}$. For the formal product tail
$m>H$ use $C_1^{\omega(d)}\ll_\epsilon d^\epsilon$ and
$\sum_{d>H/(rc)}d^{-2+\epsilon}\ll_\epsilon (rc/H)^{1-\epsilon}$
for $0<\epsilon<1$. Sum over $c,r$ and use arbitrary $\epsilon$.

For the actual tail fix $a,b$, $c\mid a,b$ and $r\mid D$.
There are $\lesssim 1+U/(rc)$ admissible $u$, since $c\mid u$
and $u^2\equiv ab\bmod r$ has at most $2^{\omega(r)}$ roots for
squarefree $r$, including zero residues. For each $u$ the remaining
sum over $d\mid E$ with $d>H/(rc)$ costs
$\lesssim\min(1,rc/H)$ since $E$ is positive and of polynomial size.
The product is $\lesssim U/H$. The choices for $r,c$ cost only
divisor factors and there are $O(H^2)$ choices of $a,b$.
This proves (2), without a cutoff on the least prime factor.

In particular, setting $t_p=1-1/p$ off $D$ gives
$$
 A_D^*=MC\prod_{p\mid D}f_p+O(T H^{-1}R^{o(1)}).              \tag{3}
$$
As $f_p\ge1-1/p$, this also supplies a uniform lower bound
$\gg T/\log R$ in the original positive-volume box for polynomially
bounded $D$. Indeed, ordering the $\omega(D)$ distinct primes gives
$\rho_D\ge 1/(1+\omega(D))$, and $H$ grows by a fixed power here.
This removes the need to select rough partner minors for this bound.

## 3. Why the source weight changes the probabilities

Put $F(D)=\prod_{p\mid D} f_p$. For each fixed $k\ge0$, the
[aggregate absolute error (3)](critical-width-v21.md#1-full-denominator-energy-on-arbitrary-sets-of-source-minors)
allows us to replace $\sum_D W_D F(D)^k$ by
$\sum_D G_D \rho_D F(D)^k+o(TU^2)$, where $G_D$ is the weighted
union of the signed permutation graphs. We describe how (2) applies
to this union.

For each of the eight binary signed permutation matrices $S$, the
condition on the block is intersection with its conjugated box.
This is again a product of intervals, with possible exchange of the
two diagonal intervals and sign reversal of the third. The primitive
and parity conditions on the block are invariant. The weight of
vectors for this graph is independent of the block. It is zero
when $S$ fails to preserve the vector parity, and otherwise is
$$
 \frac{U^2}{4}\int_{\mathbb R^2}\phi(v)\phi(Sv)\,dv+o(U^2)
$$
by the ordinary Riemann sum. Two different graphs overlap only for
vectors in the kernel of their difference, hence in at most $O(1+U)$
vectors per block. The aggregate overcount is $o(TU^2)$.

Use (2) on each intersection with exceptional modulus $1$ and
$t_p=(1-1/p)f_p^k$. These weights satisfy $1-t_p\ll_k1/p$.
The same geometric constant, strictly positive by the identity graph,
occurs for every $k$. It cancels on dividing by the case $k=0$.
In particular $\sum_D W_D\asymp TU^2$. The ratio of local factors is
$$
 \frac{1-1/p+(1/p-1/p^3)(1-1/p)f_p^k}{c_p}
     = f_p+(1-f_p) f_p^k .
$$
This is the claimed moment formula for $F(D)$. By (3) and
$D=R^2+O(U^2)$ the variable in (1) differs from $F(D)$ by $o(1)$
uniformly. Also $\sum_p (1-f_p)|\log f_p|<\infty$, so $Y>0$
almost surely, and its moments are the products in (1) by bounded
convergence. Polynomial approximation on a common compact interval
proves convergence in distribution.

## 4. Support and the discrepancy at equality

Write $b_p=-\log f_p\sim1/p$. The logarithmic sum has support
$[0,\infty)$. Indeed the $b_p$ tend to zero with divergent sum,
so finite subsums approximate every nonnegative number. Each such
finite pattern has positive probability and the independent tail
can be made small with positive probability by its vanishing
expectation. For absence of atoms realize $B_p$ as the product of
an independent flag of probability $2(1-f_p)$ and a fair bit.
Infinitely many flags are on almost surely by independence and
divergence of $\sum_p(1-f_p)$. Conditional on these flags, fix all
bits except the first $n$ active ones. The selections giving any
specified sum are an antichain since $b_p>0$. Sperner's theorem bounds
the conditional probability by
$\binom n{\lfloor n/2\rfloor}2^{-n}\to0$. This proves the assertions
about $Y$.

Let $d(x)$ denote distance to the nearest integer. If
$z_R=\ell XMC/R^2\to z>0$, then, for the relative discrepancy of the
[critical-width theorem](critical-width-v21.md),
$$
 \liminf\mathcal E\ \ge\
 \frac{\mathbb E\, d(zY)}{z\,\mathbb E\,Y}>0.                 \tag{4}
$$
Indeed $|K_{D,j}-L_D|\ge d(L_D)$ pointwise. Apply (1) to this
bounded continuous test and to the bounded means. For $z_R$ in any
fixed positive compact interval take the minimum of the continuous,
strictly positive right side there and pass to subsequences.
This gives a distributional proof of nonconcentration for all fixed
widths. It does not imply independence between the source and its
partners or a limiting occupancy probability at equality.

## 5. Precedents and formal scope

[Kabluchko and Marynych, Corollary 2.4](https://arxiv.org/pdf/2311.05369#page=6)
give joint convergence of local valuations for polynomial values on
uniform growing cubes. Here the boxes move and have unequal side
lengths. The weighted estimate (2), including its large-modulus tail,
and the signed-graph reduction in §3 identify the source bias.
[The singularity note](singular-v22.md) explains which properties of the
resulting random product already follow from general theorems.

[LocalPartner](../../lean/GrossCrossings/Directional/LocalPartner.lean)
counts the two types of local factors in (3).
[CriticalFactor](../../lean/GrossCrossings/Directional/CriticalFactor.lean)
checks the local expansion, field average, moment identity and bounds
for the general weights. [SharpWindowLaw](../../lean/GrossCrossings/Directional/SharpWindowLaw.lean)
derives a positive discrepancy bound under atomless weak convergence
of the unit-width means and an upper bound on their expectations.
It uses $|\sin(\pi x)|/\pi\le d(x)$, a weaker continuous test in (4).
The uniform box asymptotic, global source-weight estimate, weak
convergence and singularity are paper arguments.
