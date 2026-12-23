# A uniform upper bound at the fourth coefficient

## 1. What follows for primes

Use $U(p)$, $x=\lambda p^{1/8}$ and
$$
 J_p=\big(Cp^{3/4}-D_0\sqrt p-(11/6)x^3-U(p)\big)/x^2
$$
from the [fourth-term classification](unequal-fourth.md).
Put $R=P^{1/8}$.

**Corollary.** Uniformly for real $1\le B\le R$,
$$
 \#\{P<p\le 2P:\ p\text{ prime},\ J_p\le B\}
                \ll \frac{BR}{(\log R)^2}.                     \tag{1}
$$
This removes the loss $\log R/\log(2B)$ in the
[previous moving bound (2)](unequal-rare.md), including when
$B$ tends to infinity more slowly than any power of $R$.
The previous fixed-$B$ estimate allowed its implied constant to
depend on $B$. The new estimate is unconditional. It supplies
no positive lower bound for prime outputs.

The proof averages a sieve product over the coefficient index.
The small primes can be averaged directly in that index. For the
larger primes one has to compare Euler products uniformly in
a changing family of degree-eight fields. Section 5 treats a
possible exceptional zero. The main argument uses the classical
ineffective theorem of Siegel. We also give a shorter alternative
using a 2026 preprint.

## 2. Counts by coefficient

For $t=\pm1$ let $j_0=2$ if $t=1$ and $j_0=1$ if $t=-1$.
Write $\mathcal J=\{j_0,\ldots,j_0+B-1\}$ for integer $1\le B\le R$.
Put
$$
 \begin{aligned}
 G(T)&=13T^4+2T^2-3,\\
 F_j(T)&=G(T)^2+4(T+t-4j)G(T)-12(T+t)^2,\\
 N_j(r)&=F_j(r)/48.
 \end{aligned}
$$
These are the two lists of distinct candidate coefficients
$\gamma_{t,4j}$. In this section $R$ can be any large real index scale.
In $R<r\le2R$ count primes $r\equiv-t\bmod4$. Let $V_j$ count
such indices with $N_j(r)$ prime and $W_j$ those with
$P^-(N_j(r))>R^\delta$, where $P^-$ denotes the least prime factor.
The integer $N_j(r)$ is positive and
$N_j(r)=(169/48)r^8+O(R^6)$ uniformly here.

**Theorem.** There is an absolute $\delta>0$ such that, for every
fixed positive integer $k$,
$$
 \sum_{j\in\mathcal J} V_j^k\le
 \sum_{j\in\mathcal J} W_j^k
       \asymp_k B\left(\frac{R}{(\log R)^2}\right)^k .          \tag{2}
$$
Thus the proportion of indices $j$ with
$V_j\ge A R/(\log R)^2$ is $O_k(A^{-k})$ for $A>0$.
On the other hand, an absolute positive proportion of the $j$
have $W_j\gg R/(\log R)^2$, by Cauchy–Schwarz with $k=1,2$.
Neither conclusion requires either polynomial to take prime values
simultaneously with the other.

The relaxed condition bounds $\Omega(N_j(r))$ by $9/\delta$ for
large $R$, with multiplicities. This is weaker in factor count than
the [fixed-branch twelve-factor result](delay-cubic-attainment.md#2-fixing-the-fourth-coefficient)
or the [eight-factor strip](prime-values-status-v09.md).
The point is the distribution across the first $B$ coefficients
at **every** width. When $B=o(R)$ the [order construction](delay-cubic-order.md)
gives actual pairs at these indices with cubic coefficient
$11/6+O((1+B)/R)$ since $4j\le r^2$. The discriminants are
distinct for distinct $(r,j)$ at fixed $t$, by the spacing
$\gg R^7$ of consecutive leading terms and injectivity in $j$.
No maximality or claim about $U$ is made for composite discriminants.

**Deduction of (1).** If uniformity fails, take a sequence with
unbounded ratio and pass to a subsequence with $B/R$ convergent.
A positive limit is covered by the
[third-order upper bound (1)](unequal-rare.md#2-the-third-term-and-a-moving-fourth-term)
with a fixed sufficiently large multiplier since $x\asymp R$.
Otherwise $B=o(R)$. The same reduction to $n=1$, $t=\pm1$,
$D=4j\ll B$ in that proof gives $p=N_j(r)$ for a prime
$r\asymp R$ in the indicated class. The excluded case $(t,j)=(1,1)$
is composite for all large $r$ by its factor $r-1$ before dividing
by 48. Cover the bounded range of $r/R$ by finitely many dyadic
intervals and use (2) with $k=1$, rounding the coefficient cutoff
up to a sufficiently large constant times $B$. It is below every
index scale eventually. This contradicts the assumed failure.

## 3. Two short sieves

For primes $\ell\ge5$ define
$$
 h_j(\ell)=\frac{\#\{v\in\mathbb F_\ell^\times:F_j(v)=0\}}{\ell-1},
 \qquad L_j(z)=\prod_{5\le\ell\le z}(1-h_j(\ell)).
$$
We have $0\le h_j(\ell)\le 8/(\ell-1)$ and $h_j(\ell)<1$
since $F_j(1)-F_j(-1)=48(2-t)$.
In products and sums over $\ell$ only primes are used.

Here is the elementary sieve bound used twice. For nonnegative
weights of total mass $X$ suppose the weight subject to all bad
events at primes dividing squarefree $d$ is $Xg(d)+e_d$, including
$d=1$, with $g$ multiplicative. Suppose $g(\ell)\le C_0/\ell$
and $0\le g(\ell)\le1-c_0$ with fixed $c_0>0$.
The weight avoiding all bad events up to $z$ lies between
$\frac12 X\prod(1-g(\ell))$ and $2X\prod(1-g(\ell))$, up to
additive errors at most
$$
               \sum_{d\le z^{A}}\mu^2(d)|e_d|,                \tag{3}
$$
using only the sieving primes. Here $A$ depends only on $c_0,C_0$.

Indeed group the primes in $(z^{2^{-i-1}},z^{2^{-i}}]$,
$i\ge0$, omitting empty blocks. By Mertens' theorem the sum of
$g(\ell)$ in each block is bounded by a constant $C_1$ and its
survival product is bounded below by a constant $c_1>0$.
For a point with $n_i$ bad primes in block $i$ take the even
Bonferroni sum $U_i=\sum_{a=0}^{2(b+i)}(-1)^a\binom{n_i}a$.
Then $0\le U_i-\mathbf1_{n_i=0}\le E_i=\binom{n_i}{2(b+i)+1}$.
The full indicator is between $\prod U_i-\sum_i E_i\prod_{l\ne i}U_l$
and $\prod U_i$. In the independent model of parameters $g(\ell)$
we have $\mathbb E E_i\le C_1^{2(b+i)+1}/(2(b+i)+1)!$.
Choose the integer $b$ so that the sum of these bounds divided by
$c_1$ is below $1/10$. Independence across blocks gives the
claimed constant bounds in this model. Expanding either polynomial
uses coefficients of absolute value at most one, since the block
overflow in a correction term identifies that block. Each product
has $d\le z^{\sum_i(2(b+i)+1)2^{-i}}=z^{4b+6}$.
This proves (3).

**Prime index.** For a sufficiently small absolute $\delta>0$ and
$Z=R^\delta$,
$$
                 W_j\asymp \frac R{\log R}L_j(Z).              \tag{4}
$$
For the upper bound use all primes $r$ in the interval, testing
$F_j(r)$ only at $\ell\ge5$. For the lower bound restrict to
$r\equiv31\bmod288$ if $t=1$ and $r\equiv5\bmod288$ if $t=-1$.
Then $N_j(r)$ is prime to six for all $j$ by the
[local calculation](unequal-fourth.md#3-local-obstructions-and-irreducibility).
Every modulus in (3) is prime to 288 and its roots among units
give at most $8^{\omega(d)}$ reduced classes. The density in
either sieve is the product of the $h_j(\ell)$.

Take $\delta A<1/4$. The errors in (3) are
$O_N(R/(\log R)^N)$ for any fixed $N$, uniformly in $j$.
Indeed use [Bombieri–Vinogradov, in Vaughan's formulation](https://personal.science.psu.edu/rcv4/Bombieri.pdf#page=3)
for moduli $d$ or $288d$ and partial summation. Removing proper prime
powers costs $O(R^{1/2}\log^2 R)$ per modulus before the root weights.
If $E(d)$ denotes the maximum prime count error using the logarithmic
integral, Cauchy–Schwarz handles the weights using
$E(d)\ll R\log R/d$ and
$\sum_{d\le R^{1/4}}\mu^2(d)64^{\omega(d)}/d\ll(\log R)^{64}$.
Replacing the interval's expected total by its actual prime count
in (3) costs at most its progression error times
$\prod_{\ell\le Z}(1+h_j(\ell))\ll(\log R)^8$.
Since $L_j(Z)\gg(\log R)^{-8}$ this proves (4).

**Coefficient average.** For each fixed $k$ take $\epsilon_k>0$
small enough and $Y=(2B)^{\epsilon_k}$. Then
$$
       \sum_{j\in\mathcal J} L_j(Y)^k
               \asymp_k B/(\log(2B))^k .                      \tag{5}
$$
Indeed give each integer $j$ in this interval unit weight and
adjoin $k$ independent uniform unit residues at each prime $\ell\le Y$,
$\ell\ge5$, independently between primes. Declare failure if at least
one residue is a root of $F_j$ at that prime. The surviving mass is
the left side of (5). Averaging $j$ over a complete period gives
$$
  g_k(\ell)=1-\frac1\ell\sum_{j\bmod\ell}(1-h_j(\ell))^k
                   = k/\ell+O_k(1/\ell^2).
$$
For each unit $v$ with $G(v)\ne0$ there is exactly one bad $j$
by linearity, and for $G(v)=0$ there is none since $G(-t)=12$.
There are at most four excluded $v$. This proves the expansion
using $h_j(\ell)\ll1/\ell$. Also $1-g_k(\ell)$ is bounded
below in terms of $k$ by the strict local inequalities above.
The Chinese remainder theorem and nonnegativity bound the error
for $d$ by $d g_k(d)\le k^{\omega(d)}$, by allowing one incomplete
period. Choose $\epsilon_k\le\delta/2$ with $\epsilon_k A<1/4$
using this sieve's constants. The sum (3) is
$O_k(B^{1/4}(\log(2B))^k)$ by the Euler product bound. Mertens'
theorem proves (5), enlarging constants for bounded $B$.

## 4. The large primes

Write $K_j$ for the splitting field of $F_j$ and $D_j$ for its
absolute field discriminant. The [octic irreducibility theorem](unequal-irreducible.md)
applies to every $j\in\mathcal J$. Thus the character $\chi_j$
of the permutation action on the eight roots contains the trivial
character exactly once. Every linear character occurs with
multiplicity at most one by Frobenius reciprocity.

We have $[K_j:\mathbb Q]\le8!$ and $D_j\le(2B)^{O(1)}$.
For the latter bound multiply each root by 169 to get an algebraic
integer, all conjugates of size $O(B+1)$ by the root bound.
Monomials with individual exponents at most seven span the field.
Select a basis over $\mathbb Q$ from them and bound its trace
discriminant, a nonzero integer multiple of $D_j$. Likewise
$|\operatorname{disc}(F_j)|$ and $|F_j(0)|$ are nonzero and bounded
by fixed powers of $2B$.

Choose $T=(2B)^{A_0}$ with $A_0$ sufficiently large, larger in
particular than needed to dominate those bounds, 169, and the
lower cutoff in the theorem below. For primes $\ell>T$ the
Frobenius fixed-point count equals the number of unit roots.
Consequently
$$
 (1-h_j(\ell))L_\ell(1,\chi_j)=1+O(1/\ell^2),                 \tag{6}
$$
where the second factor is the local Artin factor. Indeed its
linear term is $\chi_j(\mathrm{Frob}_\ell)/\ell$ with bounded
higher coefficients at the precision needed here, since the
representation has fixed degree. These Euler factors are positive
for the permutation representation.

For $Z>T$ use [Cho, Lemke Oliver and Zaman, Theorem 3.1](https://arxiv.org/pdf/2510.02309#page=6)
over $\mathbb Q$ at both $T$ and $Z$. For a Galois field of
degree $n$ the lower cutoff is $3(n^n D_j)^{c_3}$.
Enlarging $A_0$ makes the multiplicative errors bounded above and
away from zero uniformly, since the degrees are bounded. Dividing
the two formulas for the same leading coefficient at one, (6)
gives
$$
 \frac{L_j(Z)}{L_j(T)}\asymp
 \frac{\log T}{\log Z}
 \exp\!\left(m_j\int_T^Z\frac{dy}{y^{2-\beta_j}\log y}\right). \tag{7}
$$
The exponent is zero unless the field has the exceptional zero
$\beta_j$ specified in that theorem. In that case $m_j\in\{0,1\}$
is the multiplicity of its exceptional character in $\chi_j$.
By [their Lemma 5.2 and §1](https://arxiv.org/pdf/2510.02309#page=10)
over $\mathbb Q$ this character is quadratic and nontrivial
(the Riemann zeta function has no zero in $(0,1)$).
Its primitive Dirichlet conductor is at most $D_j$ by the
discriminant tower formula for the associated quadratic subfield.
No Artin holomorphy conjecture is needed.

The intermediate product from $Y$ to $\min(Z,T)$ is bounded above
by one and below by a positive constant depending on $k$, since
$h_j(\ell)\ll1/\ell$ and $\log T/\log Y$ is fixed. If $Z\le T$,
then $\log(2B)\asymp\log R$ and this already suffices.
In every case, writing $Q_j$ for the exponential in (7) or one
when $Z\le T$, we have
$$
 L_j(Z)\asymp_k L_j(Y)\frac{\log(2B)}{\log R}\,Q_j,\qquad Q_j\ge1.
                                                                    \tag{8}
$$
In particular (4), (5) and (8) give the lower bound in (2).

## 5. Controlling the exceptional term

We give two routes to the upper bound. The first avoids any
recent strengthening of the real zero-free region.

**Classical zero estimate and specialization.** The generic
polynomial $F_j(T)$ over $\mathbb Q(j)$ is irreducible since
it is linear in $j$ and its two coefficients as a polynomial
in $j$ are relatively prime in $\mathbb Q[T]$, by $G(-t)=12$.
Its leading and cubic coefficients in $T$ are 169 and 8,
so it is primitive over the integers as well.

Its generic group contains a 7-cycle. For each sign the following
specialization has reduction $(T-a)Q(T)$ modulo 5. The list gives
the coefficients of $Q$ in **ascending** order.

| $t$ | $j$ | $a$ | $Q$ |
|---:|---:|---:|---|
| $1$ | $6$ | $1$ | $2,3,1,3,3,1,4,4$ |
| $-1$ | $3$ | $2$ | $1,2,0,1,3,3,3,4$ |

In each case $Q$ has no root in $\mathbb F_5$ and
$T^{5^7}\equiv T\bmod Q$, so each irreducible degree divides
seven and $Q$ is irreducible. To reproduce these small checks,
multiply the listed polynomial by $T-a$, evaluate $Q$ at
$0,\ldots,4$, and start with $T$ and take seven fifth powers
with remainder modulo $Q$. The squarefree factorization gives
a 7-cycle in the specialized group by Frobenius, hence in the
generic group by specialization.

By [Castillo and Dietmann, Corollary 1 and Lemma 1](https://arxiv.org/pdf/1602.00314#page=2)
with one parameter, only $O(B^{2/3})$ integers in our list can
give a smaller group. Indeed every proper subgroup has index at
least two and one can take the exponent loss $1/6$. For all the
others the transitive group on eight letters contains a 7-cycle.
If a nontrivial quadratic character occurs in the permutation
character, its kernel contains a point stabilizer, giving a
partition into two invariant blocks of size four (permuted as
a pair). A 7-cycle cannot act on these blocks: it must preserve
each and would then have order dividing $4!$. Thus $Q_j=1$
outside this exceptional set.

Within it, for every fixed $\epsilon>0$ we have
$Q_j\ll_\epsilon (2B)^\epsilon$. Indeed the integral in (7) is at
most $O(1)+\log^+(1/((1-\beta_j)\log T))$ by the substitution
$w=(1-\beta_j)\log y$. Use the classical
[Siegel bound, as stated by Wright, p. 3](https://arxiv.org/pdf/2111.14054#page=3)
$1-\beta_j\gg_\xi q^{-\xi}$ at conductor $q\le(2B)^{O(1)}$,
choosing $\xi$ sufficiently small. The constant here is ineffective.
For $\epsilon=1/(6k)$ the exceptional contribution to
$\sum_j(L_j(Y)Q_j)^k$ is $O_k(B^{5/6})$, absorbed by (5).
This proves the upper bound in (2) by (4) and (8).

**Optional shorter route.** Using instead the real zero gap
$(1-\beta)\log q>1/100$ for primitive quadratic characters of
conductor $q\ge3$ in [Guo, Theorem 1.1 (2026 preprint)](https://arxiv.org/pdf/2610.30476#page=2),
we have $(1-\beta_j)\log T\gg1$ directly. Thus $Q_j\ll1$
for every $j$ without discarding any specialization.

## 6. Scope

The [polynomial check in Lean](../../../lean/GrossCrossings/Directional/ThreePolynomialRoots.lean)
includes the root counts and the complete-period estimate for primes
$\ell\ge5$. It allows the leading coefficients to vanish at 13.
The sieve and the comparisons of Euler products remain analytic inputs.

The coefficient average in (5) is an average of local test
probabilities. The actual prime average used in (4) concerns the
**index** in progressions of small modulus. It does not locate a
prime $N_j(r)$ in a short progression of step $\asymp r^4$.
The [criterion for the cubic endpoint](unequal-prime-routes.md#1-one-progression-for-the-third-coefficient)
still requires a prime output for $j=o(r)$ on an unbounded
sequence of prime indices. Each specified fourth coefficient
requires prime outputs infinitely often at a **fixed** $j$.
Neither follows from (1) or (2). No arithmetic parameter has been
freed by replacing the specified octic with a different family.
