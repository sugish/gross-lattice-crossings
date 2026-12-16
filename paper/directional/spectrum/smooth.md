# Counting a coset without counting its residue classes

This is the analytic input for [shrinking targets](windows.md). The
modulus can be much larger than the primes being counted. Two facts
matter here. The prime divisors of the modulus are small, and the
number of characters needed to test the coset is subpolynomial.
We give the density argument because replacing the latter number by
the number of all unit classes loses the range of the result.

Let $Q\to\infty$ be eight times an odd squarefree number, with
$P^+(Q)\ll\log Q$. Put $L=\log Q$. A character modulo $Q$ is extended
by zero away from the units. Its nontrivial zeros are those of its
primitive inducing character, with multiplicity.

**Proposition.** Fix $0<b<B$. Suppose the nonprincipal real characters
modulo $Q$ have no zero in

$$
 \Re s\ge1-w,\qquad |\Im s|\le Q,\qquad wL\longrightarrow\infty.
$$

Let $E$ be a coset of index $h$ in the unit group whose quotient by
the underlying subgroup has exponent dividing two. Uniformly for
$Q^b\le y\le Q^B$ and all such cosets,

$$
 \sum_{\substack{p\le y\\p\bmod Q\in E}}\log p=(1+o(1))y/h.
 \tag{1}
$$

The zero-free hypothesis is only needed for primes. Without it one
still has $\#\{n\le y:n\bmod Q\in E\}\le(1+o(1))y/h$.
In fact $h\le4\cdot2^{\omega(Q)}=Q^{o(1)}$, by CRT. Here $\omega$
counts distinct prime factors. All constants may depend on the fixed
exponents and the constant in the smoothness bound.

## 1. Character sums

For every fixed $\kappa>0$ there exists $c>0$ such that, for every
nonprincipal real character modulo $Q$,

$$
 \left|\sum_{n\le u}\chi(n)\right|\ll_\kappa u Q^{-c}
 \qquad (u\ge Q^\kappa).
 \tag{2}
$$

Indeed, write $D\mid Q$ for its conductor. Apply the Graham–Ringrose
bound in [Goldmakher, Theorem 3.1](https://arxiv.org/pdf/0712.1574#page=8)
to the primitive character. The parameter $r=3$ of his Lemma 4
gives $D'\le8$. For fixed $k$, set $v=1/(8\cdot2^k-2)$ and
$u_0=(k+3)v$. The primitive sum of length $N$ is
$\ll_k N^{1-u_0}Q^{v+o(1)}$, since $P^+(D)\ll L$ and
the divisor count of $Q$ is $Q^{o(1)}$. Restoring coprimality to $Q$
by inclusion and exclusion costs at most another divisor factor.
Choose $k$ with $\kappa(k+3)>2$ and take $c\le v/2$.

The indicator of $E$ is $1/h$ times a signed sum of $h$ real
characters, including the principal character with sign $+1$.
Using (2) with $\kappa=b$ proves the integer assertion. The total
nonprincipal error is $O(yQ^{-c})=o(y/h)$.

## 2. A density bound near one

We adapt the two divisor weights and inner-product method of
[Pintz, Section 3](https://www.impan.pl/shop/en/publication/transaction/download/product/113108#page=6).
Here the freedom to take the length exponent $\kappa$ in (2) arbitrarily
small lets us shorten both weights. The proof uses Dirichlet series tails and
a smooth cutoff in the logarithm of the summation variable.

**Lemma.** For each $a>0$ there are $\eta,r_0>0$ such that, for
$0\le r\le r_0$, the number $J$ of pairs $(\chi,\rho)$ with
$\chi$ nonprincipal real modulo $Q$, $\rho=\beta+i\gamma$ a nontrivial
zero, $\beta\ge1-r$ and $|\gamma|\le Q^\eta$, satisfies

$$
 J\ll_a Q^{ar}.
 \tag{3}
$$

This bound needs no zero-free hypothesis. We include repeated copies
of a zero in the list of pairs. The height exponent depends on $a$.

### Detecting the zeros

Choose $\kappa=\min(a/40,1/40)$, reduce $c$ in (2) so that
$0<c\le\kappa$, and take $\eta=r_0=c/10$. Write

$$
 W=Q^\kappa,\qquad U=W^5,\qquad V=W^6,\qquad X=W^{10}.
$$

For $1\le A<B$ take $\lambda_{A,B}(d)$ equal to $\mu(d)$ for $d\le A$,
to $\mu(d)\log(B/d)/\log(B/A)$ for $A<d\le B$, and to zero above $B$.
Write $\Psi,\theta$ for the divisor sums of $\lambda_{U,V}$ and
$\lambda_{1,W}$ respectively. We use Graham's second-moment estimate
as stated in [Pintz, (3.31)](https://www.impan.pl/shop/en/publication/transaction/download/product/113108#page=8).
For the two choices of weights, the sum of the squared divisor sums
over $1<n\le z$ is $O(z/\log W)$ for $z>A$. This includes $U<z<V$
for the first weight. Consequently

$$
 \sum_{U<n\le X}\Psi(n)^2/n\ll1.
 \tag{4}
$$

For each listed pair,

$$
 \sum_{U<n\le X}\Psi(n)\theta(n)\chi(n)n^{-\rho}=-1+o(1).
 \tag{5}
$$

To see this, extend the sum to all positive integers. Expanding the two
finite divisor weights, a term with $\ell=[d,e]\le VW=W^7$ has inner
series $\chi(\ell)\ell^{-\rho}L(\rho,\chi)=0$. The series converges
by periodicity for $\beta>0$. At $n=1$ the summand is one and
$\Psi(n)=0$ for $2\le n\le U$.

For the tail $n>X$ the inner variable exceeds $X/\ell\ge W^3$.
Partial summation up to $Q^2$ using (2), and thereafter using the
period bound $Q$, gives a bound before the factor $\ell^{-\rho}$ of

$$
 \ll (1+Q^\eta)L\big(Q^{-c+2r}+Q^{-1+2r}\big).
$$

In this and subsequent expansions
$\sum_{d,e\le V}1/[d,e]\ll L^3$, by separating the gcd. Thus the
tail is $O(L^4 Q^{-c+\eta+(2+7\kappa)r})=o(1)$ uniformly.

### Inner products

Take a real smooth function $g$ supported in $[4\kappa,11\kappa]$
and equal to one on $[5\kappa,10\kappa]$. For each listed pair use
the vector

$$
 v_{\chi,\rho}(n)=g(\log n/L)\theta(n)\chi(n)n^{1/2-\rho}.
$$

By (4) and (5), its pairing with the common real vector
$\mathbf1_{U<n\le X}\Psi(n)/\sqrt n$ is within $o(1)$ of $-1$.

For different characters the product $\chi\overline{\chi'}$ is
nonprincipal modulo $Q$. Expand $\theta^2$ and put
$z=2-\rho-\overline{\rho'}$, so $0\le\Re z\le2r$.
The inner product uses the weight $g(\log n/L)^2 n^{-1+z}$.
Here $\ell=[d,e]\le W^2$, and the shortest inner scale is
$W^4/\ell\ge W^2$. By (2) and partial summation, each term costs
$\ll L(1+Q^\eta) Q^{-c} W^{22r}/\ell$. Summing gives

$$
 O(L^4 Q^{-c+\eta+22\kappa r})=o(1).
 \tag{6}
$$

For the same character expand the coprimality condition as well.
For a constant $A_Q$ independent of $t$ we have

$$
 \sum_{\substack{n\le t\\(n,Q)=1}}\theta(n)^2
 = A_Q t+O(W^2 2^{\omega(Q)}),\qquad 0\le A_Q\ll 1/\log W.
$$

The error counts at most one rounding error per triple of divisors.
For the coefficient, let $t$ tend to infinity at fixed $Q$ and
compare with the unrestricted second moment. Partial summation against
the same weight gives an error
$O_\kappa(Q^{-2\kappa+\eta+8\kappa r+o(1)})=o(1)$ and main term

$$
 A_Q L\int g(u)^2 e^{Lzu}\,du
 \ll_\kappa \frac{W^{22r}}{1+L^2|\gamma-\gamma'|^2}.
$$

For the last bound integrate twice by parts against the entire complex
exponential when $L|\gamma-\gamma'|>1$. Otherwise bound it directly.

In each interval of ordinates of length $1/L$ the same character has
$O(1+rL)$ listed zeros. This is [Pintz, Lemma 1, (3.9)–(3.10)](https://www.impan.pl/shop/en/publication/transaction/download/product/113108#page=5)
with width $r+1/L$. For clarity, at $\sigma=1+r+1/L$ and the midpoint
ordinate, every such zero contributes $\gg1/(r+1/L)$ to the real
part of the sum of reciprocal distances in the logarithmic derivative
of the completed primitive function, by the real-part formula from its
Hadamard product. That sum is $O(L+1/(r+1/L))$
by the gamma factor and the absolutely convergent Euler product.
This argument counts multiplicities.

Summing the decaying bound over these intervals shows that each row
of absolute inner products sums to at most
$O_\kappa((1+rL)W^{22r})+o(1)J$, with a uniform small term. Pair
the sum of all vectors with the common vector. Cauchy–Schwarz gives

$$
 J^2/4\ll_\kappa J(1+rL)W^{22r}+o(1)J^2.
$$

The [Lean Gram estimate](../../../lean/GrossCrossings/Directional/DensityGram.lean)
checks this finite inequality and the absorption step under the norm,
pairing and row bounds. Absorb the final term and use $22\kappa<a$ to get (3). The argument
allows the same ordinate for different characters and requires no
separation between the ordinates of one character.

## 3. From the density bound to the prime count

Take $a=b/4$ in (3) and $T=Q^\eta$. Let $f$ be a fixed smooth real
function compactly supported inside $(0,\infty)$. Its Mellin
transform $G(s)$ is $O_f((1+|\Im s|)^{-2})$ on the closed critical strip.
For $Q^{b/2}\le x\le Q^B$, [Helfgott, Lemma 4.1, (4.1)–(4.3)](https://arxiv.org/pdf/1305.2897#page=31)
with additive frequency zero gives, for each nonprincipal real character,

$$
 \sum_n\Lambda(n)\chi(n) f(n/x)
 =-\sum_\rho G(\rho)x^\rho+O_f(1+L/\sqrt x+\omega(Q)\log(2x)).
$$

The lemma applies to the primitive character. The weight vanishes
near zero, so the residue involving $L'/L$ at one vanishes. The last
error covers omitted prime powers when inducing to $Q$.

Sum absolute errors over the nonprincipal real characters and divide
by $x$. There are $Q^{o(1)}$ characters. Zeros above height $T$ cost
$O_f(Q^{o(1)}\log(QT)/T)$, and those with $\beta<1-r_0$ below that
height cost $O_f(Q^{o(1)}x^{-r_0}L)$, by the usual unit-interval
zero count $O(\log(Q(2+|t|)))$ and the decay of $G$. The count follows
also from the logarithmic derivative just used, evaluated at $2+it$.
For the remaining zeros use (3) and the zero-free hypothesis.
If $w\le r_0$, their relative cost is bounded by a constant times

$$
 Q^{ar_0} x^{-r_0}
 +\log x\int_w^{r_0} Q^{ar} x^{-r}\,dr
 \ll_{b,B}\exp(-bwL/4)=o(1).
$$

If $w>r_0$ there are none. The principal sum is
$x\int f+o(x)$ by the ordinary prime number theorem, including the
negligible cost of deleting primes dividing $Q$. Expand the coset
indicator and divide by $h$. The smoothed count is
$(x/h)(\int f+o(1))$ uniformly.

Use fixed smooth majorants and minorants of $\mathbf1_{(1/2,1]}$
with integrals arbitrarily close to $1/2$. Positivity after returning
to the coset gives a uniform relative estimate on $(x/2,x]$.
Prime powers of exponent at least two cost $O(\sqrt x\log^2 x)$,
negligible because $h=Q^{o(1)}$. Sum dyadically down to $Q^{b/2}$,
bounding the leftover trivially by $O(Q^{b/2}\log Q)=o(y/h)$.
This proves (1). The lower bound on $y$ is a fixed positive power
of the modulus, with no requirement that $y\ge Q$.
