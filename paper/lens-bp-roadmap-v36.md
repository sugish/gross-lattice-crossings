# A BP approach to the sequential growth question for finite groups

**Exploratory research note, v36.** The main conclusion below is conditional on
the topological comparison and detection in Sections 3 and 4. Both arguments
are supplied for review. The elementary calculations in Sections 1 and 2
stand on their own. The BP identities used in Section 4 are published results.
This note makes no priority claim or claim of a completed Lean verification.

## Question and conventions

Use the reduced convention in which $k+1$ open sets suffice when
$\mathrm{TC}_r\le k$. Put $E_nG=G^{*(n+1)}$ with diagonal action and
$B_nG=E_nG/G$. For a nontrivial finite group $G$ and a fixed integer $r\ge2$,
write

$$
T_r(n)=\mathrm{TC}_r(B_nG),\qquad
\alpha^r_G(t)=\#\{n\ge1\mid T_r(n)\le t\}.
$$

This uses the indexing in [Kishimoto–Minowa, Section 5, (5.1) and
Problems 5.5–5.6](https://arxiv.org/pdf/2604.27514#page=12).
In [Minowa, Problem 7.6](https://arxiv.org/pdf/2612.15373#page=19)
the index of the Milnor stage in the counting set should run over the
variable being counted. For $G=1$ the count is infinite.

Let $p$ be the least prime divisor of $|G|$. The proposed estimate is

$$
rn-O_{p,r}(\log(2+n))\le T_r(n)\le rn,
\qquad
\alpha^r_G(t)=t/r+O_{p,r}(\log(2+t)).
$$

The new step to scrutinize is the choice of a box with **unequal**
side lengths just below the available dimension. It isolates a single
binomial coefficient of the exact valuation required by a published
Brown–Peterson homology calculation.

## 1. An elementary isolation lemma

Let $p$ be any prime, including 2. Take $A\ge1$ and $u\ge0$ with
$p^u\mid A$. Write

$$
W=p^r-1,\quad w_i=(p-1)p^{i-1}\quad(1\le i\le r),\qquad
s=\nu_p\binom{2A}{A},\qquad m_i=A+s w_i.
$$

Assume $sW<p^u$. Set $j_1=2A$ and $j_i=A$ for $2\le i<r$, and put

$$
P(X)=\prod_{i<r}(X_i-X_r)^{j_i}.
$$

In the integer polynomial truncated by $X_i^{m_i+1}=0$, the coefficient
of $\prod_i X_i^A$ has valuation $s$. Every other surviving coefficient
is divisible by $p^{s+1}$.

**Proof.** Each exponent vector $a$ occurring in $P$ has sum $rA$. If
$0\le a_i\le m_i$ for all $i$, then $\sum_i(m_i-a_i)=sW$. Thus
$|a_i-A|\le sW<p^u$. For $0<q<p^u$, the identities

$$
\nu_p\binom{2A}{A\pm q}=s+\nu_p(A)-\nu_p(q),\qquad
\nu_p\binom{A}{q}=\nu_p(A)-\nu_p(q)
$$

follow by taking valuations in the quotient of the first binomial by
the central binomial, and in the product formula for the second.
Indeed $\nu_p(A\pm h)=\nu_p(h)$ for $1\le h<p^u$. The first quotient
uses numerator $A(A-1)\cdots(A-q+1)$ and denominator
$(A+1)\cdots(A+q)$. Symmetry covers the negative shift.

The coefficient at $a$ is, up to sign,
$\binom{2A}{a_1}\prod_{2\le i<r}\binom{A}{a_i}$.
If one of the first $r-1$ exponents differs from $A$ there is at least
one extra factor of $p$. Otherwise $a_r=A$ by homogeneity. The product
over $2\le i<r$ is empty for $r=2$. This proves the assertion.

## 2. The dimension budget

Fix $n\ge2$, let $L=\lfloor\log_p n\rfloor$, $B=\lfloor(n-1)/2\rfloor$,
and take $M=p^u$ to be the smallest power of $p$ strictly larger than
$WL$. Choose

$$
A=M\left\lfloor\frac{B-w_r L}{M}\right\rfloor .
$$

For fixed $p,r$ this is positive for all sufficiently large $n$. Whenever
$A\ge1$, we have $2A\le n-1$ and $s\le L$ by the factorial valuation
formula (each summand is 0 or 1). Hence $sW<M$ and
$2m_i+1\le n$ simultaneously for all $i$.
For $L\ge1$ we have $M\le pWL$, so

$$
2rA>rn-2r\bigl(1+(w_r+pW)L\bigr).
$$

Consequently, it would suffice to prove $T_r(n)\ge2rA$ under the
hypotheses of Section 1 and $2m_i+1\le n$.

## 3. Topological comparison to be checked

Choose $H=C_p\le G$ and put $Y=B_nH$. Let $c:Y\to BH$ classify the
Milnor covering. Compose $c^r$ with the map on classifying spaces induced by

$$
H^r\longrightarrow D=H^{r-1},\qquad
(h_1,\ldots,h_r)\longmapsto(h_1-h_r,\ldots,h_{r-1}-h_r).
$$

Call this composite $d:Y^r\to BD$. The proposed comparison is that $d$
factors up to homotopy through $B_kD$ for $k=T_r(n)$.

**Argument.** Pull back the $k+1$ open sets for the sectional category
of the diagonal along $Y^r\to(B_nG)^r$. On each such set the $r$ maps to
$B_nG$ are homotopic. Compose with $B_nG\to BG$. For a loop in a component,
the coordinate homomorphisms to $H$ consequently give mutually conjugate
elements in $G$. The elements are equal in $H$. Indeed, conjugating one
nonidentity element of $H$ to another normalizes $H$, and the normalizer
modulo the centralizer has order dividing both $p-1$ and $|G|$. See
[Minowa, Lemma 6.9](https://arxiv.org/pdf/2612.15373#page=18).
The identity case is immediate.

Thus the principal $D$-cover classified by $d$ has trivial monodromy
over each component. These open sets in a finite polyhedron are locally
path connected, so this gives a section on each set. A subordinate
partition of unity and the local sections give an equivariant map of the
total space to $D^{*(k+1)}$. More explicitly, at a point of a fiber use
the deck element relative to the chosen section in each coordinate of
positive weight. Passing to the quotient classifies the same cover via
$B_kD\to BD$. This argument only requires the homotopies of the coordinate
maps on the planner domains. It does not assume a general monotonicity
theorem for sequential complexity under subgroup inclusions.

Use $p$-local Brown–Peterson cohomology and its complex orientation. Let
$x\in BP^2(BH)$ be the first Chern class of a faithful character of $H$,
and let $X_i$ be its pullback via $c$ in the $i$-th factor. For the
$i$-th character class $y_i$ on $BD$, the formal group law gives

$$
d^* y_i=F(X_i,[-1]_F X_r)=(X_i-X_r)\,U(X_i,X_r),
\qquad U(0,0)=1.
$$

Divisibility follows by substituting $X_i=X_r$ in the power series.
On the finite source these positive-filtration variables are nilpotent,
so $U$ evaluates to a unit. If $P(X)$ is nonzero in $BP^{2rA}(Y^r)$,
then $d^*(\prod y_i^{j_i})\ne0$. Since $BP$ is connective and
$\dim B_kD=k$, this forces $k\ge 2rA$. Compare the real projective
argument in [Davis, Theorem 2.1](https://arxiv.org/pdf/1801.06006#page=4).

## 4. Proposed detection in BP homology

The required primary sources are [Johnson–Wilson, Theorem 1.1,
pp. 428–429](https://math.jhu.edu/~wsw/papers2/math/25-BP-p-groups-J5W-1985.pdf#page=3)
and [equations (2.4)–(2.15), pp. 431–432](https://math.jhu.edu/~wsw/papers2/math/25-BP-p-groups-J5W-1985.pdf#page=6),
together with [Johnson–Wilson–Yan, Section 2, pp. 120–123](https://math.jhu.edu/~wsw/papers2/math/27-p-group-2-J6WYan1-1994.pdf#page=4).
Use the reduced homology generators $z_a\in\widetilde{BP}_{2a-1}(BH)$
for $a\ge1$, with $z_a=0$ for $a\le0$. Their indexing satisfies
$x\cap z_{a+1}=z_a$ for $a\ge1$ and $x\cap z_1=0$. Choose the
orientation of the character to agree with this convention.

The map $c:Y\to BH$ is an $n$-equivalence because its homotopy fiber
$E_nH$ is $(n-1)$-connected. See [Kishimoto–Minowa, Section 2,
Lemma 2.3](https://arxiv.org/pdf/2604.27514#page=4).
Its mapping cone has zero reduced integral homology through degree $n$.
The connective homology Atiyah–Hirzebruch spectral sequence of this
cone gives the same vanishing for $BP$ homology. Hence $z_{m_i+1}$
lifts to a class on $Y$ since $2m_i+1\le n$.

Cap $P(X)$ with the external product of these lifts, push forward along
$c^r$, then project to the smash product of the $r$ copies of $BH$.
By naturality and the external product formula for cap products, the
result is the external-product image of the following element of
$T=\bigotimes_{BP_*}^r\widetilde{BP}_*(BH)$, where the bracket denotes
a tensor of the corresponding $z$ classes.

$$
\sum_a [X^a]P\ [m_1+1-a_1,\ldots,m_r+1-a_r].
$$

The Euler classes have even degree. The cap products on each factor
have odd degree and hence no basepoint summand. This calculation only
needs the external product map out of $T$.

For each surviving tensor the sum of its indices minus $r$ equals $sW$.
By [Johnson–Wilson–Yan, Lemma 2.4](https://math.jhu.edu/~wsw/papers2/math/27-p-group-2-J6WYan1-1994.pdf#page=4)
with $j=0$, $v_0=p$ and $t=s+1$, its dimension $r+2sW$ is strictly less
than $r+2(s+1)W$, so it is killed by $p^{s+1}$. Section 1 leaves only
the central term. For $s>0$,
[Johnson–Wilson–Yan, Corollary 2.9](https://math.jhu.edu/~wsw/papers2/math/27-p-group-2-J6WYan1-1994.pdf#page=7)
gives

$$
p^s[1+s w_1,\ldots,1+s w_r]=\pm v_r^s[1,\ldots,1].
$$

The formula for $s=0$ is immediate. The external-product image of the
bottom tensor is the toral class $\gamma_r$, whose annihilator by
Johnson–Wilson, Theorem 1.1, is $(p,v_1,\ldots,v_{r-1})$.
Thus $\pm u_0 v_r^s\gamma_r\ne0$ for the $p$-local unit
$u_0=\binom{2A}{A}/p^s$. This is the proposed detection of $P$.
It avoids any assumption of a Künneth isomorphism for the finite stages.

## 5. Independent algebra check by Cramer's rule

Here is an alternative derivation of the two tensor identities needed
above from the elementary series relations. It works at any prime.
For comparison, [Davis, Theorems 1.1 and 1.11](https://www.lehigh.edu/~dmd1/BPsymm2.pdf)
uses related determinant systems at $p=2$ modulo higher filtration.

Write $R=BP_*=\mathbb Z_{(p)}[v_1,v_2,\ldots]$, $v_0=p$ and
$I_j=(v_0,\ldots,v_{j-1})$. From the series congruences of
Johnson–Wilson (2.7)–(2.8) or Johnson–Wilson–Yan (2)–(3),

$$
[p]_F(x)/x=\sum_{j\ge0}v_j f_j(x),\qquad
f_j(x)=x^{p^j-1}+\text{terms of higher degree}.
$$

Indeed the coefficient in degree $p^j-1$ is $v_j$ modulo $I_j$, and
in degrees below $p^{j+1}-1$ it lies in $I_{j+1}$. Assign the remaining
terms to earlier generators coefficient by coefficient.

Work first on the free $R$-module with basis $e_a$ for
$a\in\mathbb N^r$ (including zero). Let $X_i$ lower $a_i$ by one,
giving zero at the boundary. Map $e_a$ to $[1+a_1,\ldots,1+a_r]$
in $T$. Each series $[p]_F(X_i)/X_i$ maps every vector to zero by the
individual cyclic relations. Here division means evaluating the
already divided series. Multiplication by any other series in the
shifts preserves these relations because the shifts commute. Every
series evaluation on a fixed vector is finite.

Let $D$ be the determinant with rows $i=1,\ldots,r$ and columns
$(f_j(X_i))_i$ for $j=0,\ldots,r-1$. Let $D_j$ replace column 0 by
$(f_j(X_i))_i$ for $j\ge r$ and put $Q=-\sum_{j\ge r}v_jD_j$.
Cramer's rule gives $p^tD^t=Q^t$ after mapping any input to $T$,
since $pD-Q$ is in the ideal of the cyclic relations.

Put $c_i=p^{i-1}-1$, $\delta=\sum c_i$. Among terms of lowest total
degree, take the lexicographically largest exponent with coordinate
$r$ most significant, then $r-1$, and so on. For $D$ this degree is
$\delta$ and the leading term is $X^c$. For $Q$ it is $\delta+W$ and
the leading term is $\pm v_r X^{c+w}$. This follows by assigning the
largest exponent to the most significant coordinate in the determinant.
The exponent vectors add when taking powers.

For clarity, order the $e_a$ by **increasing** total index and within
each total by **decreasing** lexicographic order. In this order

$$
D^t e_{a+t c}=e_a+\text{a linear combination of earlier vectors}.
$$

Indeed every other surviving shift either lowers the total further or
subtracts a lexicographically smaller vector of the same total.
There are finitely many earlier vectors. Triangular elimination expresses
$e_a$ as $D^t$ applied to a vector of the form
$e_{a+t c}+\sum_{b\text{ earlier than }a}\lambda_b e_{b+t c}$.

If $|a|<tW$, all these inputs have total index below $t(\delta+W)$,
so $Q^t$ kills them. Thus $p^t e_a$ maps to zero. If $a=tw$, every
earlier input of the same total is lexicographically larger than
$t(c+w)$, and no exponent of $Q^t$ at this total can equal that input.
At matching total, equality of exponent vectors is necessary for
survival. Only the leading term on $e_{t(c+w)}$ remains, giving
$\pm v_r^t e_0$ in the target. These are precisely the two special
cases used in Section 4. No determinant has been inverted or cancelled.

## 6. Conditional conclusion and checks still needed

If the comparison and cap-product detection above hold with the stated
finite-stage conventions, Section 2 yields $T_r(n)\ge rn-O_{p,r}(\log(2+n))$.
The bounds $n\le T_r(n)\le rn$ are (5.1) of Kishimoto–Minowa. Thus every
index counted by $\alpha_G^r(t)$ is at most $t$, and the proposed bound
then restricts it to $t/r+O_{p,r}(\log(2+t))$. All indices up to
$\lfloor t/r\rfloor$ are counted. This proves the proposed estimate
conditionally and would give the limit $1/r$ without any monotonicity
hypothesis.

The main checks for an independent reader are the comparison with
the simultaneous difference cover in Section 3 and the use of lifted
homology classes, cap products and the smash-product projection in
Section 4. The cited results supply the cyclic series and tensor
identities. They do not state this application to sequential growth.
Independent external review and a formalization of these steps
remain outstanding. The [Lean valuation lemmas](../lean/GrossCrossings/Directional/LensCenter37.lean)
address the binomial shifts in Section 1. The logarithmic
estimate alone does not bound the jumps of $\alpha_G^r$ by a constant.
