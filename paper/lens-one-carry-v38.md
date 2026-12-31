# A single carry at the prime-order boundary

**Review draft v38.** The numerical isolation below is elementary. The
topological conclusion is conditional on the cap-product detection in
[the BP roadmap, Sections 3–4](lens-bp-roadmap-v36.md) in the finite lens
space model. We give the details of this application for review. There is
no claim of a complete Lean verification.

Let $p$ be any prime and $r\ge2$. Put
$$
 Q=p^u,\qquad m=Q-1,\qquad d=2m+1,\qquad X=S^d/C_p .
$$
Write $T=T_{p,r}(m)$ for reduced sequential topological complexity and
$D=D_{p,r}(m)$ for the reduced sectional category of the [simultaneous
difference cover](lens-diagonal-v38.md) of $X^r$. Its character is
$(g_1,\ldots,g_r)\mapsto(g_2-g_1,\ldots,g_r-g_1)$.

**Proposed bound.** Assume
$$
 u\ge r+1,\qquad p^r+(r-2)p^2\le Q-Q/p . \tag{1}
$$
Then, subject to the detection above,
$$
 T=D\ge 2(r-1)Q .
$$
For odd $p$, (1) holds for all $u\ge r+1$, since
$(p-2)p^{r-2}\ge r-2$. At $p=2$ it holds for $u\ge r+2$, using
$2^{r-2}\ge r-2$, and also at $(r,u)=(2,3)$.

## 1. Choice of exponents

Set $w_i=(p-1)p^{i-1}$, so $\sum_{i=1}^r w_i=W=p^r-1$.
For $3\le i\le r$ choose multiples $b_i$ of $p^2$ with
$$
 b_i>w_i,\qquad B=\sum_{i=3}^r b_i,\qquad B+p^2\le Q-Q/p .
$$
Taking $b_i=w_i+p^2$ gives exactly (1). The simpler uniform choice
$b_i=p^r$ also works if $(r-1)p^r\le Q-Q/p$. Empty sums are zero.

Define
$$
 e_1=Q/p+B,\quad e_2=Q-Q/p,\quad e_i=Q-b_i\ (i\ge3),\qquad
 m_i=e_i+w_i .
$$
The $e_i$ are positive multiples of $p^2$. For $i=1,2$ one has
$e_i\le Q-p^2$ and $w_i<p^2$. For $i\ge3$ use $b_i>w_i$.
Thus $m_i\le m$ in every coordinate. Put
$$
 E_2=e_1+e_2=Q+B,\qquad E_i=e_i\ (i\ge3),\qquad
 P(X_1,\ldots,X_r)=\prod_{i=2}^r (X_i-X_1)^{E_i}.
$$
Its total exponent is $\sum E_i=\sum e_i=(r-1)Q$.

**Isolation.** Among monomials $X^a$ of $P$ with $a_i\le m_i$ for
every $i$, only $X^e$ has coefficient of valuation one. All others
have coefficients divisible by $p^2$.

Indeed the absolute coefficient at $e$ is $\binom{Q+B}{e_2}$.
The leading base-$p$ digit of $e_2$ is $p-1$ in position $u-1$,
with lower digits zero. Since $Q/p\le e_1<Q$, the addition has
exactly one carry, so Kummer gives valuation one.

For any surviving exponent vector, $a_i\le e_i$ for $i\ge3$. Thus
$$
 0\le\sum_{i=3}^r(e_i-a_i)
   =(a_1-e_1)+(a_2-e_2)\le w_1+w_2=p^2-1 .
$$
In particular $-w_2\le a_1-e_1\le w_1$ and
$-w_1\le a_2-e_2\le w_2$. Every shift has magnitude less than $p^2$,
even when $W$ is much larger. Up to sign the coefficient is
$\binom{E_2}{a_2}\prod_{i=3}^r\binom{e_i}{a_i}$.
For $0<h<p^2$ the factorial quotients give
$$
 \begin{aligned}
 \nu_p\binom{E_2}{e_2+h}&=1+\nu_p(e_1)-\nu_p(h),\\
 \nu_p\binom{E_2}{e_2-h}&=1+\nu_p(e_2)-\nu_p(h),\\
 \nu_p\binom{e_i}{h}&=\nu_p(e_i)-\nu_p(h)\quad (i\ge3).
 \end{aligned}
$$
Here $\nu_p(e_i\pm j)=\nu_p(j)$ for $0<j<p^2$.
Every nonzero shift in indices $2,\ldots,r$ costs at least one more
factor of $p$. If none shifts, homogeneity fixes $a_1$ as well.

## 2. The proposed detection

Use connective $p$-local $BP$. Let $c:X\to BC_p$ classify the sphere
cover and write $X_i$ for the pullback on factor $i$ of the standard
first Chern class $x$. In the notation of
[Johnson–Wilson, (2.9)–(2.14)](https://math.jhu.edu/~wsw/papers2/math/25-BP-p-groups-J5W-1985.pdf#page=6),
$x\cap z_{j+1}=z_j$ with $z_j=0$ for $j\le0$.
The lens space is the $d$-skeleton in the infinite lens model.
Connectivity of $BP$ gives surjectivity of $c_*$ through degree $d$
by the relative cell filtration. Thus each $z_{m_i+1}$ lifts in degree
$2m_i+1\le d$.

Cap $P$ with the external product of the lifts, push forward along
$c^r$ and project to the smash product. Naturality and the external
cap formula give the image of
$$
 \sum_a [X^a]P\ [m_1+1-a_1,\ldots,m_r+1-a_r]
$$
under the external product of the reduced $BP$ homology modules.
The bracket denotes the tensor of the corresponding $z$ classes.
Each factor after capping is in odd degree, with zero coefficient-ring
summand. The polynomial truncation in Section 1 only records which
tensors survive this cap calculation.

Every surviving tensor has degree $r+2W<r+4W$.
[Johnson–Wilson–Yan, Lemma 2.4](https://math.jhu.edu/~wsw/papers2/math/27-p-group-2-J6WYan1-1994.pdf#page=4)
with $j=0,t=2$ kills it under $p^2$. Isolation leaves only a
$p$-local unit times
$$
 p[1+w_1,\ldots,1+w_r]=\pm v_r[1,\ldots,1]
$$
by [their Corollary 2.9](https://math.jhu.edu/~wsw/papers2/math/27-p-group-2-J6WYan1-1994.pdf#page=7).
The image of the bottom tensor is the toral class $\gamma_r$.
Its annihilator is $(p,v_1,\ldots,v_{r-1})$ by
[Johnson–Wilson, Theorem 1.1](https://math.jhu.edu/~wsw/papers2/math/25-BP-p-groups-J5W-1985.pdf#page=3).
Thus $v_r\gamma_r\ne0$ at every prime, including two. This uses no
Künneth isomorphism at finite stages.

Let $f:X^r\to B(C_p^{r-1})$ classify the difference cover.
For the corresponding coordinate Chern classes $y_i$ one has
$$
 f^*y_i=F(X_i,[-1]_F X_1)=(X_i-X_1)U(X_i,X_1),\qquad U(0,0)=1.
$$
The formal group series vanishes on the diagonal and has linear term
$X_i-X_1$. The positive-filtration variables are nilpotent on the
finite source, so $U$ evaluates to a unit. Detection of $P$ therefore
detects $f^*(\prod y_i^{E_i})$. The join criterion factors $f$ through
a $D$-dimensional complex, so connectivity forces $D\ge2(r-1)Q$.
Since this is at least $(r-1)d+1$, the
[sequential comparison, (1)](lens-sylow-sequential-v37.md) at $j=D$
gives $T=D$.

## 3. Arithmetic spot checks

From the repository root run `node paper/check-lens-one-carry-v38.mjs`
to [recompute the following table](check-lens-one-carry-v38.mjs).
The code uses only Node's standard library.

For $b_i=w_i+p^2$, enumerate the nonnegative tuples
$(m_1-a_1,m_2-a_2,e_3-a_3,\ldots,e_r-a_r)$ of sum $p^2-1$.
Compute the unsigned coefficients as exact binomial products modulo
$p^2$. In each row only the indicated central residue was nonzero.

| $(p,r,u)$ | Number of tuples | Central residue |
|---|---:|---:|
| $(2,2,3)$ | 4 | 2 |
| $(2,4,6)$ | 20 | 2 |
| $(3,3,4)$ | 45 | 6 |
| $(3,4,5)$ | 165 | 6 |
| $(5,3,4)$ | 325 | 15 |

These checks concern the integer coefficients only.
