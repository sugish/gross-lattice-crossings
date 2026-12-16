# Joint smoothness at distinct moment orders

Use the same random profinite unit $u$ and the same Euler factors
$\mathcal F_k(u)$ as in [the critical law, Section 1](critical-law.md).
For a real $s\ge9/2$ write $\delta=s-9/2$ and

$$
\mathcal S_s(u)=2^{-2\delta/3}
    \sum_{k\ge2} k^{-\delta}\mathcal F_k(u).
$$

The coefficient agrees with $b_{k,s}$ in Section 5 of that note.
In particular $\mathcal S_{9/2}=\mathcal S$.

**Theorem.** For every fixed list $9/2\le s_1<\cdots<s_n$, the law of
$(\mathcal S_{s_1},\ldots,\mathcal S_{s_n})$ has a Schwartz density on
$\mathbb R^n$. This holds also under conditioning on any fixed reduced
residue class. Consequently its covariance matrix is positive definite.

For each degree choose one of the moment statistics in the
[critical-law note](critical-law.md). At $s=9/2$ subtract the Haar
moment, and at $s>9/2$ multiply the moment by $p^{3/2-s/3}$. The
resulting vector over primes converges jointly to the law above,
in every finite Wasserstein distance of order at least one. Indeed
the finite congruence approximation in Sections 2–3 of that note
uses the same unit residue for every coordinate. For a finite list
the coordinate errors add, and $2^{-2\delta/3}k^{-\delta}\le1$
preserves the tail estimates. Repeated degrees would give identical
limiting fluctuations, so the distinctness assumption is essential.

We prove joint smoothness by a uniform Fourier estimate in every
direction. The problem is cancellation between powers of $k$, since
the signs for all $kr^2$ in a single square class coincide at every
odd prime away from $r$.

## 1. A uniformly invertible matrix of square classes

We follow Sections 1–2 of the [scalar proof](critical-smooth.md).
Condition first on the residue modulo $\operatorname{lcm}(8,m)$,
where $m$ is the given progression modulus. We can mix these finitely
many classes at the end. At frequency $T>0$ set $L=\log T$,
$X=T^{3/2}$ and $\mathcal Q=\{q\text{ prime}:X<q\le2X\}$. Write

$$
\mathcal F_k=A_k P_k,\qquad
P_k=\prod_{q\in\mathcal Q}(1+\sigma_{kq}Z_q/q),\qquad
\sigma_{kq}=\left(\frac{-k}{q}\right),\quad Z_q=\left(\frac{u}{q}\right).
$$

The $A_k$ are the nonnegative exterior coefficients of the scalar proof,
including the deterministic factors $(1-\sigma_{kq}^2/q^2)^{-1}$ on
the block. The signs $Z_q$ in the block remain independent and uniform.

For every $d=2\ell$ with $\ell$ an odd prime we have $A_d>0$ almost
surely and, uniformly in $d$, $T$, the exterior signs and $r\ge1$,

$$
 \frac{A_{dr^2}}{A_d}
 \ll r^{-8}\,2^{\omega(r)}\prod_{q\mid r}(1+1/q)
 \ll r^{-6}.
 \tag{1}
$$

Indeed the odd Euler factors are identical away from $r$. At each
odd prime dividing $r$ an exterior factor, if removed, gives a ratio
at most $1+1/q$, and removing a deterministic block factor gives a
ratio at most 1. Both indices are even so both indicators modulo 4
vanish. Finally, for $w\ge1$,
$2^{-w}\binom{2^{w-1}}2=2^{w-3}-1/4$, and $\omega(d)=2$.
This proves the coefficient bound in (1). All the cancellations of
Euler products can be made on a single event of probability one,
by first taking finite products and then passing to their limits.

Put $\delta_i=s_i-9/2$. For any choice of distinct $d_j=2\ell_j$
in increasing order, consider the random matrix

$$
 D_{ji}=\sum_{r\ge1}\frac{A_{d_jr^2}}{A_{d_j}}\,(d_jr^2)^{-\delta_i}.
$$

By (1) and the term $r=1$ there is an absolute constant $C\ge1$ with

$$
 d_j^{-\delta_i}\le D_{ji}\le C d_j^{-\delta_i}.
$$

We can fix the $d_j$ depending only on the degree list so that
$\|D^{-1}\|$ is uniformly bounded. This is immediate for $n=1$.
Otherwise put $\eta=\min_{i<n}(\delta_{i+1}-\delta_i)>0$ and choose
consecutive ratios $d_{j+1}/d_j\ge R$ with
$(n!-1)C^nR^{-\eta}<1/2$. In the determinant expansion the reverse
permutation gives a term of magnitude at least

$$
 P_*=\prod_{j=1}^n d_j^{-\delta_{n+1-j}} .
$$

Every other permutation gives a term of magnitude at most
$C^nR^{-\eta}P_*$. For the product of the pure powers, swapping
any adjacent increasing pair of exponents raises the product by
at least $R^\eta$. Repetition reaches the reverse permutation.
It follows that $|\det D|\ge P_*/2$. The entries are bounded by $C$,
so the adjugate formula gives the asserted uniform inverse bound.

For every unit vector $\theta\in\mathbb R^n$ define

$$
 f_\theta(k)=\sum_{i=1}^n\theta_i\,2^{-2\delta_i/3}k^{-\delta_i}.
$$

We have $|f_\theta|\le\sqrt n$. Since the extra diagonal factors
$2^{-2\delta_i/3}$ are fixed and positive, for some $j$ we have

$$
 \left|\sum_{r\ge1} A_{d_jr^2}\, f_\theta(d_jr^2)\right|
 \ge c A_{d_j}
 \tag{2}
$$

with $c>0$ depending only on the degrees. The index $j$ may depend
on the exterior signs and on the Fourier direction.

## 2. Uniform Fourier decay

Let $K=\lceil L^3\rceil$. By the moment bounds (1)–(2) in the
scalar proof we may assume

$$
 \sum_k A_k\le L^2,\qquad \min_j A_{d_j}\ge L^{-2},\qquad
 \sum_{k>K} A_k\le L^{-3}.
$$

The probability discarded is $O_N(T^{-N})$ for every $N$.
Indeed each of the finitely many $d_j$ has a fixed positive coefficient,
so the same reciprocal moment bound used for $A_6$ applies. All implied
constants here may depend on the degree list and fixed progression.

Condition on the exterior signs. In the phase
$T\sum_k A_k f_\theta(k)P_k$, the linear part is $\sum_q u_q Z_q$ with

$$
 M_q=\sum_k A_k f_\theta(k)\sigma_{kq},\qquad u_q=TM_q/q,
 \qquad q\in\mathcal Q.
$$

For the index $j$ of (2), the average over $q\in\mathcal Q$ of
$\sigma_{kq}\sigma_{d_jq}$ is 1 when $kd_j$ is a square and $k\le K$.
For the other $k\le K$ it is $O(L^{-6})$ by Siegel–Walfisz as in
Section 3 of the scalar proof. The modulus is at most $4d_jK$,
with $d_j$ fixed before $T$ tends to infinity. Since $d_j$ is
squarefree, the square condition is exactly $k=d_jr^2$. Thus

$$
 \frac1{|\mathcal Q|}\sum_{q\in\mathcal Q} M_q\sigma_{d_jq}
 =\sum_{r\ge1} A_{d_jr^2}f_\theta(d_jr^2)
     +O(L^{-6}L^2+L^{-3}).
$$

The absolute value of this average is at least $(c/2)L^{-2}$ for
large $T$, uniformly in $\theta$. Cauchy–Schwarz gives
$\sum_{q\in\mathcal Q}u_q^2\gg T^{1/2}L^{-5}$, while
$\max_q|u_q|\le \sqrt n\,TL^2/X=o(1)$.

The rest of the scalar proof uses only the upper bound for the sum
of absolute coefficients, here
$\sum_k|A_k f_\theta(k)|\le\sqrt n\,L^2$. In particular (4) there
holds for every sign monomial. For each fixed positive integer $r$
the nonlinear remainder has conditional $L^r$ norm
$O_r(T^{-1/2}L^2)$ and absolute coefficient sum $O(TL^2)$.
Taylor expansion and averaging as in Section 4 there therefore give

$$
\sup_{\|\theta\|=1}
\left|\mathbb E\exp\!\left(iT\sum_{i=1}^n\theta_i\mathcal S_{s_i}\right)\right|
\ll_N T^{-N}\qquad(N>0).
$$

All mixed absolute moments are finite since each coordinate lies
between 0 and $\mathcal S_{9/2}$. All partial derivatives of the joint
characteristic function are therefore bounded. Applying the difference
quotient argument of Section 5 of the scalar proof in each coordinate
gives rapid decay of every partial derivative. Fourier inversion proves
the Schwartz assertion. A singular covariance would put the probability
on a proper affine hyperplane, which is impossible for a density.

This theorem implies full dimension, without asserting independence
or positivity throughout the orthant. For example, if $s<t$, then
$\mathcal S_t\le(2^{-2/3}/6)^{t-s}\mathcal S_s$ since the first
nonzero summand is at $k=6$.
