# Smoothness of the limiting critical law

This note concerns the **random Euler series** in the
[critical-law argument](critical-law.md). The passage from prime
averages to that model is a separate step. In particular no assumption
about the joint distribution of actual character values at a growing
number of primes is needed here.

**Theorem.** Let $u$ be Haar distributed on $\widehat{\mathbb Z}^{\,\times}$,
optionally conditioned to lie in any fixed reduced class modulo $m$.
Put

$$
b_k=\frac{72}{\pi}\,
  \frac{\binom{2^{\omega(k)-1}}{2}}{2^{\omega(k)}k^4}\quad(k\ge2),
\qquad
Y=\sum_{k\ge2} b_k\left(
  2L_{16k}(u)+\mathbf 1_{\{ku\equiv3\bmod4\}} L_k(u)
\right),
$$

where

$$
 L_A(u)=\prod_q\left(1-\frac{1}{q}\left(\frac{-Au}{q}\right)\right)^{-1}
$$

uses the Kronecker symbol at each prime, including 2. Only products
in admissible discriminant classes enter the sum, so $Y=\mathcal S(u)$
in (2) of the critical-law note. Then $Y$ has a **Schwartz density**
on $\mathbb R$. In particular the law has no atoms and its density and
all derivatives vanish at 0. A fixed translation, including the addition
of a Haar moment, has the same regularity.

## 1. Random signs and moment bounds

We may condition further on a fixed reduced class modulo $\operatorname{lcm}(8,m)$.
The original law is a finite mixture of these laws. For odd primes $q$
write $Z_q=\left(\frac{u}{q}\right)$ and $\sigma_{kq}=\left(\frac{-k}{q}\right)$.
Away from $m$, the $Z_q$
are independent uniform signs by the product description of Haar
measure. At primes dividing $m$ they are fixed. Absorb the factor at 2
into the deterministic coefficient

$$
 c_k=b_k\left(2+
 \frac{\mathbf 1_{\{ku\equiv3\bmod4\}}}{1-\tfrac12\left(\frac{-ku}{2}\right)}\right).
$$

Since $16$ is a square at odd primes, the random series becomes

$$
 Y=\sum_{k\ge2} c_k\prod_{q>2}
       (1-\sigma_{kq} Z_q/q)^{-1}.
$$

We only need $c_k\ge0$, $c_6>0$ and $c_k\ll k^{-7/2}$, which follow
from $2^{\omega(k)}\le\tau(k)\le2\sqrt k$. The coefficients of this
series share all the random signs.

Each product converges almost surely to a finite positive value, since
the independent centered first-order terms have summable variances and
the remaining log terms are absolutely summable. This holds simultaneously
for all $k$. For a product $P$ with any set of factors omitted and any
integer $j\ge2$,

$$
\max(\|P\|_j,\|P^{-1}\|_j)\ll_m\log(2j).
\tag{1}
$$

Indeed the fixed factors are bounded in either direction by a constant
depending on $m$. The primes $q\le j$ contribute $O(\log(2j))$ by
Mertens' product estimate. For each remaining random factor the
expectation of its $j$-th or $(-j)$-th power is at most
$\exp(Cj^2/q^2)$ by expanding the logarithm and using
$\cosh x\le\exp(x^2/2)$. Multiplication and
$\sum_{q>j}q^{-2}\ll1/j$ prove (1) for finite products, and Fatou's
lemma suffices for the limit. Thus $Y$ is almost surely finite and
has finite moments of every order by the triangle inequality.

## 2. A block of primes at frequency T

Let $T$ tend to positive infinity, put $L=\log T$, $X=T^{3/2}$,
and write $\mathcal Q$ for the primes in $(X,2X]$. For large $T$
none divides $2m$. Condition on every sign outside $\mathcal Q$.
The exact identity

$$
(1-\sigma Z_q/q)^{-1}
   =(1-\sigma^2/q^2)^{-1}(1+\sigma Z_q/q)
$$

gives

$$
Y=\sum_{k\ge2} A_k P_k,\qquad
P_k=\prod_{q\in\mathcal Q}(1+\sigma_{kq}Z_q/q),
\quad
A_k=c_k\!\!\prod_{\substack{q>2\\q\notin\mathcal Q}}
 (1-\sigma_{kq}Z_q/q)^{-1}
 \prod_{q\in\mathcal Q}(1-\sigma_{kq}^2/q^2)^{-1}.
$$

The coefficients $A_k$ are fixed under this conditioning. The last
product is bounded by $\zeta(2)$, including when some $\sigma_{kq}=0$.
Put $K=\lceil L^3\rceil$. Except on an exterior event of probability
$O_{m,N}(T^{-N})$ for each fixed $N>0$, we have

$$
 S:=\sum_k A_k\le L^2,\qquad A_6\ge L^{-2},
 \qquad \sum_{k>K}A_k\le L^{-3}.
\tag{2}
$$

Indeed apply (1) with $j=\lceil L\rceil$ to bound the $L^j$ norms
of $S$, $1/A_6$ and $K^{5/2}\sum_{k>K}A_k$ by $O_m(\log(2j))$.
Markov's inequality gives (2), since $K^{5/2}L^{-3}\ge L^{9/2}$.

## 3. A linear phase with many active coordinates

Assume (2). Set $M_q=\sum_k A_k\sigma_{kq}$ and $u_q=TM_q/q$ for
$q\in\mathcal Q$. Then $\max_q|u_q|\le TL^2/X=o(1)$. We claim

$$
\sum_{q\in\mathcal Q}u_q^2\gg T^{1/2}L^{-5}.
\tag{3}
$$

For $k\le K$ the average over $\mathcal Q$ of
$\sigma_{kq}\sigma_{6q}=\left(\frac{6k}{q}\right)$
is 1 if $6k$ is a square, and $O(L^{-6})$ otherwise. In the latter
case this is a nonprincipal character modulo $24k$. Apply the
[Siegel–Walfisz theorem](https://arxiv.org/pdf/2108.10878#page=3)
uniformly on $[X,2X]$, remove the logarithmic weight by partial
summation, and sum over the reduced classes. Here $24k\ll(\log X)^3$,
so the available saving absorbs their number. This average ranges
over the deterministic Euler-factor indices $q$.

By positivity of the $A_k$ the average of $M_q\sigma_{6q}$ is at
least $A_6-O(L^{-6}S)-L^{-3}\ge\tfrac12 L^{-2}$. Cauchy–Schwarz
now gives (3), since $|\mathcal Q|\asymp X/\log X$.

For any monomial $W$ in the block signs, of **any** degree,
conditional independence gives

$$
\left|\mathbb E_{\mathcal Q}\!\left[
 W\exp\!\left(i\sum_{q\in\mathcal Q}u_q Z_q\right)\right]\right|
\le\prod_{q\in\mathcal Q}|\cos u_q|
\le\exp(-cT^{1/2}L^{-5})
\tag{4}
$$

for some $c>0$. Each odd exponent replaces one cosine by $i\sin u_q$,
whose absolute value is at most $|\cos u_q|$ for these small arguments.

## 4. The nonlinear part

Write $V_k=\sum_{q\in\mathcal Q}\sigma_{kq}Z_q/q$ and

$$
 TY=TS+\sum_{q\in\mathcal Q}u_qZ_q+R,\qquad
 R=T\sum_k A_k(P_k-1-V_k).
$$

Uniformly in $k$ we have $|V_k|\le\sum_{q\in\mathcal Q}q^{-1}=O(1)$
and $\log P_k=V_k+O(X^{-1})$. Hence
$|P_k-1-V_k|\ll V_k^2+X^{-1}$. For any fixed positive integer $r$,

$$
\|V_k\|_{2r,\mathcal Q}\ll_r
  \left(\sum_{q\in\mathcal Q}q^{-2}\right)^{1/2}\ll_r X^{-1/2}.
$$

This follows by expanding the even moment, since each surviving
product has all indices paired. Consequently

$$
\|R\|_{r,\mathcal Q}\ll_r TS/X\le T^{-1/2}L^2.
\tag{5}
$$

Also $R$ has a polynomial expansion in the signs with sum of absolute
coefficients $O(TS)$. Indeed the corresponding sum for each $P_k$
is at most $\prod_{q\in\mathcal Q}(1+1/q)=O(1)$, and the $A_k$ are
summable. The coefficient sum for $R^j$ is therefore at most
$(CTS)^j$. This avoids any need to truncate the degree in the signs.

Expand $\exp(iR)$ through degree $r-1$ in $R$, with error bounded by
$|R|^r/r!$. Applying (4) to the monomials of each retained power and
(5) to the remainder gives

$$
 \left|\mathbb E_{\mathcal Q} e^{iTY}\right|
 \ll_r (1+TL^2)^r e^{-cT^{1/2}L^{-5}}+T^{-r/2}L^{2r}.
$$

Average over the exterior signs, using the trivial bound 1 on the
exceptional event of (2). Taking $r>2N$ proves that the characteristic
function $\phi(T)$ is $O_{m,N}((1+|T|)^{-N})$ for every $N>0$.
Negative frequencies follow by conjugation.

## 5. Fourier inversion

Every derivative of $\phi$ is bounded since $Y$ has moments of all
orders. If $\phi^{(j)}$ decreases faster than every power, apply
the first difference quotient at step $h=|T|^{-N}$ to $\phi^{(j)}$.
Its size is $O_{m,j,N}(|T|^{-N})$ by using the decay with exponent
$2N$, and its error as an approximation to $\phi^{(j+1)}(T)$ is at
most $\tfrac12 h\|\phi^{(j+2)}\|_\infty$. Induction shows that
$\phi$ is Schwartz. Fourier inversion gives the claimed Schwartz
density. Since $Y>0$ almost surely, this density vanishes identically
on the negative half-line and is flat at 0.

## 6. Uniformity for extra fixed signs

In addition to the fixed progression, one may prescribe signs at any
finite set $\mathcal A$ of odd primes prime to $m$ satisfying

$$
 \mathcal A\subseteq\bigcup_{j\ge0}[4^j,2\cdot4^j),\qquad
 \sum_{q\in\mathcal A}1/q\le B .
$$

For each $N$, the implied constant in the characteristic-function
bound is then uniform in the set and the signs, depending only on
$m,B,N$. Indeed these extra factors and their inverses, even if only
a subset is retained, are bounded by $\exp(2B)$. This preserves (1)
with a constant depending on $m,B$. Choose $X=2\cdot4^j$ in
$[T^{3/2},4T^{3/2})$ for the block in Section 2. The block contains
no prescribed prime for all sufficiently large $T$, since its endpoints
are powers of 2. Estimates (2)–(5) apply without change except for
constants. This gives a common integrable Fourier majorant and,
by integrating with a factor $|T|$, a common Lipschitz bound for the
densities. See [positivity on the open half-line](critical-positive.md)
for an application.

The finite sign calculation is also checked in
[WalshPhase](../../../lean/GrossCrossings/Directional/WalshPhase.lean).
This covers the monomial factorization, the Gaussian bound and its
extension to powers of finite Walsh polynomials. The infinite products,
probabilistic truncations and Fourier inversion remain paper arguments.
