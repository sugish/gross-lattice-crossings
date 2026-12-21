# Exact-order inputs on a common vertical fiber

Work in the [independent input model](poisson-threshold.md#1-statement).
Fix the shape, a basis and the independent common shift $t$ with
$2t=0$. The coordinates $(a_i,b_i)$ are independent across indices,
uniform on the pairs $(A_i,B_i)/N_i$ modulo one with
$\gcd(A_i,B_i,N_i)=1$. Here $N_i\ge3$ are pairwise coprime.
There are $M=2^{m-1}$ sign labels modulo simultaneous reversal.
We call two labels members of the same fiber if their shifted
second coordinates agree up to sign.

## 1. Free signs

Put $J=\{i:2b_i=0\}$ and $j=|J|$. Two signed sums have the same
second coordinate precisely when the signs on which they differ
all belong to $J$. Indeed the difference is a sum of signed
$2b_i$ with relatively prime denominators, so each term must
vanish. Since $2t=0$, equality up to sign allows us to reverse one
row first. For $j<m$ every fiber therefore contains $2^j$ labels,
and there are $M/2^j$ fibers. For $j=m$ there is just one fiber
of size $M$.

**Lemma 1.** The membership indicators of $J$ are independent with
$$
 \alpha_i=\Pr(i\in J)=1/\psi(n_i),\qquad
 n_i=N_i/\gcd(N_i,2),\qquad
 \psi(n)=n\prod_{p\mid n}(1+1/p).                          \tag{1}
$$

**Proof.** For a single order $N$, there are
$J_2(N)=N^2\prod_{p\mid N}(1-p^{-2})$ primitive pairs. At $B=0$
there are $\varphi(N)$ choices of $A$. When $N$ is even, $B=N/2$
gives another $2\varphi(N/2)$ choices since $A$ must be coprime
to $N/2$. Thus the favorable count is $\varphi(N)$ for odd $N$,
$2\varphi(N)$ for $4\mid N$, and $3\varphi(N)$ for $N\equiv2\bmod4$.
Dividing by $J_2(N)$ proves (1). Independence follows from the
input law.

## 2. Conditional arc estimates

For a circle variable $X$, write $\Delta(X)$ for the supremum of
$|\Pr(X\in I)-|I||$ over arcs, with any endpoint convention.
For $I_0$ a set of $h\ge1$ indices put $Q=\prod_{i\in I_0}N_i$.

**Lemma 2.** Condition on $J$ and, optionally, on arbitrary possible
values of the $b_i$ for $i\in J$. For fixed signs $\epsilon_i$ and
an absolute $C$,
$$
 \begin{array}{ll}
 \Delta\left(\sum_{i\in I_0}\epsilon_i b_i\right)
       \le C^h Q^{-1/2} & (I_0\subseteq J^c),\\[2mm]
 \Delta\left(\sum_{i\in I_0}\epsilon_i a_i\right)
       \le C Q^{-1/2} & (I_0\subseteq J).
 \end{array}                                                 \tag{2}
$$
Both bounds are $\exp(-\Omega_\delta(m\log m))$ when
$h\ge\delta m$ for any fixed $\delta>0$, since $Q\ge h!$.
Independent translations preserve the bounds. The first bound
does not condition on the individual $b_i$ outside $J$.

**Proof.** First take any group of inputs with unrestricted
vertical coordinates. By the Chinese remainder theorem their signed
sum is uniform on primitive pairs of order their product $D$.
In fact each coordinate of the numerator modulo $N_i$ is multiplied
by the unit $\epsilon_i D/N_i$. Möbius inversion for the primitivity
condition gives, for a vertical arc of length $v$, the count
$$
 \sum_{d\mid D}\mu(d)\frac{D}{d}\left(v\frac{D}{d}+O(1)\right)
   =vJ_2(D)+O(D^{3/2}),
$$
using at most $2\sqrt D$ divisors. As $J_2(D)\ge D^2/\zeta(2)$,
the discrepancy is $O(D^{-1/2})$, also valid for the empty group
with $D=1$.

For $I_0\subseteq J^c$ we must exclude $2b_i=0$ at every index
in the group. In inclusion-exclusion, forcing these equalities
on $F\subseteq I_0$ costs the factor $\prod_{i\in F}\alpha_i$.
Their sum acts by a translation on the remaining independent sum
with $D=Q/\prod_{i\in F}N_i$. The length terms give exactly
$v\prod_{i\in I_0}(1-\alpha_i)$. After conditioning, the error is
$$
 \ll Q^{-1/2}
      \prod_{i\in I_0}\frac{1+\alpha_i\sqrt{N_i}}{1-\alpha_i}
 \le C^h Q^{-1/2},
$$
as $\alpha_i\le\min(1/3,2/N_i)$.

For the horizontal bound fix the vertical coordinates in the
group. The numerator of its signed horizontal sum is uniform
modulo $Q$ subject to being coprime to
$D=\prod_{i\in I_0}\gcd(B_i,N_i)$. This again follows by the
Chinese remainder theorem. Counting an arc by inclusion-exclusion
now gives discrepancy
$$
 \ll \frac{2^{\omega(D)}}{Q\prod_{p\mid D}(1-1/p)}
 \ll \frac{\sqrt D}{Q}\le Q^{-1/2}.
$$
Indeed $2p/(p-1)\le\sqrt p$ for every prime $p\ge7$. This argument
even works with arbitrary prescribed vertical coordinates in the
group. Averaging the conditional bounds proves (2).

For a nonempty $I_0\subseteq J$, each $2a_i$ is uniform on the
units of denominator $n_i$, also with $b_i$ fixed. For even $N_i$
this uses the equal fibers of the reduction of units at $b_i=0$
and the two lifts of each unit at $b_i=1/2$. Consequently
$\sum_{i\in I_0}2\epsilon_i a_i$ is uniform on the units of
denominator $D'=\prod_{i\in I_0}n_i>1$. The probability that its
distance to zero is at most $v$ is $O(\sqrt v)$ for $0<v\le1/2$.
It vanishes if $D'<1/v$, and otherwise the preceding unit count
bounds it by $2v+O(1/\sqrt{D'})$.

## 3. Largest product

Let $r\ge2$ be an integer, $w=2^{r-1}$, and
$p_1=2,p_2=3,\ldots$ the increasing primes. Use the
[finite prime sum](poisson-inner-window.md#1-uniform-upper-estimate)
$S=\sum_{i=1}^m\log(1+w/p_i)-m\log2$.

**Proposition.** The free-sign weight satisfies
$$
 \frac{\mathbb E w^j}{M}
 =\frac1M\prod_{i=1}^m(1+(w-1)\alpha_i)
 \le 2e^S\prod_{i=1}^m\frac{p_i}{p_i+1}.                     \tag{3}
$$
Equality holds only for the orders $4,p_2,\ldots,p_m$ up to
permutation, and holds for that family. Restricting to odd orders
gives the unique maximizing family $p_2,\ldots,p_{m+1}$ up to
permutation, with the right side of (3) multiplied by
$$
       \frac{3}{w+2}\,\frac{p_{m+1}+w}{p_{m+1}+1}.
$$

**Proof.** By (1) the $n_i\ge2$ are pairwise coprime. Sort their
least prime divisors $q_i$ in increasing order. Then $q_i\ge p_i$
and $\psi(n_i)\ge q_i+1$, with equality in the latter exactly
when $n_i=q_i$. Each factor is strictly increasing in $\alpha_i$.
Thus the maximum requires $n_i=p_i$ for every $i$, forcing $N_1=4$
and all other $N_i$ odd. For the odd restriction start with
$q_i\ge p_{i+1}$ instead. Substitution gives the two formulas.

By [Mertens' product theorem for rational primes](https://arxiv.org/pdf/2007.10313#page=1)
and $p/(p+1)=(1-1/p)/(1-1/p^2)$, the maximum in (3) is
asymptotic to $2\zeta(2)e^{-\gamma}e^S/\log p_m$, with $\gamma$
Euler's constant. For bounded $S$ it tends to zero. This maximizes
the weight $\mathbb E w^j/M$ only. Passing to factorial moments
also requires the geometric hit test and control of tuples spread
over different fibers.
