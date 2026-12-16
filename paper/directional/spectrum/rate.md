# A quantitative subsequence approaching the lower endpoint

Use $Z_p=B(p)/p$ as in the [spectrum theorem](README.md). Here are
two short least-prime arguments with natural logarithms. The
[stronger result](windows.md) using a density estimate reduces the
first upper bound to **zero**. The elementary reduction in this note
is used in both arguments. We first obtain unconditionally

$$
\liminf_{p\to\infty}(Z_p-1/6)\log p\le \frac{17}{10}
$$

and, assuming GRH for Dirichlet $L$-functions,

$$
\liminf_{p\to\infty}(Z_p-1/6)\log p\log\log p
\le \frac{17\log 2}{12}.
$$

These are upper bounds for lower limits over primes. The second bound
may admit improvement. The [counting theorem](windows.md) obtains it
under GRH for real characters alone.

## A finite-size implication

Take an integer $n>20$ and put $R=36n$ and $t_n=1/6+1/(6n)$.
In the notation $e_q=(-6p/q)$ of the [lower-tail theorem](tail.md), impose

* $p\equiv1\pmod{24}$,
* $e_5=e_{11}=e_{31}=e_{59}=e_{79}=+1$ and $e_7=-1$,
* $e_q=-1$ for all primes in the following four sets, whose union is $A_n$.

| $q\bmod24$ | condition |
|---|---|
| 13 | $q\le3n$ |
| 17 | $q\le n$ |
| 19 | $q\le5n$ |
| 23 | $q\le25n$ |

If $p\ge(R+1)^4$, then these conditions imply $Z_p<t_n$.
Indeed the residue criterion for the **open** limiting event applies
with inclusive prime cutoffs. It gives a strict inequality $s<t_n$
for every score on axes $d\le R$. This uses the deterministic local
equivalence, before any averaging over primes.

For $d\le R$ the [fixed-axis formula](proof.md) applies since
$p\ge\max(4096,d^3)$. An excess by $d$ already suffices. Otherwise
write the score as $s=4m/d$. Then

$$
t_n-s=\frac{(n+1)d-24nm}{6nd}\ge\frac{6}{R^2},
\qquad
\frac{T_0^2}{dp}<\frac{d^2}{32p}<\frac1{32R^2}.
$$

This absorbs the correction in the actual ratio. For $d>R$ the
uniform estimate on a direction is $1/6+6/d+d/p$, with
$27d^3\le256p^2$. If $R<d\le2R$, then

$$
\frac{d}{p}\le\frac{2R}{(R+1)^4}
 <\frac{6}{R(R+1)}\le\frac6R-\frac6d.
$$

If $d>2R$, then $6/d<3/R$ and $d/p\le(256/27)^{1/3}p^{-1/3}<3/R$.
Since $6/R=1/(6n)$, the finite-size implication follows. This split
keeps the nearest omitted axis under control even when $36n$ is the
exact cutoff.

## A modulus and a coset

Choose $a$ minimal such that $2^a\ge(R+1)^4$. Set

$$
J=\{5,7,11,31,59,79\},\qquad
Q=3\cdot2^a\prod_{q\in J\cup A_n}q,\qquad N=|A_n|.
$$

Strengthen the condition modulo 24 to $p\equiv1\pmod{3\cdot2^a}$.
This guarantees the lower cutoff on $p$, since 1 is not prime.
All prescribed conditions together select one coset of a subgroup
of $(\mathbb Z/Q\mathbb Z)^\times$, by CRT. At each odd prime in
$J\cup A_n$ the prescribed sign of $e_q$ fixes one of the two values
of $(p/q)$. The index is exactly

$$
h=\varphi(3\cdot2^a)\,2^{6+N}=2^{a+6+N}.
$$

The [prime number theorem in progressions](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/fixed%20progressions.pdf#page=2) of the fixed modulus 24
and partial summation give

$$
N\sim\frac{17n}{4\log n},\qquad
\log Q\sim\frac{17n}4,\qquad
\log h=N\log2+O(\log n).
$$

Here the four interval lengths have coefficients summing to 34 and
$\varphi(24)=8$. These three estimates use no prime-counting asymptotic at growing
modulus $Q$.

## Least primes

Every prime divisor of $Q$ is at most $25n$. Thus
$\log P^+(Q)=O(\log n)=o(\log Q)$, where $P^+$ denotes the largest
prime factor. Select a single unit class in the coset.
[Chang, Corollary 11](https://arxiv.org/pdf/1201.0299#page=39)
gives a prime $p_n$ in that class below $Q^{12/5+o(1)}$.
The imposed lower bound gives $p_n\to\infty$ and

$$
(Z_{p_n}-1/6)\log p_n
 < \frac{(12/5+o(1))\log Q}{6n}=\frac{17}{10}+o(1).
$$

Under Dirichlet GRH take the least prime $p_n$ in the whole coset.
[Lamzouri, Li and Soundararajan, Theorem 1.4, corrected preprint](https://arxiv.org/pdf/1309.3595v3#page=3)
applies to any prescribed coset of a subgroup of index $h>1$ at
$Q\ge20000$. It gives $p_n\ll h^2\log^2 Q$. In particular

$$
\log p_n\le 2N\log2+O(\log n),\qquad
\log\log p_n\le \log n-\log\log n+O(1).
$$

The finite-size implication and $p_n\to\infty$ now give

$$
(Z_{p_n}-1/6)\log p_n\log\log p_n
\le\frac{(2N\log2+O(\log n))(\log n+O(1))}{6n}
=\frac{17\log2}{12}+o(1).
$$

The coset estimate is essential to this argument. A least-prime
estimate for one residue modulo $Q$ would lose the gain from $N$.
