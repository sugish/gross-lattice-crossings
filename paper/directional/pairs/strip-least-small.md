# Removing small least primes from the signed test

Use the [quadratic row model](strip-balanced-model.md) and
[the least-prime test (1)](strip-least.md#1-the-test).
Write $x=2P$, $L=\log P$, and take

$$
 \alpha=0.376,\qquad \theta'=0.3759,\qquad
 \delta=\alpha-\theta'=10^{-4}.
$$

Use $\theta'$ in every cutoff in the test. Let $S_{\le z}$ be its
part with $p(u)\le z$. We need the maximal Type I input at level
$x^\alpha$, namely

$$
 \sum_{m\le x^\alpha}\tau(m)
 \max_{J\ {\rm interval}}\left|\sum_{n\in J,\,m\mid n}w_n\right|
       =o(P/L).                                                   \tag{1}
$$

This is the conclusion of [the nonconstant-mode reduction](strip-typei-nonzero.md#1-the-required-second-moment)
after summing the rows and applying the model normalization, given
its second moment [proved here](strip-harmonic.md).
A bound for just the single Möbius average would not suffice here.

**Proposition.** For fixed $0<\epsilon\le\delta/100$,

$$
 |S_{\le P^\epsilon}|
 \ll \frac{P}{L}\,\frac1\delta
      \exp(-c\delta/\epsilon)+o(P/L)                              \tag{2}
$$

with an absolute $c>0$ and implied constant independent of $\epsilon$.
In particular, for any prescribed $\xi>0$ one can fix $\epsilon>0$
so that $|S_{\le P^\epsilon}|\le\xi B_P$ for all sufficiently large
$P$, since $B_P\sim2P/L$. On the remaining sum every prime factor
of $uv$ exceeds $P^\epsilon$, so the number of factors, with
multiplicity, is bounded by $2/\epsilon$. This does not give a
lower bound on the remaining signed sum.

## 1. The sieve estimate used here

We give the needed special case of the fundamental lemma. Compare
[Lagarias, Estimate 5, p. 1, conditions (C1)–(C2) and the theorem
there](https://websites.umich.edu/~lagarias/675notes/Estimate5-2015.pdf#page=1)
and [Tao, 254A Notes 4, Lemma 17 and Corollary 19](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/).
Given a prime $p\ge3$, take the primes $\ell$ in $[3,p)$.
For nonnegative weights $c_v$, assume for squarefree products $e$
of these primes, including one,

$$
 \sum_{e\mid v}c_v=X/e+E_e,\qquad X\ge0.
$$

If $D=p^s$, $s\ge 20$, and $V(p)=\prod_{3\le\ell<p}(1-1/\ell)$,
then

$$
 \left|\sum_{v:\,\ell\nmid v\ (3\le\ell<p)}c_v-XV(p)\right|
 \ll XV(p)e^{-c_0s}+\sum_{e\le D}|E_e|,                         \tag{3}
$$

where $c_0>0$ is absolute and the last sum runs over the indicated
products. Here the local density is $1/\ell$ and the dimension-one
product bound follows from Mertens' theorem.

For completeness, divide these primes into the blocks
$[p^{2^{-i-1}},p^{2^{-i}})$, $i\ge0$. Each has
$\sum 1/\ell\ll1$ and $\prod(1-1/\ell)\gg1$ by Mertens' theorem.
In block $i$ let $U_i$ be the even Bonferroni truncation for avoiding
all divisibilities through degree $2(b+i)$, $b=\lfloor s/8\rfloor$.
Let $T_i$ be the unsigned term of the next degree. The product
$\prod_i U_i$ is an upper bound for the avoidance indicator, and
subtracting $\sum_i T_i\prod_{j\ne i}U_j$ gives a lower bound by
telescoping. All monomials have distinct squarefree indices within
each bound, of size at most
$p^{\sum_i(2(b+i)+1)2^{-i}}=p^{4b+6}\le D$.
In the model of independent events of probabilities $1/\ell$,
the expectation of $T_i$ is at most
$C^{2(b+i)+1}/(2(b+i)+1)!$. Its ratio to the block avoidance
probability therefore sums over $i$ to $O(e^{-c_0s})$. The
expectation of each $U_i$ is between the block probability and
that probability plus $\mathbb E T_i$. Thus the two expectations of
the full bounds are $V(p)(1+O(e^{-c_0s}))$. Expanding the bounds
against the weights proves (3).

## 2. Intervals and accumulated errors

The model is supported on odd integers. For nonzero summands write
$p=p(u)\ge3$, $u=pd$, where $d$ is squarefree with all prime
factors strictly above $p$. The restrictions

$$
 P<n\le x,\quad n^{\theta'}<u\le n^{1-\theta'},\quad
 d\le n^{\theta'}
$$

form one interval $J_u$ in $n$. The quotient $v=n/u$ exceeds one.
Its only remaining test is $p(v)\ge p$, so we sieve by primes
**strictly** below $p$, allowing $p\mid v$.

Apply (3) to $a_{uv}\mathbf1_{uv\in J_u}$ and
$b_{uv}\mathbf1_{uv\in J_u}$ separately with $D=P^{\delta/2}$.
Here $s=\delta L/(2\log p)\ge50$. The common main term parameter is

$$
 X_u=\frac{P}{u\mathcal M}
       \sum_r M_r \int_{(J_u-Z_r)/Y_r}W(t)\,dt,\qquad
 0\le X_u\le P/u.
$$

Indeed, for odd $m=ue$, the multiples in the comparison progression
$3\bmod4$ form a single class modulo $4m$. Summing the smooth
profile over this class, including the cut at either endpoint,
gives $X_u/e+O(P/\min_r Y_r)$ for $b$. The error for $a$ also
includes $\sum_{n\in J_u,\,m\mid n}w_n$.

Since $u\le x^{\theta'}P^\epsilon$ we have $m\le x^\alpha$.
For given $m$ there are at most $\tau(m)$ choices of $u$, which
determines $p,d,e,J_u$. Consequently (1) absorbs the signed
errors, and the comparison errors total at most

$$
 \ll \frac P{\min_r Y_r}\sum_{m\le x^\alpha}\tau(m)
 \ll P^{0.250125+\alpha}L=o(P/L).
$$

This accounts for both error sums in (3) even after summing their
absolute values over $u$.

## 3. Summing the exponential gain

For fixed $p$ we have $P^{\theta'}/p<d\le x^{\theta'}$. Uniformly,

$$
 \sum_{\substack{P^{\theta'}/p<d\le x^{\theta'}\\p(d)>p}}\frac1d\ll1.
$$

Indeed, on each dyadic block $(Y,2Y]$ meeting this range, apply
(3) to odd integers with $D=Y^{1/2}$, $X=Y/2$, and $E_e=O(1)$.
Omitting $p$ itself from the sieve only enlarges the upper bound.
The sieve parameter is at least $20$ for large $P$. This bounds
the count by $O(Y/\log p+\sqrt Y)$, and $O(\log p)$ blocks suffice.

The main terms in (3) cancel on subtraction for each $u$.
Using the last bound and $V(p)\ll1/\log p$, the remaining
exponential errors total

$$
 \ll P\sum_{3\le p\le P^\epsilon}
        \frac{\exp(-c_0\delta L/(2\log p))}{p\log p}.
$$

For $A/2<\log p\le A$ we have $\sum 1/p\ll1$ by Mertens' theorem.
Taking $A=2^{-j}\epsilon L$, $j\ge0$, bounds this expression by

$$
 \ll\frac P{\epsilon L}
      \sum_{j\ge0} 2^j\exp(-c_0\,2^j\delta/(2\epsilon))
 \ll\frac P{\delta L}\exp(-c\delta/\epsilon)
$$

for some $0<c<c_0/2$. This proves (2).
