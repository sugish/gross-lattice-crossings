# Hybrid moments for the shrinking CM packets

**Proposition.** Fix $0<\delta<1/24$ and $p^{-\delta}\le\eta\le1$.
For the smooth tests $F=F_\eta$ of
[the endpoint estimate, §1](unequal-rate.md#1-small-neighborhoods-of-the-hexagonal-lattice)
and each probability $\nu$ below, we have

$$
 |\nu(F)-\mu(F)|
 \ll_\epsilon p^\epsilon\bigl(\eta p^{-53/1024}+p^{-1/12}\bigr)
 =o(\eta^2)
 \tag{1}
$$

when $\epsilon>0$ is sufficiently small in terms of $\delta$. Here
$\mu$ is hyperbolic probability. The packets are

* any genus of the fundamental discriminant of $\mathbb Q(\sqrt{-p})$,
* either half of the primitive discriminant $-16p$ packet, selected by
  the odd represented values modulo four.

The proof uses the same CM identities as
[the fundamental estimate](unequal-rate.md#1-small-neighborhoods-of-the-hexagonal-lattice)
and [the component calculation](cm-shrinking.md). The gain comes from
averaging **both** central values on the same spectral block.

## 1. The moments and their ranges

Write $L_d(f)=L(1/2,f\otimes\chi_d)$, where $f$ ranges over even
level-one Hecke–Maaß cusp forms and $t_f\ge0$ is the spectral parameter.
Put $w_f=1/L(1,\operatorname{sym}^2 f)$. On $T\le t_f<2T$ with
$T\ge p^{1/256}$, we use

$$
 \sum_{T\le t_f<2T} w_f |L_d(f)|^3
 \ll_\epsilon (pT)^\epsilon |d| T^2.
 \tag{2}
$$

The only discriminants required are $1,-4$ and the large fundamental
discriminants in the pairs
$(1,-p),(-4,4p)$ for $p\equiv3\bmod4$ and
$(1,-4p),(-4,p)$ for $p\equiv1\bmod4$.

For $q=|d|=4,p,4p$ use
[Petrow and Young, *The fourth moment of Dirichlet L-functions along a coset and the Weyl bound*, Theorem 1.3](https://arxiv.org/pdf/1908.10346#page=1).
The primitive character $\chi_d$ is quadratic, so its square has trivial
central character and $m=1$ occurs in their sum over $m\mid q$.
Their [positivity argument on page 2](https://arxiv.org/pdf/1908.10346#page=2)
uses Guo's nonnegativity for each twist with trivial central character.
One can therefore retain the level-one terms alone. The central values
use Hecke normalization, independent of the normalization of the
eigenfunctions in the spectral expansion. Apply their unit-interval
estimate with lower endpoints $V\asymp T$ and with exponent $1/512$
in the condition $V\gg q^{1/512}$. Adding $O(T)$ intervals gives
$O_\epsilon((pT)^\epsilon q T^2)$ before weighting. Use
[$w_f\ll\log(3+t_f)$, Humphries, Lemma 2.14](https://arxiv.org/pdf/1705.05488#page=13).

The distinction between the two moment theorems matters here. The
long-interval Theorem 1.2 excludes quadratic characters. Theorem 1.3
explicitly allows all primitive characters in the indicated high range.
For the proof via [§4](https://arxiv.org/pdf/1908.10346#page=19),
compare the [paragraph after (2.12) in the earlier paper](https://arxiv.org/pdf/1811.02452#page=7).
The authors locate the quadratic restriction there in a lower bound
for the Eisenstein weight, which can vanish at $t=0$. This causes no
loss on the intervals above. Only the cuspidal part of the moment
upper bound is needed.

For $d=1$, use [Qi, (1.1)–(1.2)](https://arxiv.org/pdf/2201.03198#page=1)
and [Corollary 1.4](https://arxiv.org/pdf/2201.03198#page=3) at $2T$.
The harmonic weight is $2w_f$, the central values are nonnegative
and the integral is nonnegative. This gives (2) also in this case.

There is also a direct check of (2) for $d\ne1$.
[Theorem 4.1 for fundamental discriminants](https://arxiv.org/pdf/2204.14196#page=13)
at level $N=1$ gives the adjoint-weighted bound
$\ll_\epsilon (V|d|)^\epsilon V|d|$ on a unit interval starting at
$V\gg1$. At this level the adjoint and symmetric square weights
agree. Retaining even forms by positivity and summing over the
block gives the same estimate.

## 2. Summing the spectrum

By the packet identities it suffices to estimate the fundamental
genera and, for $p\equiv3\bmod4$, the signed conductor-four sum
divided by the class number of that order. The latter has zero mean.
Denote each of these linear functionals by $P$. The index-two
neighbor sums needed to recover the two halves are bounded linear
combinations of tests of the same size and regularity, as in
[the component calculation](cm-shrinking.md).

For each high dyadic block, the CM identity bounds the square of
the period by $O_\epsilon(p^{-1/2+\epsilon})$ times a bounded sum of
$w_f|L_{d_1}(f)L_{d_2}(f)|$ for the pairs above. By Hölder,

$$
 \begin{aligned}
 \sum_{T\le t_f<2T}|P(f)|^2
 &\ll_\epsilon p^{-1/2+\epsilon}
 \sum_{(d_1,d_2)}
 \left(\sum_f w_f\right)^{1/3}
 \prod_{j=1}^2\left(\sum_f w_f|L_{d_j}(f)|^3\right)^{1/3}\\
 &\ll_\epsilon (pT)^\epsilon p^{-1/6}T^2 .
 \end{aligned}
$$

All inner sums are over the block. Indeed $\sum_f w_f\ll T^2\log(3T)$
by the Weyl law and $|d_1d_2|\asymp p$. Odd forms have zero period.
Cauchy–Schwarz and the spectral coefficient bound in the endpoint
estimate give a contribution

$$
 \ll_\epsilon (pT)^\epsilon p^{-1/12}
       \eta T(1+\eta T)^{-6}
$$

per block, hence $O_\epsilon(p^{-1/12+\epsilon})$ in total, after
decreasing the auxiliary epsilon.

For blocks below $p^{1/256}$, including the bounded spectrum, use the
[Blomer–Harcos bound and block estimate following (3)](unequal-rate.md#1-small-neighborhoods-of-the-hexagonal-lattice).
Their sum is at most

$$
 \ll_\epsilon p^\epsilon\eta
 \left(p^{-1/16+11/1024}+p^{-1/8+3/256}\right)
 \ll_\epsilon p^\epsilon\eta p^{-53/1024}.
$$

Finally [Petrow and Young, Theorem 1.1](https://arxiv.org/pdf/1908.10346#page=1)
gives a Weyl bound for both Dirichlet factors in the Eisenstein
identity, with the classical Weyl bound for $\zeta$ at conductor one.
Thus $|P(E_t)|\ll_\epsilon(pT)^\epsilon p^{-1/12}T^{1/3}$ for
$1+|t|\asymp T$, using the reciprocal zeta estimate in the endpoint
proof. The square root of the measure of this block costs $O(T^{1/2})$.
The resulting sum is $O_\epsilon(p^{-1/12+\epsilon}\eta^{1/6})$.
Combining these bounds proves (1) since
$\delta<53/1024$ and $2\delta<1/12$. The class number lower bound
can make the constants ineffective.
