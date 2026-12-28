# How close can a Gross shape come to the cubic lattice?

Normalize lengths by $(2p)^{1/3}$ and let $h_p$ be the minimum of
$3\log\lambda_3$ among the geometric supersingular classes in
characteristic $p$. Here $\lambda_3$ is the third successive **length**.
Hadamard's inequality shows that $h_p\ge0$. We count primes, allowing
all the shapes for a prime to be dependent.

**Theorem.** For a sufficiently small fixed $h_0>0$ and
$P^{-3/10}\le h\le h_0$,
$$
 \#\{P<p\le2P:h_p\le h\}\ll P^2 h^{7/2}/\log P .
 \tag{1}
$$
Consequently for $h=o(P^{-2/7})$ the proportion tends to zero. In the
opposite direction the [return theorem](return-v19.md) and its
[Haar refinement](return-haar-v19.md) give, for each fixed
$0<\varepsilon<4/21$ and a density-one set of primes,
$$
 p^{-2/7-\varepsilon}<h_p\le p^{-4/21+\varepsilon}.
$$
We do not know the matching exponent or the law on the critical scale.
The exponent $7/2$ in (1) comes from the same two linear and three
square-root widths as in the [Haar calculation](five-transitions-v19.md).
No independent-sampling model is required.

## From a short triple to a box

Write $R=(2p)^{1/3}$. Before normalization, an independent triple of
lengths at most $R e^{h/3}$ has volume at most $2p e^h<4p$.
Its index is therefore one. In its Gram matrix $G$ put $A=G/R^2$.
Then $\det A=1$ and $A_{ii}\le e^{2h/3}\le1+h$ for $h$ small.
For distinct $i,j,k$, positivity and a Schur complement give
$$
 1\le A_{kk}(A_{ii}A_{jj}-A_{ij}^2).
$$
Thus $A_{ii}=1+O(h)$ and $A_{ij}=O(\sqrt h)$ for $i\ne j$.
The cofactor formula gives the same bounds for $A^{-1}$.

By the [integral ternary form correspondence](../fundamental-cm/draft.md),
$M=2pG^{-1}=R A^{-1}$ is symmetric integral with determinant $2p$.
We may discard diagonal parity for this upper bound. In the independent
integer coordinates
$$
 M_{11},\ M_{22}-M_{11},\ M_{33}-M_{11},\ M_{12},\ M_{13},\ M_{23}
$$
one box works for the entire dyadic interval. Its side lengths are
comparable to $P^{1/3}$, twice $P^{1/3}h$ and three times
$P^{1/3}\sqrt h$, respectively, where twice and three times denote
multiplicities. The shortest side $L$ is at least a constant times
$P^{1/30}$, so the box contains $O(P^2 h^{7/2})$ integer points.
Each matrix determines the prime. No division by a basis multiplicity
is needed.

## Recovering the logarithm

For an odd prime $\ell$, the singular fraction among symmetric
three-by-three matrices is
$$
 g_\ell=1-(1-\ell^{-1})(1-\ell^{-3}).
$$
Indeed the zero matrix and rank-one forms together contribute
$1+(\ell^2+\ell+1)(\ell-1)=\ell^3$. A rank-two form has a unique
kernel line. On its quotient the number of nonsingular binary forms
is $\ell^3-[1+(\ell+1)(\ell-1)]=\ell^3-\ell^2$. This adds
$(\ell^2+\ell+1)(\ell^3-\ell^2)$. Changing to the box coordinates
preserves the count.

Write $r_\ell=g_\ell/(1-g_\ell)$. Give a matrix score $-1$ if singular
modulo $\ell$ and $r_\ell$ otherwise. This has mean zero, second
moment $r_\ell$ and absolute value at most one. For each odd squarefree
$d\le Q=\lfloor L^{1/5}\rfloor$ take the product of these scores over
$\ell\mid d$ and sum the products over $d$, including 1. Denote this
sum by $S$ and the corresponding sum of products of $r_\ell$ by $J$.
For $\det M=2p$ we have $S=J$. Also $r_\ell\ge1/\ell$ and
$J\gg\log Q\gg\log P$. For the last bound write every positive integer
uniquely as $2^a d m^2$ with $m$ odd and $d$ odd squarefree, and
majorize the harmonic sum by $2\zeta(2)J$.

On a complete residue block modulo $[d,e]$, products for distinct
$d,e$ have zero correlation by the Chinese remainder theorem. For
$d=e$ the mean square is the product of the $r_\ell$. The relative
boundary loss when packing the box with complete blocks is
$O([d,e]/L)$ by discarding at most one terminal strip in each
coordinate. Summing the errors over at most $Q^2$ pairs gives
$$
 \mathop{\rm avg}_{M} S(M)^2=J+O(Q^4/L).
$$
The contribution of matrices with $\det M=2p$ is at least their
fraction times $J^2$. This proves (1). Enlarge smaller $h$ to
$\max(h,P^{-3/10})$ and divide by the number of primes in the interval,
which is $\gg P/\log P$. The proportion is
$O(P h^{7/2}+P^{-1/20})$. Dyadic summation gives the asserted natural
density among primes.

## Comparison and verification

[Pham's equidistribution result](https://arxiv.org/pdf/2611.18167#page=4)
concerns fixed sets. Our [earlier transfer](window-transfer-v17.md)
includes a range of slowly shrinking sets. [Kotsovolis and Woo](https://arxiv.org/pdf/2312.11445#page=4)
study prime values of determinants in expanding regions. Here the
shrinking shape and the fact that **one** matrix suffices for a prime
motivate a direct upper sieve with the shortest side explicit.

Run `python -B -S paper/gross-minima/check_sieve_v19.py` at the
repository root. The [enumeration](check_sieve_v19.py) finds 261, 3225
and 17101 singular matrices modulo 3, 5 and 7. The all-field count is
[formalized](../../lean/GrossCrossings/Directional/ArrivalLocal.lean).
The [limiting theorem](../../lean/GrossCrossings/Directional/ArrivalLimit.lean)
specifies the matrix and prime-population inputs. See the
[scope guide](shape-guide-v19.md) for the surrounding formal proofs.
In particular, [shortGrossPrimes_vanishing](../../lean/GrossCrossings/Directional/CubicBoxFamily.lean)
discharges these inputs for the family defined directly by integral
order bases and triples of independent Gross points.
