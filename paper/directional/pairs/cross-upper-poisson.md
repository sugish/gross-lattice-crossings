# Cancellation between rows in the two-factor Poisson sum

Use [the logarithmic bins](cross-ratio-poisson.md) and the
[rough quartic rows](cross-quartic.md), with $P^-(q)>P^{.03}$.
Keep $Q=P^{1/2}$, $H=P^{.249875}$, $J_0=P^{.24975}$,
$T=Q/H$, $R=P^{1/8}$, $\mathcal M=P^{o(1)}R HJ_0$, and
$\delta=P^{-\sigma}$ for $.028\le\sigma\le.060$.

**Proposition.** The original positive bin masses satisfy
$$
                   \sum_i x_i^2\ll\delta P^{.000125+o(1)} .       \tag{1}
$$
In the middle range of the [two Poisson sums](cross-ratio-poisson.md#2-completing-the-two-factors),
replace the rounded input set by a smooth majorant $W_0(j/H)$,
keeping $(j,q)=1$. All terms with $h\ne0$, summed over the rows
before taking the square, then have squared bin norm
$\ll\delta P^{-.006}\mathcal M^2$. This last estimate is for the
smooth majorant. The loss in (1) comes from its $h=0$ mass, larger
than the rounded mass by $H/J_0=P^{.000125}$. We do not obtain
a constant bound at the full bin width.

## 1. A local mean square of Jacobi measures

Let $\mathcal B$ consist of rows in an interval of length
$B=\delta R\ge P^{.065}$. As usual $q=q(r)$, and $\chi_q$ denotes
the Jacobi symbol, extended by zero on nonunits. Take arbitrary
$|b_r|\le1$, with zeros permitted, and
$$
 \mu=\sum_{r\in\mathcal B} b_r\sum_{a\bmod q}\chi_q(a)\delta_{a/q}
 \quad\text{on }\mathbb R/\mathbb Z .
$$
For arbitrarily small fixed $\epsilon>0$ put
$N=T^2P^{4\epsilon}$ and
$\mu_N(\theta)=\sum_{m\in\mathbb Z}\psi(m/N)\widehat\mu(m)e(m\theta)$,
where $\psi$ is fixed, smooth and compactly supported, equal to one
on $[-1,1]$. Then
$$
           \|\mu_N\|_\infty\ll NB,\qquad
           \|\mu_N\|_2^2\ll N^2 B^2 P^{-.030+o(1)}.               \tag{2}
$$
For the first bound the smoothing kernel is
$\ll_C N(1+N\|\theta\|)^{-C}$ by Poisson summation. Since $N\ge q$
for large $P$, the sum of absolute translates over one grid is
$O(N)$, uniformly in position. Its integral in absolute value is
$O(q)$. Thus a single pair of grids in the second bound costs
$O(NQ)$ even without cancellation.

At most $O(B^2P^{-.03})$ ordered pairs have a common factor,
including the diagonal. Indeed for fixed $r$, each prime $\ell\mid q(r)$
allows at most four classes for $s\bmod\ell$, hence $O(1+B/\ell)$
partners, and the number of prime factors is bounded. If two coprime
moduli have square product they are both squares. There are $O(1)$
square rows in the whole range. In fact $q=u^2$ gives
$x^2-156u^2=40$ with $x=13r^2+1$. All $\alpha=x+\sqrt{156}u$
are positive of comparable size, and distinct solutions have
$|\alpha/\alpha'-\alpha'/\alpha|=2\sqrt{156}|x'u-xu'|/40$
bounded below, since proportional positive solutions coincide.

For the remaining pairs let $q'=q(s)$ and $c=qq'$. In the scalar
product of the two smoothed grids the difference variable
$h=aq'-a'q\bmod c$ parametrizes the pair by CRT. The character
product equals $\chi_c(h)$ times a fixed sign. Periodizing the
Fourier transform of $|\psi|^2$ therefore gives, up to sign,
$$
                   N\sum_{h\in\mathbb Z}\chi_c(h)
                                \widehat{|\psi|^2}(Nh/c).
$$
A reversal of $h$ has no effect on the bound. The primitive conductor
$f>1$ is the product of primes occurring to odd exponent in $c$.
Remove coprimality to the other primes by inclusion-exclusion.
For each inclusion-exclusion divisor $d$, partial summation and the
[Burgess bound with parameter 2](https://arxiv.org/pdf/2511.17778#page=1)
for the primitive character give
$O(P^{o(1)}(c/(Nd))^{1/2} f^{3/16})$ before the factor $N$.
Indeed the partial sums up to $t$ are $O(t^{1/2}f^{3/16+o(1)})$
for $t\ge1$ and vanish below one. The derivative of the Schwartz
weight after scaling is integrable against $t^{1/2}$.
This includes square factors in either modulus. Summing the divisors
costs $P^{o(1)}$, so the pair costs at most
$NP^{.437375+o(1)}$ since $c/N\ll P^{.49975}$.
Together these estimates prove (2).

## 2. From Jacobi measures to Kloosterman sums

For $g=1$ the product frequency in the
[original calculation](cross-ratio-poisson.md#3-product-frequencies-and-their-second-moment)
now has coefficient
$$
 B_r(n)=\sum_{(j,q)=1}W_0(j/H)\mathrm{Kl}_q(-4nj^2,1),
$$
where $W_0$ is smooth, compactly supported in $(3,6)$ and at least
one on $[4,5]$. Uniformly over the preceding row blocks,
$$
 \sum_{|n|\le 5T^2P^{2\epsilon}}
 \max_{\mathcal I\subset\mathcal B}
 \left|\sum_{r\in\mathcal I} B_r(n)\right|^2
             \ll B^2 P^{.735375+O(\epsilon)+o(1)} .              \tag{3}
$$
Here $\mathcal I$ denotes a subinterval in the row ordering.

First consider a fixed subinterval containing $m$ rows. On unit
inputs make the change of variable $y=-j^2/(4a)$ in the Kloosterman
sum to obtain
$$
 B_r(n)=q^{-1/2}\sum_{a\bmod q}^{*} e_q(16an)
              \sum_{(j,q)=1} W_0(j/H)e_q(-\overline{4a}j^2).
$$
Extend **only this last sum** to all $j$. The change in one row
has squared norm over the $n$ range
$\ll (q+N)H P^{-.03}$, by Parseval over $n$ and then over
$\overline{4a}$. Indeed the positive squares are distinct below $q$
and $O(HP^{-.03})$ inputs are nonunits. Cauchy over the $m$ rows
costs $O(m^2 NH P^{-.03})$ for this error.

Completing the unrestricted sum by Poisson and the odd quadratic
Gauss formula gives, for a unit scalar $\xi_q$,
$$
 \xi_q\frac{H}{q}\sum_{\ell\in\mathbb Z}
       \widehat W_0(\ell H/q)
       \sum_{a\bmod q}\chi_q(a)e_q\big(a(16n+\ell^2)\big).
$$
The tails $|\ell|>TP^\epsilon$ are negligible to arbitrary power.
To separate $q/Q$ from $\ell/T$, use the Fourier series in $z=q/Q$
of $z^{-1}\widehat W_0((\ell/T)/z)$ after a fixed smooth cutoff
on a compact positive interval containing all these $z$.
Its coefficients are $O_C((1+|j|)^{-C})$ uniformly in $\ell$ by
Schwartz decay. Thus it suffices to use (2) with bounded row
coefficients and one polynomial
$$
      K(\theta)=\sum_{|\ell|\le TP^\epsilon}w_\ell e(\ell^2\theta),
      \qquad |w_\ell|\le1 .
$$
Since $|16n+\ell^2|\le N$ eventually, the required sums, apart
from the factor $H/Q$, are Fourier coefficients at $-16n$ of
$K\mu_N$ (using the sign convention $\widehat\mu(m)=\int e(-m\theta)d\mu$).
Parseval and Hölder bound their squared norm including the factor by
$$
       (H/Q)^2\|K\|_4^2\,\|\mu_N\|_\infty\|\mu_N\|_2 .
$$
We have $\|K\|_4^2\ll TP^{\epsilon+o(1)}$ by the divisor bound
for sums of two squares, with zero treated separately.

For the maximum in (3), decompose each prefix into dyadic intervals
in the row ordering, paying logarithmic factors by Cauchy. At any
one level the intervals are disjoint. Their measures satisfy
$\sum_{\mathcal I}\|\mu_{N,\mathcal I}\|_\infty^2\ll N^2 B^2$
by the individual bound $O(Nm)$, and
$\sum_{\mathcal I}\|\mu_{N,\mathcal I}\|_2^2
\ll N^2B^2P^{-.03+o(1)}$ by the same pair count as in (2),
which summed absolute scalar products. Hence Cauchy over the
intervals gives (3), since
$$
         -.50025+.250125+1.0005-.015=.735375 .
$$
The nonunit error has exponent at most $.50025+.249875-.03$
up to $O(\epsilon)$. Differences of prefixes allow arbitrary intervals.

## 3. Restoring the moving bins

Use (2) of [the Poisson calculation](cross-ratio-poisson.md)
with the smooth positive majorant above. Its $h=0$ term costs
$O(H^2\delta)$ per row and bin. For $k=0,\ h\ne0$, the
Ramanujan estimate there gives the additional saving
$V/(Hq)\ll P^{-.124875}$ relative to this bound.
For the other terms keep dyadic $S\le TP^\epsilon$ as there.
Below $S=\delta^{-2}P^{.001}$, the same absolute square argument
with $J_0$ replaced by $H$ gives, after dividing the squared bin
norm by $\mathcal M^2$,
$$
       \ll P^{o(1)}\delta S^2(1+S^2/Q)H/J_0^2
       \ll\delta P^{-.007625+o(1)} .
$$
For larger $S$ with $g=(h,k,q)>1$ keep the factors of $g$ in
the original estimate. Per row before normalization the bound is
$$
 \ll P^{o(1)}H^3(\delta S/g^2+1/g)(1+S^2/(Qg))(1+Hg/Q).
$$
Since $g>P^{.03}$, the product of the first and last parentheses
is $O((\delta S+1)P^{-.03})$, more than sufficient after
normalization. These estimates use the triangle inequality over rows.

For $g=1$, divide the row range into $O(1/\delta)$ intervals of
length $B=\delta R$. Fix a bin $i$ and a dyadic $S$.
To use the same frequency range across rows, enlarge the dyadic
constants and use a common scale
$\max(|h|Q/V,|k|V/Q)\asymp S$ instead of $q$ in the partition.
On this range the nonstationary estimates in the original calculation
still hold. For fixed $h,k$ of the same sign the stationary position
in $v$ is $\sqrt{3h/k}\,q(r)$. It meets the enlarged bin for only
$O(1)$ row blocks, by $q'(r)/q(r)\asymp1/R$.
Conversely each block and frequency pair meets $O(1)$ bins.
Keep whole compatible blocks, since the omitted terms are negligible.

In the integral put $w=q(r)x/V$. The phase becomes
$-3h/x-kx$, independent of the row. Differentiating the remaining
weight with respect to $r$ costs $O(1/(\delta R))$ in amplitude
and in total variation in the integration variable. Indeed after
rescaling $x$ by the fixed factor $Q/V$, the support has length
$O(\delta)$ and the first derivative of the differentiated bin
cutoff costs $O(1/(\delta^2 R))$. All derivatives of the other
smooth factors obey the same bounds by Schwartz decay.
The second derivative test therefore bounds the integral and
its total variation over one row block by $O(S^{-1/2})$.
This also allows the factor $(Q/q(r))^{1/2}$ in the weight.

The restriction $(h,k,q(r))=1$ may vary within a block.
Insert $\sum_{d\mid(h,k,q(r))}\mu(d)$ before partial summation.
For each $d\mid(h,k)$ this restricts the block to rows with
$d\mid q(r)$. In applying (3) below to the resulting restricted
sums one must also sum over $d$. At each dyadic prefix level,
the proof of (3) uses only sums of absolute pair bounds and squared
row counts. A row or row pair occurs for at most $P^{o(1)}$ divisors
of its modulus, so (3) holds **summed over $d$**, at this same cost.

Apply partial summation over the rows in each block and Cauchy
over compatible blocks and frequency pairs for one bin. There are
$O(S^2)$ such combinations per bin, including the bounded choice of
blocks per pair. Summing over bins costs bounded multiplicity per
block and pair. Each $n=hk\ne0$ has $P^{o(1)}$ factorizations.
The squared bin norm divided by $\mathcal M^2$ is thus bounded by
$$
 P^{o(1)}\frac{H^2 S}{Q\mathcal M^2}
       \delta^{-1}B^2 P^{.735375+O(\epsilon)}
 \ll \delta P^{-.014+O(\epsilon)+o(1)}.
$$
Here $B^2/\delta=\delta R^2$ and
$-.5+.250125-.4995+.735375=-.014$.
Taking $\epsilon$ small proves the claimed bound for the nonzero modes.

## 4. Returning to rounded entries

On middle blocks let $E_i$ be the absolute nonzero-mode error
after normalization. The positive majorant gives, allowing logarithms,
$$
 x_i\ll P^{o(1)}(\delta H/J_0+E_i),\qquad
 \sum_i E_i^2\ll\delta P^{-.006},\qquad
 \sum_i x_i\ll P^{o(1)} .
$$
Multiply the first inequality by $x_i$, sum and use Cauchy for
the error to get (1). For dyadic blocks with smaller factor
$m\ll P^{.375}$, there is no rounding loss: by
[the maximal mean square](cross-bdh.md#1-keeping-the-square-before-the-last-cauchy-inequality)
the sum over $m\asymp M$ of the squared row masses at $m$ is
$\ll M_r^2/M$, including the smooth comparison. Here $m\le X^{.376}$,
and each bin restricts $m$ to $O(M\delta)$ integers with bounded
overlap, since $M\gg P^{.075}$ and $T^{-1}=o(\delta)$.
Cauchy in these integers gives (1), even with $\delta P^{o(1)}$
on the right. Dyadic and orientation splits cost logarithmic factors.

## 5. What the saving removes

For the original $N_0=\lfloor P^{.029}\rfloor$ bins, (1) bounds
$N_0$ times the contribution of pairs in
$|\log(v'/v)-b|\ll P^{-.0292}$ by $P^{-.000075+o(1)}$, for an
arbitrary common $b=b(P)$. Each finer interval of this length has
boundedly many possible partners in either direction. Sum their
products by Cauchy. If the centre can vary arbitrarily with the
first entry, use instead width $P^{-.0582}$ and
$\max_i x_i\le(\sum_i x_i^2)^{1/2}$ to get $P^{-.0000375+o(1)}$.
No coprimality **between** entries is required here.

At the full width $\asymp P^{-.029}\log P$, covering each bin
by $O(\log P)$ intervals of length $P^{-.029}$ and applying
Cauchy gives only $N_0\sum_i x_i^2\ll P^{.000125+o(1)}$ in
the original bins. This does not establish the [constant
threshold](cross-rough-sieve.md). Nor does the argument allow
arbitrary signed coefficients on the two original factors.

[Sieve weights on both factors](cross-limit-sift.md) remove the
subpower loss in the full-width bound and give order one if the
rounding width is held fixed.

### Why the rounding still matters

For example, retaining a single Fourier mode $e(2j/r)$ would
centre the dual $j$-frequency near $2q/r\asymp P^{.375}$.
Its square need not lie inside the flat band $N=T^2P^{4\epsilon}$
used in §2. Even after subtracting the square of the centre, the
variation over width $T$ has scale $P^{.625125}$. Hence the common
polynomial $K$ and the same bandwidth cannot simply be reused.

[CrossJacobi.lean](../../../lean/GrossCrossings/Directional/CrossJacobi.lean)
proves the signed CRT identity for the difference of the grids
and the equality of the two sums with any kernel.
[CrossBin.lean](../../../lean/GrossCrossings/Directional/CrossBin.lean)
checks the exponent arithmetic and the finite inequality in §4.
Run `python -B -O check_cross_phases.py` for a separate finite
audit. It tests the completed Gauss sums by exact divisibility by
cyclotomic polynomials, the shift in [the rational-frequency proof](cross-lower-extended.md)
and the grid bijection. The uniform analytic estimates are paper proofs.
