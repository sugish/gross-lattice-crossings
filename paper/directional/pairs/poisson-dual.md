# Counting short relations one column at a time

The [frequent-type argument](poisson-rates.md#3-growing-factorial-moments)
gives a quantitative Poisson approximation until the number of possible
sign columns consumes the available inputs. We improve the range by
counting congruence relations on the **rows**. A loss of dimension can
release some of the constraints on the next column. A covolume estimate
bounds the cumulative loss over all dimension changes.

## 1. Result

Keep the [torsion model](poisson-signs.md#1-model-and-statement), with
pairwise coprime orders $N_i\ge3$, $m$ inputs, first sign positive,
$M=2^{m-1}$ labels, and an independent shift of order dividing two.
The shape is either in a fixed compact family or averaged against Haar
probability. Given the shape, the independent torsion points are
uniform at the prescribed exact orders.

**Theorem.** Theorems A and B of
[the rate estimates](poisson-rates.md#1-results) hold with
$$
 R=\left\lfloor\frac{\sqrt{\log m}}{20}\right\rfloor,
 \qquad \xi,\eta>0,\qquad \xi+\eta<1/6 .
 \tag{1}
$$
Here logarithms are natural. In particular the supremum errors of
the exponential law for the minimum and the $1/v$ survival law
for the second-to-first ratio $(v\ge1)$ are
$O_c(\exp(-c\sqrt{\log m}))$ for any $0<c<(\log 2)/40$.
The same error bounds the total variation distance of the first
$b$ ordered labels from independent uniform labels for each fixed
$b$, even jointly with their arrival bins as in Theorem B.
The implied constants may depend on the compact family, $b$ and
the parameters in (1).

It suffices to prove (A) of that note. Its Sections 4–6 then apply
verbatim, since $R\to\infty$ and $\exp(-\xi m/R)$ decreases faster
than $\exp(-C R)$ for every fixed $C$. We prove the following
estimate for $1\le r\le R$, intervals $I_a\subset[0,R]$ with any
endpoint conventions, and any deterministic $|w|\le1$ on all
ordered $r$-tuples of labels, with repetitions allowed.
$$
\left|
 \mathbb E\sum_{\boldsymbol\sigma}^{*}w(\boldsymbol\sigma)
            \prod_{a=1}^r\mathbf1_{I_a}(Z_{\sigma^a})
 -M^{-r}\left(\prod_a |I_a|\right)
                 \sum_{\boldsymbol\sigma}w(\boldsymbol\sigma)
\right|\le e^{-m/6}.
\tag{2}
$$
The star requires distinct rows. Summing (2) over at most
$\exp(\xi m/R)^r$ bin lists gives (A) with the desired exponent,
since the second term of (2) is the marked Poisson expectation.
Throughout the proof $m$ is sufficiently large, uniformly in
$r$, the orders, the intervals and the weights.

## 2. Fourier estimates for a list of rows

Represent the $r$ labels by a sign matrix, with columns
$c_i\in\{-1,1\}^r$. Choose a lattice basis to identify $T$ with
$(\mathbb R/\mathbb Z)^2$. For $h\in\mathbb Z^2$ and
$D=N/\gcd(N,h_1,h_2)$, the Fourier coefficient of uniform
exact-order-$N$ measure is
$$
 \widehat\nu_N(h)=\frac{\mu(D)}{J_2(D)},\qquad
 J_2(D)=D^2\prod_{\ell\mid D,\ \ell\ \mathrm{prime}}(1-\ell^{-2}).
 \tag{3}
$$

Indeed at $N=\ell^a$ subtract the full $(\ell^{a-1})$-grid from
the full $\ell^a$-grid before normalizing. This gives $1$ for $D=1$,
$-1/(\ell^2-1)$ for $D=\ell$ and zero otherwise. CRT multiplies
these expressions.

Set
$$
 H=M^4,\qquad U=\frac{Rm}{\log m},\qquad h_0=\lceil10U\rceil .
$$
Call a tuple good if every nonzero $z\in\mathbb Z^r$ with
$\|z\|_\infty\le H$ has more than $h_0$ violations
$N_i\nmid z^tc_i$. For any nonzero Fourier frequency of sup norm
at most $H$ on $T^r$, its two columns of scalar frequencies
$z,z'\in\mathbb Z^r$ include a nonzero one. At each violation for
that column the order $D_i$ in (3) for
$h=(z^tc_i,(z')^tc_i)$ is greater than one. These $D_i$ are
pairwise coprime, so their product is at least $h_0!$. The absolute
Fourier coefficient for the joint distribution on a good tuple
is at most $\zeta(2)/(h_0!)^2$ by (3). Translating the points
has no effect on the bound.

We give explicit smoothing details since both the dimension and
the precision vary. On each scalar circle independently use the
probability density proportional to
$$
 \left|\sum_{a=0}^{P-1}e^{2\pi i a x}\right|^{2n},
 \qquad n=8R,\qquad P=\lfloor H/n\rfloor .
$$
Its Fourier support lies in $[-H,H]$. On $|x|\le1/(4P)$ the
inner absolute value is at least $2P/\pi$, by the sine formula.
For $\delta=M^{-3}\le |x|\le1/2$ it is at most $1/(2\delta)$.

Thus the probability that any of at most $2R$ coordinates moves
by more than $\delta$ is at most
$$
 4RP\left(\frac{\pi}{4P\delta}\right)^{2n}
 \le M^{-8R}
$$
for large $m$. Convolving a good tuple with this kernel gives a
density differing from one by at most
$(2H+1)^{2R}\zeta(2)/(h_0!)^2\le M^{-8R}$ in sup norm.
Indeed $\log(h_0!)=(10+o(1))Rm$ while
$2R\log(2H+1)=(8\log 2+o(1))Rm$.

For later use, consider deleting a set $E$ of input indices and
conditioning on their values. For a set of $j$ output rows, suppose
no nonzero integer vector on those rows with sup norm at most $H$
annihilates every remaining column modulo its own $N_i$. Replace
the other inputs by independent **full** $N_i$-grids. The original
law on those inputs is bounded above by the new law times
$\prod_{i\notin E}N_i^2/J_2(N_i)\le\zeta(2)$.
For the full grids every nonconstant frequency in the smoothing
box vanishes exactly, so the smoothed law on these $j$ rows is
Haar. The upper comparison is uniform in the conditioned translation.

### Turning smoothing into small-ball estimates

Choose the reduced basis $(s,0),(xs,1/s)$ with $s$ the shortest
length and $|x|\le1/2$. Write $\rho=\sqrt{R/(\pi M)}$. If
$s\ge2\rho$, the target annuli have Haar areas $|I_a|/M$.
Moving each basis coordinate by at most $\delta$ changes distance
by $O(\delta/s)$ since $s$ is absolutely bounded. Expanding or
contracting the annuli by this width changes their probabilities
by at most $O(\rho\delta/s+(\delta/s)^2)=O(\delta)$, by the
Voronoi cell bound in [the cusp estimate](poisson-rates.md#2-controlling-the-cusp).

If $s<2\rho$, membership in any target forces the second basis
coordinate modulo one into $[-s\rho,s\rho]$. Even after expansion
by $\delta$ in that coordinate this has length $O(R/M)$.
This elementary strip estimate avoids imposing any lower cutoff
on the shortest length.

For a good tuple, compare its unsmoothed hit event from both sides
using these enlarged and contracted sets, allowing the exceptional
smoothing probability above. When $s\ge2\rho$ the difference from
$M^{-r}\prod |I_a|$ is
$$
 O\big(r\delta(CR/M)^{r-1}+M^{-8R}\big)
$$
for an absolute constant $C$, by telescoping the product of areas.
For smaller $s$ use the upper bound $(CR/M)^r+O(M^{-8R})$.
The smaller shapes have probability $O(R/M)$ under Haar measure
and are absent eventually on each fixed compact family. Summing
these errors over at most $M^r$ tuples gives $2^{-m}\exp(o(m))$.

For the conditional comparison with $j$ projected rows the same
upper argument, multiplied by $\zeta(2)$, gives a uniform bound
$(CR/M)^j$ on the probability of hitting all the targets, on
**every** shape, increasing $C$ if necessary.

## 3. An exceptional set and its dimension

For a given exceptional set $E$ define
$$
 \mathcal L(E)=\{z\in\mathbb Z^r:N_i\mid z^tc_i\ \text{for }i\notin E\},
 \quad
 V(E)=\operatorname{span}_{\mathbb R}
          \big(\mathcal L(E)\cap[-H,H]^r\big),\quad W(E)=V(E)^\perp.
$$
Here $V$ denotes the space of relations, so $W$ plays the geometric
role of the frequent span in the earlier proof. Write
$k=\dim V$, $j=r-k$. Project $W$ injectively to $j$ coordinates.

No nonzero element of $V$ is supported on these coordinates, since
the projected image is all of $\mathbb R^j$. In particular the
conditional estimate $(CR/M)^j$ of Section 2 applies to the rows
selected by these coordinates. For $j=0$ read the bound as one.

For each tuple of distinct labels that is not good, start with a
set $E$ of at most $h_0$ violations witnessing this, so $k\ge1$.
If the coordinate functions on $W$ are pairwise distinct up to
sign, call this case **separated** and retain $E$. Otherwise there
is a vector $a=e_l\pm e_n$ in $V$ for distinct indices $l,n$.
The next observation permits us to enlarge $E$ only once.

Choose $k$ independent short vectors as rows of an integer matrix
$B$. Let $\Delta_0\ne0$ be a $k$-rowed minor. By Cramer's rule
$\Delta_0 a$ is an integral combination of the rows, whence
$N_i\mid\Delta_0 a^tc_i$ for $i\notin E$.
Because $a^tc_i=0,\pm2$, the product of the $N_i$ outside $E$
for which $a^tc_i\ne0$ divides $2|\Delta_0|$.
Hadamard's inequality gives
$$
 |\Delta_0|\le(H\sqrt r)^r
            \le \exp((4\log 2+o(1))Rm).
 \tag{4}
$$
We repeatedly use the following count. A set of pairwise coprime
integers $>1$ of product at most $\exp((C_0+o(1))Rm)$ for an
absolute $C_0>0$ has size at most $(C_0+o(1))U$. Indeed the product
of $l$ of them is at least $l!$, and $\log U=(1+o(1))\log m$.

Add all these nonzero positions to $E$. Its final size is at most
$14U$ for large $m$. Recompute $V,W,k,j$ using this final set.
The enlarged relation space still contains $a$, and all positions
with $a^tc_i\ne0$ now lie in $E$. Call this the **pair case**.
There is at least one such position, since the two labels are
distinct and their first entries agree. Thus
$\sum_{i\in E}(a^tc_i)U_i$ is uniform of exact order greater than
one by [formula (4) of the main proof](poisson-signs.md#2-uniform-estimates-on-a-torus).
It equals the indicated sum or difference of the two output points,
since the shift has order dividing two. It must be within $2\rho$
of zero. Condition on the exceptional inputs first. The projected
bound of Section 2 still holds and is multiplied by the indicator
of this necessary event. Using
[the averaged packing estimate (D)](poisson-rates.md#2-controlling-the-cusp)
gives a hit probability in the pair case bounded by
$$
 (CR/M)^j\,O(mR/M).
 \tag{5}
$$
The same bound holds on every fixed compact family.

## 4. Counting without listing the possible relation spaces

We prove that the numbers of exceptional tuples for a given final
$k$ are at most
$$
\begin{array}{ll}
 ((3/4)2^j)^m\exp(32(\log 2)R^2m/\log m+o(m))
           &\text{in the separated case},\\[2mm]
 (2^j)^m\exp(32(\log 2)R^2m/\log m+o(m))
           &\text{in the pair case}.
\end{array}
 \tag{6}
$$
Counting can ignore the prescribed first column. Fix the final $E$
and read the other columns in index order.

### The cost of a new congruence

Start with $L_0=\mathbb Z^r$. After $t$ columns let $L_t$ be the
lattice of solutions of the congruences read so far, $V_t$ the span
of the vectors of $L_t$ in $[-H,H]^r$, and $D_t=L_t\cap V_t$.
Write $d_t=\dim V_t$. The $V_t$ decrease by inclusion, and their
last value is $V(E)$. The covolume $v_t$ of $D_t$ in $V_t$ satisfies
$v_t\le(H\sqrt r)^{d_t}$ by selecting short independent vectors.
We have $v_0=1$.

At a step where $d_t=d_{t-1}$ the ratio $v_t/v_{t-1}$ is the
index $[D_{t-1}:D_t]$ and divides the current order $N_i$, since
the new condition takes values in $\mathbb Z/N_i\mathbb Z$.
At a drop of dimension, supplement a basis of $D_t$ with
$d_{t-1}-d_t$ short vectors of $D_{t-1}$ to span $V_{t-1}$.
This produces a sublattice of $D_{t-1}$, so
$$
 v_{t-1}\le v_t(H\sqrt r)^{d_{t-1}-d_t}.
$$
Multiplying shows that the product of the indices at **all**
constant-dimension steps is at most
$(H\sqrt r)^k(H\sqrt r)^{r-k}=(H\sqrt r)^r$.
The indices greater than one are pairwise coprime. By (4) and
the count following it, mark at most $3U$ such steps, as well as
the at most $r$ dimension drops.

### The other columns

At an unmarked step $D_t=D_{t-1}$. The new column therefore
annihilates $V_{t-1}\cap\mathbb Z^r$ modulo $N_i$. In fact
multiplying each integral vector of $V_{t-1}$ by the product
of the previous orders puts it in $D_{t-1}$, and this product
is invertible modulo $N_i$. Also mark the at most one even order.
For each odd $N_i$ fix an odd prime $\ell_i\mid N_i$.
The primitive lattice $V_{t-1}\cap\mathbb Z^r$ is a direct
summand of $\mathbb Z^r$, by extending a basis of this saturated
lattice. Its reduction modulo $\ell_i$ has dimension $d_{t-1}$.
Annihilation leaves at most $2^{r-d_{t-1}}$ sign columns, by
injective projection onto $r-d_{t-1}$ coordinates over the field.
Here the residues of the two signs are distinct.

This proves the desired bound on choices in the pair case.
In the separated case it also suffices when $d_{t-1}>k$.
Suppose then that $d_{t-1}=k$. At all such steps the relation
space is the same final space $V$, already determined by the
prefix. Use the matrix of independent short rows and pivot minor $\Delta_0$
as in (4). Express one pivot coordinate $x_a$ of vectors of
$W=\ker B$ as
$$
 \Delta_0 x_a=\sum_{b\in J}\Delta_b x_b
$$
in the $j$ free coordinates $J$. The integers $\Delta_b$ are
signed minors bounded as in (4). The same equation holds for
solutions modulo $\ell_i$.

If at least two coefficients $\Delta_b,\Delta_{b'}$ are nonzero,
mark the primes dividing $\Delta_0\Delta_b\Delta_{b'}$. At the
other primes each free sign vector has at most one completion, and
at most three quarters can be completed. Indeed, after fixing the
other signs, the square of the expression for $x_a$ cannot be one
for all four sign pairs. Its alternating sum on that face is
$8\Delta_b\Delta_{b'}/\Delta_0^2\ne0$ in the field.

If there is only one nonzero coefficient, mark the primes dividing
$\Delta_0(\Delta_0^2-\Delta_b^2)$. This integer is nonzero because
$W$ is separated. No sign column is possible at any other prime.
If all coefficients vanish, just mark the primes dividing
$\Delta_0$, with the same conclusion. This includes the possibility
$j=0$. The product of the additional distinct primes marked this
way is at most $2(H\sqrt r)^{3r}$, so at most $9U$ more indices
are marked. The choice of pivot and coefficients can be fixed at
the first step with dimension $k$.

### Summing the possibilities

Including $E$, at most $14U+3U+r+1+9U\le32U$ positions have to
be set aside. Record their positions and which belong to $E$.
The number of such records is at most
$\sum_{a\le32U}\binom ma2^a=\exp(o(m))$. Given this record and
a prefix, each ordinary step has at most $(3/4)2^j$ choices in
the separated case and $2^j$ in the pair case. This bounds the
number of continuations at that step even though the exceptional
positions were designated using the completed tuple. Indeed all
constraints used for an ordinary step follow from the prefix,
the fixed final dimension and membership in the given case.

At each position set aside, allow all $2^r$ choices. Even the
crude extra factor $((4/3)2^R)^{32U}$ has logarithm at most
$32(\log 2)R^2m/\log m+o(m)$. This proves (6).

## 5. Completion of the estimate

Multiply (6) by the projected small-ball bound $(CR/M)^j$
in the separated case and by (5) in the pair case. The factors
$2^{jm}/M^j=2^j$, $(CR)^j$ and the number of possible dimensions
cost only $\exp(o(m))$. The resulting contribution of exceptional
tuples is at most
$$
 \big((3/4)^m+2^{-m}\big)
 \exp\left(32(\log 2)R^2m/\log m+o(m)\right).
$$
Their main terms in (2) are covered by the same bound, since
$r\ge j+1$ and each contributes at most $(R/M)^r$. Repeated labels
on the reference side cost at most $\binom r2 R^r/M$.
Adding the good-tuple errors from Section 2 proves (2), because
$$
 \log(4/3)-32(\log 2)/400>1/6.
$$
This proves the theorem. The argument uses only finite Fourier
estimates on the torus, coprimality, and elementary bounds on
sublattices. Its input for the selection step is the factorial
measure estimate (2). The untruncated shape average is taken at
the level of probabilities or integrated errors throughout.
