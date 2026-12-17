# Moving the prime mass into one prescribed band of semiprimes

Use the [quadratic comparison model](strip-balanced-model.md),
including its actual $b_n$, row windows and class $3\bmod4$.
Write $x=2P$, $L=\log P$, $B_P=\sum_{p\ {\rm prime}}b_p\sim2P/L$,
and $\alpha=0.376$. Fix constants

$$
 \alpha<\beta<\gamma<0.3997,\qquad \eta>0,\qquad
 0.749875-\eta-\gamma>(1-\gamma)7/12 .                           \tag{1}
$$

Here $\eta$ denotes the extra subdivision exponent. The row sizes
stay $Y_r\asymp P^{0.749875}$. The range for $\gamma$ is precisely
what allows a positive $\eta$ in (1).

**Proposition.** There is a nonnegative sequence $\bar a_n\ll b_n$
that vanishes on primes, preserving the total comparison mass in
each row. Apart from primes, the only possible changes occur on
products $\ell v$ of two primes with $P^\beta<\ell\le P^\gamma$
and $\ell<v$. In particular all products of three primes keep
their original weights, including repeated factors. For each
fixed $B\ge0$ we have

$$
 \sum_{m\le x^\alpha}\tau(m)^B\max_{J\ {\rm interval}}
 \left|\sum_{n\in J,\,m\mid n}(\bar a_n-b_n)\right|
 \ll P^{1-\eta}/L .                                             \tag{2}
$$

All $m>1$ here actually give zero. This construction shows why
even power savings in the aggregate maximal Type I estimate and
exact agreement on three prime factors can miss the obstruction.
It does not impose the quadratic parametrization of the original
sequence. Sections 3 and 4 give a sparse version with simultaneous control
of bilinear errors outside the selected band. The
[local supply extension](strip-least-products.md) gives the same
construction in Sections 1–4 for **any** fixed
$0.376<\beta<\gamma<1/2$ with $\eta=0.006$.
For that choice one can even increase the Type I cutoff to any
fixed exponent $\alpha'<\beta$ with $\alpha'\ge0.376$. The exact
divisibility argument is unchanged, and the thinning error has
exponent at most $(1+0.375375+\alpha')/2<0.9376875<1-\eta$.

Section 5 gives the sharp length of a single exceptional interval
under (1). Section 6 gives the sharp number of exceptional smaller
primes throughout $0.376<\beta<1/2$. These examples explain why
sieve information outside a selected range can be insufficient to
produce primes. They concern auxiliary sequences only.

## 1. Local supply

Partition each row interval $(Z_r+2Y_r,Z_r+4Y_r]$ into
$\lceil 2Y_r/y\rceil$ equal half-open cells of length $\asymp y$,
where $y=P^{0.749875-\eta}$. This covers the profile support.
For each cell $J$ let $\mathcal P_J$ be the primes in $J$ that
are $3\bmod4$, and $\mathcal E_J$ the products in $J$ of the
specified two primes that are $3\bmod4$ as products. Uniformly,

$$
             |\mathcal P_J|\asymp y/L,\qquad
             |\mathcal E_J|\asymp y/L .                          \tag{3}
$$

We use [Thorner and Zaman, Theorem 1.1](https://arxiv.org/pdf/2108.10878v2#page=1)
and [Remark 1.2 and (1.6)](https://arxiv.org/pdf/2108.10878v2#page=2).
For fixed modulus four, either reduced class, and length
$X^{7/12+\epsilon}\le H\le X/2$ ending at $X$, these give
$\asymp H/\log X$ primes. Indeed one can take $A=1$ in the
small-modulus remark, the possible exceptional factor tends to one,
and one may halve $\epsilon$ in the theorem to absorb fixed factors.
To pass from the weighted sum to the count use $\log p\asymp\log X$.

For each prime $\ell$ in the prescribed band, the second prime
must lie in $J/\ell$ in the class $3\ell^{-1}\bmod4$. Its upper
endpoint is $X\asymp P/\ell$ and its interval length is
$H\asymp y/\ell$. For $t=\log\ell/L$, the quantity
$$
 0.749875-\eta-t-(1-t)7/12
$$
decreases in $t$ and is positive even at $t=\gamma$. Thus a common
fixed $\epsilon>0$ works, also for $\mathcal P_J$ itself by taking
$t=0$. Each $\ell$ gives $\asymp y/(\ell L)$ choices. The larger
factor exceeds $P^\gamma$, so different choices do not duplicate
products. Mertens' theorem gives
$\sum_{P^\beta<\ell\le P^\gamma}1/\ell\sim\log(\gamma/\beta)>0$
over primes, proving (3).

## 2. Exact redistribution before thinning

On row $r$ put

$$
 c_r=\frac{4PM_r}{\mathcal M Y_r},\qquad
 W_r(u)=W((u-Z_r)/Y_r),\qquad h_J=\inf_{u\in J}W_r(u).
$$

In the indicated class $b_n=c_r W_r(n)$. Delete all prime mass.
As a first step, assign the increment
$c_r h_J|\mathcal P_J|/|\mathcal E_J|$ to each element of
$\mathcal E_J$. This is $O(b_n)$ by (3), even for cells touching
zeros of $W_r$. The increment's total in $J$ falls short of the
deleted mass by

$$
 c_r\sum_{p\in\mathcal P_J}(W_r(p)-h_J)
 \ll c_r(y/L) P^{-\eta},
$$

since the profile is Lipschitz and $y/Y_r\ll P^{-\eta}$.
The total deleted mass in the row is $\asymp c_rY_r/L$ by
(3), using a fixed subinterval on which $W$ is bounded below
for the lower bound. Thus we can multiply **all increments in
the row** by the same factor $1+O(P^{-\eta})$ to replace exactly
its deleted mass. Denote the result by $\bar a_n$.

In one row and an arbitrary interval, the errors from all complete
cells are $O(c_rY_rP^{-\eta}/L)$ including the rescaling. The at
most two cut cells contribute $O(c_ry/L)$ by (3). Summing over
rows proves (2) for $m=1$ since $\sum_r c_rY_r=4P$.
Every modified integer has all its prime factors above $x^\alpha$
for large $P$, so (2) follows for the entire range.

For any $u,v>1$, a nonzero $\bar a_{uv}-b_{uv}$ requires one
factor to be the smaller prime in the prescribed band and the
other the larger prime. Hence **any** bilinear test avoiding both
orientations of this band gives exact agreement. This identifies
a necessary location for additional information.

Use the [least-prime sum and identity](strip-least.md) with
$\theta'=0.3759$ in all cutoffs. The identity applies unchanged
since $2(1-2\theta')>\theta'$ and $n^{3759/10000}$ cannot be a
prime for integer $n>1$. The truncated Möbius weight equals one
at all modified integers, so $M=0$ by the exact row totals.
The triple term vanishes identically. Thus $S=-B_P$ exactly.

## 3. A sparse version

Set $K=P/\mathcal M=P^{0.375375+o(1)}$. Independently for each
integer take $a_n^*=K$ with probability $\bar a_n/K$, zero
otherwise. This is possible since $\bar a_n\ll b_n\le P^{0.13}$.
The weights vanish on primes and outside the support of $b$,
and $a_n^*-b_n\ge-b_n$.

By [the simultaneous rounding estimate](strip-least-parity.md#2-matching-the-sparsity-and-the-pointwise-scale),
with probability $1-o(1)$ the left side of (2) with
$a_n^*-\bar a_n$ in place of $\bar a_n-b_n$ is at most
$P^{0.8756875+o(1)}$. The proof only uses the upper bound
$\bar a_n\ll b_n$ and the comparison count on multiples.
For fixed $B$ this is smaller than $P^{1-\eta}/L$ by (1).
Hence (2) holds for $a_n^*-b_n$, and the support size is
$(1+o(1))\mathcal M$ by $m=1$ and $\sum b_n\sim P$.

Exact agreement on individual triples is a property **before**
thinning. After thinning, include the three fixed sets of
integers in the triple region with $\omega(n)=1,2,3$ in the
same probability estimate, where $\omega$ counts distinct primes.
Each has expected count $O(P/K)$, so the total error in the
weighted triple term is $O(\sqrt{KPL}+KL)$ with probability
$1-o(1)$. The Möbius average is now $O(P^{1-\eta}/L)$ by (2).
The least-prime identity therefore gives $S=-B_P+o(B_P)$.

## 4. Simultaneous bilinear control after thinning

Here is a uniform strengthening of the sparse example. Set
$\rho=0.375375$, so $K=P^{\rho+o(1)}$. For any fixed
$0<\zeta<1/2-\rho$ we may choose the outcome in Section 3 so that
$$
 \sup_{|\xi_u|,|\kappa_v|\le1}
 \left|\sum_{P^{\rho+\zeta}<u\le\sqrt{x}}\sum_{v>1}
      \xi_u\kappa_v(a^*_{uv}-\bar a_{uv})\right|
      \ll P^{1-\zeta/4}.                                             \tag{4}
$$
Thus the error still saves a power for coefficients bounded by
$P^{o(1)}$, for instance any fixed power of the divisor function.
Restricting the smaller index to any subset costs nothing. In
particular **when $u$ avoids the chosen set of smaller primes** the same estimate
holds with $b$ in place of $\bar a$. On that range
$\bar a_{uv}=b_{uv}$ term by term, since a changed composite has
exactly one proper factor strictly above $1$ and at most $\sqrt x$, and that
factor belongs to the chosen set.

To see this, it suffices to test real signs. With one vector fixed,
a real bilinear form is linear in the other vector and its extrema
on a cube occur at vertices. Split complex coefficients into real
and imaginary parts at cost at most four. There are at most
$\exp(O(P^{1-\rho-\zeta}))$ pairs of sign vectors, because
$v\le 2P^{1-\rho-\zeta}$.

For fixed signs, first group all factorizations of the **same**
$n$. The coefficient $c_n$ of $a_n^*-\bar a_n$ is at most $\tau(n)$
in absolute value. Only after this grouping are the summands
independent. Their absolute values are at most $D=KP^{o(1)}$,
and their total variance is
$$
 V\le K\sum_n\tau(n)^2\bar a_n\le KP^{1+o(1)}.
$$
For a centered variable $Z$ bounded by $D$ and $|t|\le1/D$,
$\mathbb E e^{tZ}\le\exp(t^2\mathbb E Z^2)$ by the exponential
series. Applying this to the sum with
$t=\min(1/D,T/(2V))$ and to its negative gives a tail
$\le2\exp(-c\min(T^2/V,T/D))$ for some absolute $c>0$
(the case $V=0$ is immediate). For $T=P^{1-\zeta/4}$ the
exponent in the tail is at least $P^{1-\rho-\zeta/2-o(1)}$.
The union bound therefore tends to zero. We may impose (4)
alongside all the high-probability requirements of Section 3.

In particular take $\rho+\zeta=0.3759$. The same control applies
to any fixed finite list of [rough rectangles](strip-least-boxes.md)
by splitting into $u\le\sqrt x$ and $u>\sqrt x$, interchanging the
variables in the latter part. In the second part $v\le\sqrt x$ by
the support, and the restriction on $u$ stays in its coefficient.
Only the rectangles containing products of two primes in the
selected range can then have a main term in their discrepancy.

## 5. How narrow can the omitted interval be?

We can make the set of exceptional smaller factors much shorter.
Return to (1), in particular $\gamma<0.3997$, and keep the cell length from Section 1, and set
$$
 A=P^\beta,\qquad \sigma=0.25025,\qquad L=\log P.
$$
There is an interval $I_P\subset[A,2A]$ of length
$O(A P^{-\sigma}L)$ such that one can move the entire comparison
prime mass onto products of two primes whose smaller factor belongs
to $I_P$. Here $I_P$ may depend on $P$ and is common to all rows.
The estimate $0\le\bar a_n\le K$ is retained, though the constant
multiple of $b_n$ in the wider construction need no longer hold.
The Type I and bilinear conclusions for the sparse sequence persist.
Conversely the length is optimal up to a constant for storing a fixed
positive proportion of $B_P$ in such products with pointwise bound
$O(K)$ in these windows.

**Construction.** Fix a sufficiently large constant $C_1$.
Partition $[A,2A]$ into equal intervals of length comparable to
$C_1 A P^{-\sigma} L$. By the ordinary prime number theorem one of
them contains $\gg C_1 A P^{-\sigma}$ primes, with a constant
independent of $C_1$. For each of these primes $u$ the short-interval
calculation of Section 1 supplies $\gg y/(uL)$ prime partners in
each cell of length $y$, in the required class modulo four.
The products are all distinct by their smaller factor. Thus
the cell has $\gg C_1 P^{-\sigma} y/L$ possible recipients.
The numerator in the cell redistribution uses $O(y/L)$ primes,
so the ratio of the two counts is $O(P^\sigma/C_1)$.

The profile factor in row $r$ is $4K M_r/Y_r\asymp K P^{-\sigma}$
because $Y_r\asymp P^{0.749875}$ and $M_r\asymp P^{0.499625}$.
Consequently the increment at a recipient is $O(K/C_1)$, even
after row normalization. Since $\max b_n\ll K P^{-\sigma}$,
the new mean lies in $[0,K]$ for $C_1$ large enough.
The mass and interval arguments are unchanged. For the thinning
argument, the expected mass on multiples of $2\le m\le x^{0.376}$
is exactly the old one, and for $m=1$ the total is $O(P)$.
These bounds suffice for both Section 3 and (4).

**Lower bound on the length.** Let $J\subset[A,2A]$ be any interval.
For each prime $u\in J$ and each row, the number of possible
prime partners is $O(Y_r/(AL))$ by the same prime estimate on
the full window. Even using the maximum allowed weight everywhere
gives a total mass
$$
 \ll \frac{K}{AL}\sum_r Y_r\ \#\{u\in J:u\ {\rm prime}\}
 \ll \frac P L \frac{P^\sigma}{A}\ \#\{u\in J:u\ {\rm prime}\}.
$$
Here $K\sum_r M_r=P$. Reaching $\gg B_P$ therefore requires
$\gg A P^{-\sigma}$ primes. In particular the length $H_J$ is
at least a fixed positive power of $P$. The elementary upper sieve
gives $O(H_J/\log H_J)$ primes in this interval. Indeed apply
[the sieve bound](strip-least-small.md#1-the-sieve-estimate-used-here)
to its odd integers with level $H_J^{1/2}$, cutting at a prime
between $H_J^{1/50}$ and $2H_J^{1/50}$. Each progression has
error $O(1)$, and all primes in $J$ survive. Hence
$H_J\gg A P^{-\sigma}L$ as claimed.

For example, with $\beta=0.38$ the order of the exceptional
interval length is $P^{0.12975}\log P$. This is a statement about
the information supplied by the tests. The constructed sequence
does not satisfy the original quadratic parametrization. It gives
no counterexample to the desired Gross-lattice limit.

## 6. The minimum number of exceptional primes in any dyadic range

Now fix **any** $0.376<\beta<1/2$, $A=P^\beta$ and
$\eta=0.006$. The minimum number of smaller primes in $(A,2A]$
needed to hold the prime mass as in Section 5 is
$\asymp A P^{-\sigma}$, with $\sigma=0.25025$. A single set
works for all rows and all their cells. This extension concerns
the cardinality of the set. It makes no assertion about the
length of its enclosing interval.

Indeed in **each** cell there are $\gg y/L^2$ available products
with this smaller prime range. To see this, use
$$
 0.250125+\eta<\max\{(5/12)(1-\beta),(2/3)\beta\}.
$$
If the first entry suffices, the proof of Section 1 applies with
$\log\ell/L=\beta+O(1/L)$, summing over this single dyadic range.
Otherwise use [the moving intervals proof](strip-least-products.md#2-moving-two-short-intervals-together)
with $M=A$, taking its lower bound **before** summing over dyadic
ranges. For each prime $\ell$ the upper sieve bounds its number
of partners by $O(y/(AL))$. There are $O(A/L)$ primes in the range.
Hence for a sufficiently small fixed $c>0$ at least $\gg A/L$
of these primes each have $\ge c y/(AL)$ partners in the cell.

Select the primes independently with probability $C_1 L P^{-\sigma}$.
For sufficiently large $P$ this is below one. With probability
tending to one the total number selected is $O(C_1 A P^{-\sigma})$
and **every** cell has $\gg C_1 A P^{-\sigma}$ selected primes
meeting the partner bound. Indeed each failure has probability
$\le 2\exp(-c' C_1 A P^{-\sigma})$ by the exponential moment
bound for independent indicators, and there are only polynomially
many cells. Thus each cell has $\gg C_1 P^{-\sigma}y/L$ recipients.
The redistribution, cap and subsequent thinning of Section 5
apply unchanged. The converse count there used only the upper
bound on the number of partners. In this wider range use the same
elementary upper sieve on the full window of length $\asymp Y_r/\ell$
instead. The converse therefore applies to any set of primes
in this dyadic range.

Taking $\beta=0.38$, the necessary and sufficient number has order
$P^{0.12975}$. The logarithm in the interval length in Section 5
arises when one asks to fit these primes inside one interval.
