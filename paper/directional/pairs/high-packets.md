# Cancellation over translates of sets of characters

Let $G=(\mathbb Z/q\mathbb Z)^\times$ on one
[retained row](strip-cubefree.md). Put $T=P^{0.250125}$,
$X=U/T$, $Y=(P/U)/T$, $x=\log_P X$, $y=\log_P Y$ as in
[the sparse estimate](high-right-gram.md), so $x+y=0.49975$.
For sets of characters use product and quotient notation, e.g.
$E^2/E=\{\chi_1\chi_2/\chi_3:\chi_i\in E\}$.

**Proposition.** Take a nonempty $E\subset\widehat G$ satisfying
$$
 f=|E|\le\min(X,Y),\qquad |E^5/E^4|\le fP^{o(1)} .
$$
Select **any subset** of a union of $K$ translates of $E$ in the range
$\operatorname{cond}(\chi^2)>P^{0.3745}$. Allow arbitrary scalar
multipliers of modulus at most one on these characters. In the
bilinear test their total saves a fixed power relative to the row
mass whenever, for a fixed $\epsilon>0$,
$$
 K\sqrt f\le P^{\min(x-0.0005,y-0.0005,0.49925/3)-\epsilon}.       \tag{1}
$$
All the sets may vary by row and dyadic factor block. The coefficients
on the two factors have size $P^{o(1)}$ and are common to the selected
characters. We allow any odd cubefree $q$ in the row model, including a
prime $q$. The parameter $f$ is a cardinality and need not divide $q$.

For example, in the signed test one may take $f\asymp P^{0.1256}$,
$K\asymp P^{0.0623}$, or near equal factors $f\asymp P^{0.2498}$,
$K\asymp P^{0.0415}$. Unions of sizes $P^{0.1879+o(1)}$ and
$P^{0.2913+o(1)}$, respectively, are available **before** the high
conductor restriction. Only the high part is charged here.
A common translate retains a $1-o(1)$ fraction above the cutoff:
by the [local decomposition](strip-balanced-characters.md#4-the-conductor-of-the-square),
at most $P^{0.3745+o(1)}$ characters lie below or at the cutoff,
so the expected lost fraction for a uniform translate is
$P^{-0.1255+o(1)}$ or smaller. This is a size assertion and does
not say which translates carry the largest contribution.
The estimate
does not apply to arbitrary sets of those sizes.

## 1. A nonnegative kernel

Translate $E$ first so that $1\in E$. Put $B=E^2/E$, $D=BE$ and
$R=D/D=E^4/E^4$. Among the original translates choose a maximal
pairwise disjoint subfamily with representatives $\lambda_i$.
Every original translate meets one of these, so the entire union
is covered by the $\lambda_i B$. Join two different representatives
if $\lambda_i/\lambda_j\in R$. For fixed $i$ the disjoint sets
$\lambda_j E$ for its neighbours all lie in $\lambda_i R E$.
The degree is at most $|RE|/f=P^{o(1)}$. Greedy colouring thus gives
$P^{o(1)}$ classes. Assign each selected character to one covering
translate and work one colour at a time.

On $G$ form the nonnegative kernel
$$
 W(t)=\frac1f\left|\sum_{\chi\in D}\chi(t)\right|^2
     =\sum_{\eta\in R} c_\eta\eta(t),\qquad
 c_\eta=\frac1f\#\{(\alpha,\beta)\in D\times D:\alpha/\beta=\eta\}.
$$
Then $c_\eta\ge1$ on $B$ by
$\eta E\subset D$ and $E\subset D$. Moreover $c_\eta\le |D|/f$
and $\sum c_\eta^2\le |D|^3/f^2\le fP^{o(1)}$.
[HighKernel.lean](../../../lean/GrossCrossings/Directional/HighKernel.lean) checks the multiplicities and the transform identity.
For any interval $I$ let $I^*$ denote its terms coprime to $q$.
By Parseval, with $\mathbb E_t$ the uniform average on $G$,
$$
 \sum_{\eta\in B}\left|\sum_{w\in I}a_w\lambda_i(w)\eta(w)\right|^2
 \le \mathbb E_t
 \left|\sum_{w\in I^*}a_w\lambda_i(w)W(wt)\right|^2.              \tag{2}
$$
Expanding the right hand side inserts the weights $c_\eta^2$.
This is where the shape of the selection enters the proof.

## 2. Averaging a weighted Gram matrix

Write $A=U$ or $P/U$, $L=\lfloor A/T\rfloor\ge f$ and use a grid of
intervals $I$ of length $L$ meeting $[A/2,2A]$, with zero padding.
For one colour put
$$
 N_I(t)=\sum_{w\in I^*}W(wt),\qquad
 G_{I,ij}(t)=\sum_{w\in I^*}W(wt)\lambda_i(w)\overline{\lambda_j(w)}.
$$
There is one translation of the grid for which
$$
 \sum_I\mathbb E_t N_I(t)^2\ll P^{o(1)} A(L+f),\qquad
 \sum_I\mathbb E_t\|G_I^\circ(t)\|_{\rm Frob}^2
                  \ll P^{o(1)}K^2 A f ,                          \tag{3}
$$
where the circle denotes the off-diagonal part.

Indeed Parseval in $t$ gives a sum with weights $c_\eta^2$ of the
squared short sums of $\eta\lambda_i/\lambda_j$. For $i\ne j$
all these characters are nonprincipal by the colouring. For a
nonprincipal character, summing those squares over $I$ and averaging
over the $L$ translations costs $O(P^{o(1)}A)$ by
[the mean square over starting points](high-right-gram.md#2-an-average-over-all-starting-points).
For $N_I$ only $\eta=1$ is principal, at cost $O(AL)$ before
multiplication by $c_1^2\le P^{o(1)}$. This proves the two bounds
in expectation. A common translation follows by averaging the sum
of the two nonnegative quantities divided by their respective bounds.

For each $t,I$, the sum over $i$ of the squares on the right of (2)
is bounded by
$$
 P^{o(1)}N_I(t)\big(N_I(t)+\|G_I^\circ(t)\|_{\rm Frob}\big).
$$
This is the operator norm bound with the two factors $\sqrt{W(wt)}$
on the coefficient and character vectors. Sum and apply Cauchy with
(3). Since $f\le L$ this gives
$$
 \sum_{I,\chi\ {\rm selected}}
  \left|\sum_{w\in I}a_{I,w}\chi(w)\right|^2
       \ll P^{o(1)}AL(1+K\sqrt{f/L}) .                           \tag{4}
$$
The argument works for each colour separately, allowing different
grids for different colours in the bilinear estimate. Equivalently,
to use a single grid in (4), sum the normalized quantities from (3)
over colours before averaging. The extra factor is $P^{o(1)}$.

## 3. The saving and its scope

Take one dyadic level of
[the input size](high-right-gram.md#4-grouping-by-the-size-of-the-input-sum)
with $S=P^s$ selected characters. On each factor use the better of
(4) and the sparse Gram bound, choosing the grid for that bound.
The two Gram factors now use $\min(S,K\sqrt f)=P^w$, say. The
fourth moment still uses the actual count $P^s$. By the same separated
Fourier expansion and Cauchy argument the exponent relative to the
row mass is at most
$$
 \min(-0.020675,(0.0005-s)/4)
 +\tfrac12\left((w-x/2)_++(w-y/2)_+\right)+o(1).
$$
Replacing $s$ by $w\le s$ only increases this bound. The
[three cases in the sparse estimate](high-right-gram.md#4-grouping-by-the-size-of-the-input-sum)
give a fixed saving under (1). The grids may be chosen separately
for each level because the levels are fixed before partitioning the
factor ranges. There are only logarithmically many nonnegligible
levels. This proves the proposition.

The effective exponents in the two examples are $0.1251$ and
$0.1664$. In the first case $x\ge0.125775$ and $y\ge0.249875-o(1)$.
In the second $x,y=0.249875+o(1)$. Both satisfy (1) with a fixed margin.
See [HighPacket.lean](../../../lean/GrossCrossings/Directional/HighPacket.lean)
for the exponent computation. The equivalence there concerns the
displayed exponent bound only.

## 4. Sets available at every modulus

For a target size $1<m\le|\widehat G|$, take a subgroup chain
from the trivial group to $\widehat G$ with cyclic quotients.
Such a chain is obtained by adjoining one element at a time.
Take a step $H\subset H'$ with $h=|H|<m\le |H'|$. If $\rho H$
generates $H'/H$, set
$$
 \ell=\lceil m/h\rceil,\qquad
 E=\bigcup_{j=0}^{\ell-1}\rho^j H .
$$
Then $m\le f=h\ell<2m$ and $|E^5/E^4|\le(9\ell-8)h\le9f$.
There are at least $|\widehat G|/(2f)$ disjoint translates by
packing consecutive blocks in each coset of $H'$. This gives the
stated examples since $|\widehat G|=P^{0.5+o(1)}$.

For a cyclic character group one can simply use consecutive powers
of a generator. More generally any set of $f$ consecutive powers of
a single character of order at least $f$ works. For characters induced
from one divisor the subgroup itself works. The
[plane-sum argument](high-upper-crt.md) permits larger divisors
in an unbalanced block, with fewer twists. None of these bounds
can be summed over a cover of the full character group at the required
scale.
