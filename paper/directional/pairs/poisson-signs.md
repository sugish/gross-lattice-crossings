# Poisson extremes of signed torsion sums on a flat torus

A single marked point can give exponentially many completion labels.
Their squared distances from zero have unit-rate Poisson statistics
on the scale of the first few labels. The proof allows arbitrarily
unequal local orders. Its key step controls pairs of sign rows that
agree up to sign on every frequently occurring column.

## 1. Model and statement

Let $\Lambda\subset\mathbb R^2$ have covolume one. Write
$T=\mathbb R^2/\Lambda$, with its Euclidean quotient distance $d$
and Haar probability. For each $m\ge2$, take **any** pairwise coprime
integers $N_1,\ldots,N_m\ge3$. Independently choose $U_i$ uniformly
among the points of order exactly $N_i$ in $T$. Fix $t\in T[2]$,
allowing $t=0$. The same results hold for an independent random $t$
supported on $T[2]$ by conditioning. Put
$$
 \mathcal S_m=\{\sigma\in\{-1,1\}^m:\sigma_1=1\},\quad
 M=2^{m-1},\quad X_\sigma=t+\sum_{i=1}^m\sigma_iU_i,\quad
 Z_\sigma=\pi M d(X_\sigma,0)^2,\quad
 \Xi_m=\sum_{\sigma\in\mathcal S_m}\delta_{Z_\sigma}.
 \tag{1}
$$
Global negation preserves the distance since $2t=0$. No label is zero.
Indeed, the sum before translation has order $\prod_i N_i>2$ by
coprimality. Even though distinct labels can tie in distance, the
process counts each label. The points satisfy exact relations. Varying
two free signs gives $X_{++}+X_{--}=X_{+-}+X_{-+}$.

For odd squarefree $k$ with $m$ prime factors the order-$2k$ model uses
the prime factors as $N_i$ and a uniform nonzero $t\in T[2]$.
The Chinese remainder theorem (CRT) identifies the independent local
choices with one uniform point of order $2k$. Its local sign changes
give (1). If a plane of determinant $4kp$ has the markings in
[the completion formula (3)](layer-atoms.md#1-plane-classes-and-the-two-delays),
scaling its area $2\sqrt{kp}$ to one gives
$Z_\sigma=\pi M(h_\sigma-p/k)/(2\sqrt{kp})$.
The probability theorem here concerns the random markings.
Using it for an ensemble of arithmetic planes requires a separate
equidistribution argument.

**Theorem 1.** As $m\to\infty$, the point process $\Xi_m$ converges
in law on $[0,\infty)$, with the vague topology, to a Poisson point
process of intensity $dx$. Writing $Z_{(1)}\le Z_{(2)}\le\cdots$
for the order statistics, we have
$$
 \lim_m\Pr(Z_{(1)}>x)=e^{-x}\quad(x\ge0),\qquad
 \lim_m\Pr(Z_{(2)}/Z_{(1)}>u)=u^{-1}\quad(u\ge1).
 \tag{2}
$$
The limits hold along every array of such orders, every choice of
$t$, and every sequence of shapes in a fixed compact family $K$ of
unimodular lattices. In particular they hold at any fixed shape.

Here is a quantitative form. In sums with a star the $r$ rows
$\boldsymbol\sigma=(\sigma^1,\ldots,\sigma^r)$ are ordered and
distinct. For each fixed integer $r\ge1$, $0<A<\infty$, any intervals
$I_i\subset[0,A]$ with either endpoint convention, and any deterministic
complex weights $|w(\boldsymbol\sigma)|\le1$,
$$
 \mathbb E\sum_{\boldsymbol\sigma}^{*}w(\boldsymbol\sigma)
      \prod_{i=1}^r{\bf1}_{I_i}(Z_{\sigma^i})
 =
 \frac{\prod_{i=1}^r |I_i|}{M^r}
      \sum_{\boldsymbol\sigma}^{*} w(\boldsymbol\sigma)
 +O_{K,r,A}\big((3/4)^m\big).
 \tag{3}
$$
The implied constant is independent of all orders, weights and
intervals. In particular, one can weight by a function of the signs.
The exponent in (3) is sharp already for four rows.

## 2. Uniform estimates on a torus

Write $\nu_D$ for uniform probability on the points of exact order
$D$. Their number is
$$
 J_2(D)=D^2\prod_{\ell\mid D,\ \ell\ {\rm prime}}(1-\ell^{-2})
 \ \ge\ D^2/\zeta(2).
$$
This follows by counting the primitive pairs of residues in a basis.
For integers $a_i$, the sum $\sum_i a_iU_i$ has law $\nu_H$ where
$$
 H=\prod_i \frac{N_i}{\gcd(N_i,a_i)} .
 \tag{4}
$$
For a single order $N$, divide $a,N$ by $g=\gcd(N,a)$. Reduction
of primitive pairs modulo $N$ to primitive pairs modulo $N/g$ has
equal fibres. At each prime power this is either an unrestricted
lift of a primitive pair or the entire primitive set over a trivial
target. Multiplication by $a/g$ is then invertible. CRT combines the
independent factors, with units in each component. The case $H=1$
gives the point mass at zero.

There are two useful bounds, uniform on $K$. A shortest nonzero
vector of $\Lambda$ has length at least some $s_K>0$. Hence for
$D>1$ and $\rho\ge0$,
$$
 \nu_D\{z:d(z,0)\le\rho\}\ll_K\rho^2.
 \tag{5}
$$
Each point counted has a representative $v/D$ with
$0\ne v\in\Lambda$, $\|v\|\le D\rho$. There are none for
$D\rho<s_K$. Otherwise disjoint disks of radius $s_K/2$ around
these vectors bound their number by $O_K((D\rho)^2)$. Divide by
$J_2(D)$. The exclusion of zero is essential at small denominators.

For a Lipschitz function $f$ on $T$, with Lipschitz constant
$\operatorname{Lip}(f)$,
$$
 \left|\int f\,d\nu_D-\int_T f\,dz\right|
 \ll_K \operatorname{Lip}(f)\frac{1+\log D}{D}.
 \tag{6}
$$
The full $n$-grid has integration error
$O_K(\operatorname{Lip}(f)/n)$, by partition into scaled fundamental
cells of uniformly bounded original diameter. Such cells exist on
$K$, for example by choosing reduced bases. Möbius inversion expresses
the primitive average as a signed sum of full $(D/b)$-grid averages
with weights $\mu(b)(D/b)^2/J_2(D)$ for $b\mid D$. The weights sum
to one. Summing the errors gives (6) since
$\sum_{b\mid D}b^{-1}\le1+\log D$.

## 3. Frequent column types

Fix $r,A,K$ from now on. For a tuple of rows let
$c_i=(\sigma^1_i,\ldots,\sigma^r_i)^t$ be its $i$th column. Call
a type $c\in\{-1,1\}^r$ frequent if it occurs at least
$L=\lceil m/\sqrt{\log m}\rceil$ times. All remaining columns
together have size at most $h=2^r L=o_r(m)$. We work with $m$
large enough that some type is frequent. Let $V$ be the real span
of the frequent types, $j=\dim V$, and
$b=|V\cap\{-1,1\}^r|$. There are only finitely many possible $V$
for fixed $r$.

Choose $j$ linearly independent frequent types and $j$ row indices
giving an invertible minor. For each chosen type add the $U_i$ from
all its occurrences. These $j$ sums are independent, even after
conditioning on all inputs outside the chosen types. By (4) each has
law $\nu_D$ with $D$ the product of at least $L$ distinct integers
$\ge3$. Thus $D\ge L!$, and $\log(L!)/\log M\to\infty$.
For every fixed $B>0$, replacing these $j$ inputs by independent
Haar variables costs $O_{K,r,B}(M^{-B})$ for a test of Lipschitz
constant one on the list of output points. This follows by replacing
one variable at a time in (6), since each variable enters every
output with coefficient $\pm1$. The output points on the selected
rows then have independent Haar laws. The chosen minor gives a
surjective torus homomorphism, as one can solve on real lifts, and
the remaining inputs only translate the outputs.

The same replacement error $O_{K,r,A,B}(M^{-B})$ holds for products
of interval indicators on the selected rows, and on any other rows
whose marginal after replacement is Haar. Indeed all rows here have
Haar marginals since at least one input enters with coefficient
$\pm1$. For any desired $B>0$, bracket each annulus in distance by
Lipschitz cutoffs of width $\eta=M^{-B-1}$, taking the product of the
upper or lower cutoffs. These products have Lipschitz constants
$O_r(\eta^{-1})$. For large $m$ the radius
$\rho=\sqrt{A/(\pi M)}$ plus $\eta$ is below $s_K/2$. The Haar mass
within $\eta$ of the two radii is $O_{K,A}(\eta)$ by the Euclidean
area formula, including an inner radius of zero. The same argument
works for a singleton. Apply the Lipschitz estimate with exponent
$2B+2$. All bounds are uniform in the conditioned inputs.

The joint hit probability on the selected rows therefore equals
$M^{-j}$ times the product of their interval lengths, up to
$O_{K,r,A,B}(M^{-B})$. For $j=r$ this proves the desired main term
per tuple. For $j<r$ it bounds the probability that all $r$ rows hit
by $O_{K,r,A}(M^{-j})$, conditionally on every input of a rare type.
This last statement follows also by averaging out any unselected
frequent types. We use $B=2r+3$ below.

## 4. Saving an extra factor for exceptional columns

Project $V$ onto $j$ coordinates on which projection is injective.
Thus $b\le2^j$. The number of tuples for a given $V$ is at most
$$
 b^m\sum_{u=0}^{h}\binom mu (2^r)^u=b^m\exp(o_r(m)).
 \tag{7}
$$
Only rare columns can lie outside $V$. The estimate follows from
$\binom mu\le(em/u)^u$ for $u\ge1$ and $h/m\to0$.

Suppose an integer vector $\lambda$ annihilates $V$ and
$N_i\nmid\lambda^tc_i$ for at least one $i$.
The sum of the entries of $\lambda$ is even, by reducing its pairing
with a frequent type modulo two. Consequently
$$
 \sum_{a=1}^r\lambda_a X_{\sigma^a}
   =\sum_{i:c_i\notin V}(\lambda^tc_i)U_i .
 \tag{8}
$$
This is a function of rare inputs alone. Its order is $>1$ by (4).
A hit on all rows forces (8) into a ball of radius $\|\lambda\|_1\rho$.
For bounded $\lambda$ this costs $O_{K,r,A}(1/M)$ by (5).
**Condition first on the rare inputs.** The bound $O(M^{-j})$ from
Section 3 still holds, and the conditional hit probability vanishes
unless the extra ball condition holds. Integrating gives
$O(M^{-j-1})$.

Two situations supply a bounded $\lambda$.

* If two coordinate functions on $V$ agree up to sign, take their
  difference or sum. The rows are distinct and cannot be opposites
  because the first entry of both is one. Some pairing equals
  $\pm2$, which is nonzero modulo every $N_i\ge3$.
* If some $c_i\notin V$ has $N_i>r!$, extend a basis of $j$ frequent
  columns by $c_i$. Take $j+1$ rows on which the enlarged matrix
  is nonsingular. Expanding its determinant down the last column
  gives a vector of cofactors on these rows, extended by zero.
  It annihilates $V$ and has pairing with $c_i$ of absolute value
  between $1$ and $(j+1)!\le r!$. The coefficients are bounded
  by $j!$.

By (7) the total contribution from these situations at any rank
$j<r$ is $O_{K,r,A}(2^{-m}\exp(o_r(m)))$. In all remaining tuples,
columns outside $V$ occur only at positions with $N_i\le r!$.
There are at most $r!$ such **positions known in advance**, since
the orders are distinct. The tuple count now drops to $O_r(b^m)$.

If $j<r$ and no two coordinates on $V$ agree up to sign, some
dependent coordinate is a linear form in the $j$ projected
coordinates with at least two nonzero coefficients. Indeed a single
coefficient would have to be $\pm1$, since $V$ contains a sign vector.
After fixing the other signs, at most three of the four choices
of these two signs can give the value $\pm1$. Otherwise the square
of the form would be constant on that face despite a nonzero
cross term. Hence $b\le(3/4)2^j$. The remaining contribution is
$O_{K,r,A}((3/4)^m)$.

To complete (3), sum the full-rank estimate from Section 3 and bound
the deficient tuples as above. Their omitted main terms are at most
$O_{r,A}(2^{-m}\exp(o_r(m)))$ by (7) with $j\le r-1$.
Each estimate is absolute, so it survives the prescribed weighting.

## 5. From factorial moments to extremes

For pairwise disjoint bounded intervals, repeat each interval in
(3) the required number of times and set $w=1$. This gives every
mixed falling factorial moment of the counts. Since
$(M)_r/M^r\to1$, the limits are the corresponding products of powers
of the interval lengths. Here $(v)_r=v(v-1)\cdots(v-r+1)$.
Ordinary mixed moments follow by expanding powers into falling
factorials. These determine convergence in law to independent
Poisson counts. Indeed first moments give tightness, higher moments
give uniform integrability of each fixed monomial, and the limiting
Poisson vector has a moment generating function finite near zero.

For a nonnegative continuous function of compact support, approximate
it uniformly on a bounded interval by step functions on disjoint
intervals. The Laplace functional error is at most the uniform error
times the expected count there, uniformly bounded by (3). This
proves point process convergence, including the endpoint zero.
Count convergence gives joint convergence of every fixed number
of first arrival times, since the probability of fewer than that many
points in $[0,A]$ tends to the corresponding Poisson probability,
which vanishes as $A\to\infty$. Ties among those arrivals have
probability tending to zero by simplicity of the limiting process.
The first two arrivals are $E_1,E_1+E_2$ for independent mean-one
exponentials. Their ratio exceeds $u\ge1$ with probability
$\int_0^\infty e^{-z}e^{-(u-1)z}\,dz=1/u$. This proves (2).

For a fixed distribution of shapes, including Haar probability,
apply bounded convergence at the level of Laplace functionals or
bounded continuous tests. The shape and the limiting process are
independent. This argument makes no assertion about convergence of
untruncated moments in the cusp.

## 6. The signs selected by the first arrivals

Use any deterministic rule to break ties. Let $\Sigma^1,\ldots,\Sigma^b$
be the labels of the first $b$ arrivals, where $b$ is now any fixed
positive integer. For a function $w_m$ on ordered tuples of $b$
distinct labels, let $\overline w_m$ be its average over the $(M)_b$
such tuples.

**Theorem 2.** Under the hypotheses of Theorem 1, the joint law of
$\Sigma^1,\ldots,\Sigma^b$ approaches uniform sampling without
replacement in total variation. More precisely, write $\Xi$ for the
unit-rate Poisson process. For every fixed event $E$ prescribing
counts on finitely many bounded intervals,
$$
 \sup_{|w_m|\le1}\left|
 \mathbb E\big[w_m(\Sigma^1,\ldots,\Sigma^b){\bf1}_{E}(\Xi_m)\big]
   -\overline w_m\Pr(\Xi\in E)\right|\longrightarrow0.
 \tag{9}
$$
The estimates are uniform on each compact family $K$, over the
orders and over $t$. The intervals in (9) are fixed. The assertion
does not condition on the precise real values of the distances.

**Proof.** First fix $A>0$, an integer $q\ge b$ and pairwise disjoint
ordered intervals $I_1<\cdots<I_q$ in $[0,A]$. Require exactly one
arrival in each $I_i$ and no other arrival in $[0,A]$. For each
ordered tuple of $q$ distinct labels hitting the prescribed intervals,
let $n$ be the number of other labels hitting $[0,A]$. Weight the
tuple by $w_m$ of its first $b$ rows. The desired weighted
probability is the expectation of the sum with the extra factor
$\mathbf{1}_{n=0}$. Replace that factor by
$\sum_{l=0}^L(-1)^l\binom nl$. The absolute error per tuple before
weighting is at most $\binom n{L+1}$ by the elementary alternating
binomial identity.

For fixed $l$, the weighted sum with factor $\binom nl$ counts
$l$ extra distinct rows in $[0,A]$, divided by $l!$.
By (3) at order $q+l$ its expectation is
$$
 \overline w_m\frac{(M)_{q+l}}{M^{q+l}}
     \left(\prod_{i=1}^q |I_i|\right)\frac{A^l}{l!}
 +O_{K,A,q,l}\big((3/4)^m\big).
$$
Indeed every ordered initial $b$-tuple has the same number of
extensions. Apply the unweighted formula with $l=L+1$ to bound the
error. Sending $m$ to infinity for each fixed $L$, then $L$ to
infinity, gives the weighted probability
$\overline w_m e^{-A}\prod_i |I_i|+o(1)$ uniformly over the weights.
The coefficient of $\overline w_m$ is precisely the Poisson
probability of the prescribed configuration.

Take $A$ large enough to cover all intervals of $E$. Partition
$[0,A]$ into disjoint intervals of mesh at most $\epsilon$, respecting
the endpoints of $E$ and using singletons if necessary. Discard
configurations having fewer than $b$ points or having a cell with
at least two points. The rest are a finite disjoint union of the
configurations just treated. For fixed partition, the discarded
probability converges by Theorem 1 to its Poisson counterpart,
bounded by
$$
 e^{-A}\sum_{l=0}^{b-1} A^l/l!+\tfrac12 A\epsilon.
$$
Use the second falling factorial moment in each cell for the
second term. First let $\epsilon\downarrow0$, then $A\to\infty$.
This proves (9), including total variation by taking the sure
event. $\square$

**Corollary 3 (joint overlaps).** With the first sign fixed as in
(1), the vector
$$
 \left(\frac1{\sqrt m}\sum_{i=1}^m\Sigma_i^a\Sigma_i^c
 \right)_{1\le a<c\le b}
 \tag{10}
$$
converges jointly to independent standard normal variables,
independent also of the limiting point process and of every fixed
list of first arrival times. Taking absolute values gives independent
half-normal variables and removes the choice between each sign row
and its negative.

To prove this, first sample $b$ labels independently and uniformly.
The probability of a repeated label is at most $\binom b2/M$.
Columns $i\ge2$ give independent identically distributed vectors
of pairwise products. Each has mean zero and covariance the identity,
since in the product for two distinct pairs some independent sign
appears exactly once. The first column contributes $1/\sqrt m$
to each coordinate. The multivariate central limit theorem proves
the assertion for independent sampling, hence also for sampling
without replacement. Now take $w_m$ in (9) to be a characteristic
function test of (10). This proves joint convergence with every
fixed vector of interval counts. The marginal convergence gives
joint tightness, and counts on bounded intervals with rational
endpoints determine the limiting process. Ordering the first
arrivals is almost surely continuous at that process by simplicity,
local finiteness, no point at zero and infinitely many points in
total. This gives the stated independence.

## 7. The orders of a sum and a difference

There is a weighted overlap visible from the group law alone.
For the first two labels let $D_+$ and $D_-$ be the orders of
$X_{\Sigma^1}+X_{\Sigma^2}$ and $X_{\Sigma^1}-X_{\Sigma^2}$.
Put $B_i=N_i/\gcd(2,N_i)>1$,
$S^2=\sum_i(\log B_i)^2$ and $\theta_i=(\log B_i)/S$. By (4) and
$2t=0$,
$$
 D_+=\prod_{\Sigma^1_i=\Sigma^2_i}B_i,\qquad
 D_-=\prod_{\Sigma^1_i\ne\Sigma^2_i}B_i,\qquad
 W_m=\frac{|\log(D_+/D_-)|}{S}
    =\left|\sum_i\theta_i\Sigma_i^1\Sigma_i^2\right|.
 \tag{11}
$$
Changing the sign of either representative interchanges the orders
and preserves $W_m$.

**Corollary 4.** The statistic $W_m$ converges in law to the absolute
value of a standard normal variable if and only if
$\max_i\theta_i\to0$. If $\max_i\theta_i\to1$ then $W_m\to1$ in
probability. The assertions hold uniformly in the shape on $K$
for any array of orders satisfying the respective condition.

By Theorem 2 and the collision bound, the law in (11) differs in
total variation by $o(1)$ from
$|\sum_i\theta_i\varepsilon_i|$ for independent fair signs.
One may randomize the first sign here because the remaining sum
is symmetric and the absolute value is taken. The central limit
estimate when the maximum weight tends to zero is the Lindeberg
theorem for bounded summands of vanishing maximum size and total
variance one. Conversely, for the independent comparison sum its
moment generating function is bounded by
$\prod_i\exp(u^2\theta_i^2/2)=\exp(u^2/2)$ at any real $u$, using
$\cosh v\le\exp(v^2/2)$. Thus its fourth powers are uniformly
integrable. A half-normal limit for its absolute value forces
$$
 3-2\sum_i\theta_i^4
   =\mathbb E\left(\sum_i\theta_i\varepsilon_i\right)^4
   \longrightarrow3.
$$
This forces the maximum weight to vanish. The moment argument
is applied only to the independent comparison sum. Finally, when
one weight tends to one, all remaining terms have total variance
tending to zero, proving the second assertion. In each convergent
case (9) gives joint convergence with the point process to
independent limits.

## 8. The first correction to the Poisson moments

The four-label relation at the start leaves a measurable trace.
Write $\epsilon_4=1$ if one of the local orders $N_i$ equals $4$
and $\epsilon_4=0$ otherwise. For four indices
$F=\{a,b,c,d\}\subseteq\{1,\ldots,r\}$ put
$A_i=\{z\in\mathbb R^2:\pi\|z\|^2\in I_i\}$ and
$$
 J_F=\int_{A_a\times A_b\times A_c}
            \mathbf{1}_{A_d}(u+v+w)\,du\,dv\,dw .
$$
These annuli are centrally symmetric. Substitution of one variable
by the signed sum has Jacobian of absolute value one, so $J_F$
is independent of the ordering of $F$.

**Theorem 5.** With the uniformity and intervals of (3), for every
fixed $r\ge1$,
$$
\begin{aligned}
 \mathbb E\sum_{\boldsymbol\sigma}^{*}
   \prod_{i=1}^r\mathbf{1}_{I_i}(Z_{\sigma^i})
 &= \prod_{i=1}^r |I_i|
    +(3+\epsilon_4)(3/4)^{m-1}
       \sum_{|F|=4} J_F\prod_{i\notin F}|I_i|\\
 &\qquad + O_{K,r,A}\big((5/8)^m\big).
\end{aligned}
 \tag{12}
$$
The sum is empty for $r<4$. In particular, for $C_x=\Xi_m([0,x])$,
$0\le x\le A$ and $r\ge4$,
$$
 \mathbb E(C_x)_r=x^r+
 (3+\epsilon_4)\binom r4
 \left(1-\frac{16}{3\pi^2}\right)x^{r-1}(3/4)^{m-1}
 +O_{K,r,A}\big((5/8)^m\big).
 \tag{13}
$$

### Which column spaces contribute?

The full-rank tuples contribute $\prod_i |I_i|$ up to
$O_{K,r,A}(2^{-m}\exp(o_r(m)))$ by Sections 3–4 and
$(M)_r/M^r=1+O_r(1/M)$. All cases with the extra saving in (8)
have error of the same size. This is $O_{K,r,A}((5/8)^m)$.
Of the remaining tuples it suffices by Section 4 to examine those
with $j<r$, $b>(5/8)2^j$ and no two coordinates on $V$ equal up to sign.

Use the projection onto $j$ coordinates again. Each dependent
coordinate is a linear form on $\mathbb R^j$ mapping more than
$5/8$ of the sign cube into $\{-1,1\}$. For each nonzero coefficient
some two successful vertices differ only at that position, since
the success fraction exceeds $1/2$. Subtraction forces that
coefficient to be $\pm1$. If the number $q$ of such coefficients
is even, the success fraction is zero. If $q$ is odd it is
$2\binom q{(q-1)/2}/2^q$. This equals $5/8$ at $q=5$ and
decreases thereafter, with ratio $(q+2)/(q+3)$ from $q$ to $q+2$.
The case $q=1$ is excluded. Thus every dependent coordinate is
a signed sum of three distinct projected coordinates.

A signed triple fails on a quarter of the cube, when all three
signed inputs agree. Two distinct triples up to overall sign
have failure sets intersecting in at most $1/8$ of the cube.
For the same support, inequivalent sign patterns give disjoint
failures. For distinct supports, condition on the first triple's
coordinates. At least one new fair sign is needed for the second
failure, whose conditional probability is at most $1/2$.
Thus simultaneous success for two inequivalent triples has
probability at most $5/8$. Equivalent forms would give two
coordinates equal up to sign.

Consequently $j=r-1$ and $V$ has a unique relation up to overall
sign of the form $\lambda^t c=0$ with four nonzero coefficients,
each $\pm1$, supported on a set $F$. We may discard all tuples
violating any of the congruences
$$
 \lambda^tc_i\equiv0\pmod{N_i}\qquad(1\le i\le m)
 \tag{14}
$$
by (8). The remaining tuples satisfy the corresponding relation
among the four torus points exactly, including the translation $t$.

### Counting the surviving relations

Each free column admits six sign patterns on $F$ when the pairing
is zero. The only possible nonzero pairing in (14) is $\pm4$
when $N_i=4$, giving two extra patterns in that column. The first
column is fixed to all plus signs. If $N_1\ne4$ then $\lambda$ must
have two pluses and two minuses, giving three choices up to overall
sign. If $N_1=4$ the all-plus relation is allowed as well. At most
one $N_i$ is four, and a free column of order four multiplies the
count by $8/6$. For each $F$ the sum over the permitted relations
of the numbers of column arrays satisfying (14) is therefore
$$
 (3+\epsilon_4)(6\cdot2^{r-4})^{m-1}.
 \tag{15}
$$

In (15) retain only arrays whose frequent span is exactly
$\lambda^\perp$. Indeed all frequent columns lie in this hyperplane
since at most one column pairs nontrivially. Arrays of smaller
frequent rank have count at most
$2^{(r-2)m}\exp(o_r(m))$ by (7). This bound also covers arrays with
repeated rows and those satisfying two nonproportional relations
(14), including simultaneous relations at order four. In each
case the frequent columns obey another independent linear constraint.
Thus the retained arrays are distinct tuples counted once. Removing
the lower ranks from (15) costs
$O_{K,r,A}(2^{-m}\exp(o_r(m)))$ **after multiplying by the rank
$r-1$ probability scale** $M^{-(r-1)}$. Their actual probabilities
were already handled by the classification of the frequent span.

### Integrating the fourth point

For each retained array, after the replacement of Section 3, the
$r-1$ points obtained by deleting any one row in $F$ are independent
Haar points. Projection onto those rows is injective on the
hyperplane. The remaining point is a signed sum of the other three
in $F$, since (14) also holds after the replacement. The replacement
cost for the joint event is $O_{K,r,A}(M^{-2r-3})$ per tuple.

The three points on their events have lifts of size at most $\rho$.
For large $m$, $3\rho<s_K/2$, so their signed sum has the Euclidean
distance of that lift from zero. Scaling all lifts by $\sqrt M$ and
using central symmetry gives the exact Haar hit probability
$$
 M^{-(r-1)} J_F\prod_{i\notin F}|I_i|.
$$
Multiplying by (15) and summing over $F$ proves (12).

When all intervals are $[0,x]$, scaling gives $J_F=x^3J$, where
$J$ is the probability that the sum of three independent uniform
points of a disk centered at zero belongs to the same disk. Use
radius one. The overlap area of two such disks at distance $v\le2$
is $a(v)=2\arccos(v/2)-(v/2)\sqrt{4-v^2}$, by subtracting two
triangles from the circular sectors. The sum of two points has
density $a(v)/\pi^2$ and the conditional hit probability for
the third point is $a(v)/\pi$. Thus, substituting $v=2\cos(u/2)$,
$$
 J=\frac2{\pi^2}\int_0^2 v a(v)^2\,dv
   =\frac2{\pi^2}\int_0^\pi (u-\sin u)^2\sin u\,du
   =1-\frac{16}{3\pi^2}.
$$
The three terms of the last integral are $\pi^2-4$, $-\pi^2/2$
and $4/3$ by integration by parts. This proves (13).
For fixed $x>0$, taking $r=4$ also proves sharpness of (3).
$\square$

## 9. Relation to earlier work

* [Borgs, Chayes, Mertens and Nair, Theorem 2.2 and Section 3.5](https://arxiv.org/pdf/cond-mat/0501760#page=4)
  prove local Poisson statistics and a normal limit for a fixed
  pair of overlaps in real number partitioning under assumptions
  on a common input density. Here the inputs have different finite
  supports. Equation (9) controls every bounded label test after
  selection, giving the joint limit in (10).
* [Kurlberg and Lester, Sections 3 and 7](https://arxiv.org/pdf/2112.08522#page=28)
  use random subset sums on a circle in studying
  [the spacings of lattice points on circles](https://doi.org/10.1007/s00222-025-01324-1).
  Lemma 7.2, Proposition 7.5 and Theorem 7.7 in the preprint
  illustrate the Haar and rank arguments. For continuous independent
  Haar inputs on a torus, fixing the first sign turns the other
  choices into subset sums of $2U_i$ translated by
  $t+U_1-\sum_{i\ge2}U_i$. The translation is then independent of
  those increments by conditioning on the other inputs. For exact
  finite orders the independence of this translation is unavailable.
  Sections 3–4 use products of orders within frequent types and
  a separate small-ball estimate for the other columns.
* [Granville and Kurlberg, Theorem 1](https://arxiv.org/pdf/math/0412135#page=3)
  obtain Poisson statistics for subsets of residue rings built by
  CRT under local correlation estimates. A local two-point set
  cannot satisfy their relative estimate (1) for distinct triples
  as the prime grows. In (1) here there are two signs at each
  component and the target is a fixed center on a two-dimensional
  torus. The fourth-order contribution (12) also distinguishes a
  local order of exactly four.

These comparisons describe the arguments used here. The proof is
unconditional and makes no claim of historical priority.
