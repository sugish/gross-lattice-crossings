# The finite spectrum of corrections in the torsion model

Fix the shape of the torus. For each fixed factorial moment there is a
**finite list of exponential corrections above the scale $2^{-m}$**.
The list comes from sections of a sign cube. At the lower end of the list,
the error can exceed $2^{-m}$ times every fixed power of $m$. We determine
the sharp coefficient in its subexponential factor.

These statements concern the independent torsion inputs in
[the sign model](poisson-signs.md). The estimates are uniform on compact
sets of shapes. Passing these moment estimates through a noncompact shape
average or a varying arithmetic level would require separate bounds.

## 1. Statement

Write $T=\mathbb R^2/\Lambda$ with $\Lambda$ of covolume one.
Choose pairwise coprime integers $N_i\ge3$ and independent uniform points
$U_i$ of exact order $N_i$ in $T$, for $1\le i\le m$. Fix $t\in T[2]$.
Take one label $\sigma$ in each sign class modulo simultaneous negation,
using $\sigma_1=1$. Put

$$
 M=2^{m-1},\qquad X_\sigma=t+\sum_i\sigma_i U_i,\qquad
 Z_\sigma=\pi M\,\operatorname{dist}(X_\sigma,0)^2 .
$$

Fix $r\ge1$ and bounded intervals $I_1,\ldots,I_r\subset[0,\infty)$.
Set $A_a=\{x\in\mathbb R^2:\pi\|x\|^2\in I_a\}$.
For any deterministic weight $|w|\le1$ on ordered lists of $r$ labels
(including repetitions), define

$$
 F_m(w)=\mathbb E\sum_{\sigma^1,\ldots,\sigma^r}^{*}
 w(\sigma^1,\ldots,\sigma^r)\prod_{a=1}^r1_{I_a}(Z_{\sigma^a}).
$$

The star requires distinct labels. Equal intervals give factorial moments
when $w=1$. Intervals may also overlap.

Let $\mathcal C=\{-1,1\}^r$. Run through all nonzero real subspaces
$V$ spanned by subsets of $\mathcal C$. Write

$$
 j_V=\dim V,\quad b_V=|\mathcal C\cap V|,\quad
 \rho_V=b_V/2^{j_V},\quad
 L_V=V^\perp\cap\mathbb Z^r.
$$

Call $V$ separated if no two coordinate functions on $V$ are equal up
to sign. For a positive integer $n$, define

$$
 \mathcal C_n(V)=
 \{v\in\mathcal C:c\cdot v\equiv0\pmod n\text{ for every }c\in L_V\}.
$$

Use a $\mathbb Z$-basis of $V\cap\mathbb Z^r$ as the columns of $B$ and put

$$
 J_V=\int_{(\mathbb R^2)^{j_V}}
 \prod_a 1_{A_a}\left(\sum_b B_{ab}u_b\right)\,du.
$$

This integral has bounded support and is independent of the basis.
Using a sublattice of index $h$ instead would divide the integral by
$h^2$. Write $[C]$ for the labels obtained from an $r\times m$ sign
matrix $C$ by making the first entry of each row positive.
Put

$$
 \mathcal S_m(w)=
 \sum_{\substack{V\ \mathrm{separated}\\ \rho_V>1/2}}
 \frac{J_V}{2^r M^{j_V}}
 \sum_{\substack{C=(c_1,\ldots,c_m)\\ c_i\in\mathcal C_{N_i}(V)}}
 w([C]).
 \tag{1}
$$

The inner sum has no distinctness requirement.

**Theorem 1.** With natural logarithms and $c_0=(\log 2)/2$,

$$
 |F_m(w)-\mathcal S_m(w)|
 \ \le\ \frac1M
 \exp\left((c_0+o(1))\frac{m\log\log m}{\log m}\right).
 \tag{2}
$$

The $o(1)$ is uniform in the orders, the shift and the weights for fixed
$r,\Lambda,I_a$. For $w=1$ the summand for $V$ in (1) is

$$
 2^{j_V-r} J_V\,\rho_V^m
       \prod_{i=1}^m\frac{|\mathcal C_{N_i}(V)|}{b_V}.
 \tag{3}
$$

Only bounded orders can change the product. The full space contributes
$\prod_a |I_a|$. For the upper bound one may equally keep all separated
spaces, since the terms with $\rho_V\le 1/2$ total $O_r(M^{-1})$ with
a constant also depending on the intervals.

**Theorem 2.** For every fixed $r\ge2$ there is a sequence of distinct
odd primes $\ell_i\asymp i(\log(i+1))^2$ such that, taking $N_i=\ell_i$
and intervals of positive length,

$$
 F_m(1)-\mathcal S_m(1)
 \ \sim\ -\binom r2 \left(\prod_a|I_a|\right)\frac{B_m}{M}
 \tag{4}
$$

along a set of integers $m$ of natural density one. Here, for a sufficiently
large fixed $A$ depending on the shape and intervals,

$$
 B_m=\#\{S\subseteq\{1,\ldots,m\}:
               D_S=\prod_{i\in S}\ell_i\le\sqrt M/A\},
 \qquad
 \log B_m\sim c_0\frac{m\log\log m}{\log m}.
$$

Thus the coefficient in (2) cannot be reduced. The obstruction is a
pair of labels whose differing coordinates have too small a product of
orders to reach the target simultaneously.

## 2. The torus of a section

The lattice $V\cap\mathbb Z^r$ is saturated. A basis extends to a
unimodular basis of $\mathbb Z^r$, for instance by Smith reduction.
Consequently

$$
 H_V=B T^{j_V}=\{x\in T^r:c\cdot x=0\ \ (c\in L_V)\}.
$$

Any $j_V$ independent sign columns spanning $V$ also map Haar measure
on $T^{j_V}$ to Haar measure on $H_V$. In basis $B$ the map is a
nonsingular integer matrix and hence surjective.

For large $m$ the Haar probability of the targets on $H_V$ is exactly
$J_V M^{-j_V}$. Indeed the target points lift uniquely into
$\prod_a M^{-1/2}A_a$. Every integral relation from a fixed basis of
$L_V$ takes these lifts to a lattice vector of length $O(M^{-1/2})$,
hence to zero. In the resulting real subspace the measure is precisely
the one in $J_V$ after scaling. This also proves the claim for intervals
with either endpoint convention.

For any sign column in $V$, its entries are all congruent to $1$ modulo
two. Thus $c\cdot{\bf1}$ is even for $c\in L_V$, and the shift
$t{\bf1}$ belongs to $H_V$. The tuple
$t{\bf1}+\sum_i c_i U_i$ belongs to $H_V$ exactly when each
$c_i\in\mathcal C_{N_i}(V)$. Indeed a sum of torsion points of pairwise
coprime orders can vanish only if each term vanishes. We say in that
case that $C$ fits $V$.

Choose once and for all integral bases of all $L_V$. For every inclusion
$W\subset V$ with dimensions differing by one choose a basis of
$V\cap\mathbb Z^r$ extending a basis of $W\cap\mathbb Z^r$. Denote by
$\gamma\in\mathbb Z^r$ the functional giving the last coordinate on
this basis, extended to the ambient lattice. Fix $K_r\ge4$ larger than
all absolute evaluations on $\mathcal C$ of these finitely many
functionals and basis relations. Then $\mathcal C_n(V)=V\cap\mathcal C$
for $n>K_r$. Call the indices with $N_i>K_r$ large.
At most $K_r$ indices are small.

## 3. A single extra direction

Suppose $W\subset V$ have dimensions $j,j+1$. With the bases just chosen,
$H_V/H_W$ is identified with $T$ via $\gamma$. On the fibre of the
quotient point $z$, use Haar probability on the translate of $H_W$.
If $\hat z$ is a shortest lift, the target probability is

$$
 M^{-j} f(\sqrt M\hat z),\qquad
 f(y)=\int_{(\mathbb R^2)^j}
  \prod_a 1_{A_a}\left(\sum_{b=1}^j B_{ab}u_b+B_{a,j+1}y\right)\,du .
 \tag{5}
$$

Here $B$ is the chosen basis of $V$. This follows by the lifting
argument above, since a hit forces the last coordinate into a fixed
ball after scaling. The function $f$ has bounded support and integral
$J_V$. It is Lipschitz. For a displacement of size $\eta\le1$, the
difference is supported where one of the arguments is within
$O(\eta)$ of a boundary circle. All relevant variables are bounded,
and each row has a nonzero coefficient among the first $j$ columns
because $W$ contains a sign vector. Integrating in that variable gives
$O(\eta)$, also for a degenerate circle.

For $z$ uniform of exact order $D>1$, one has

$$
 \mathbb E f(\sqrt M\hat z)
  =\frac1M\left(J_V+
   O\left(\frac{\sqrt M}{D}\sum_{a\mid D}a^{-1}\right)\right).
 \tag{6}
$$

To see the point of excluding zero, for every $s>0$ one has

$$
 \sum_{\lambda\in\Lambda\setminus\{0\}} f(\lambda/s)
        =s^2 J_V+O(s).
$$

For $s\ge1$ use fundamental cells and the Lipschitz estimate. For small
$s$ no nonzero lattice point meets the support, and the remaining
bounded range follows by enlarging the constant. Apply Möbius inversion
with $s=D/(a\sqrt M)$ and divide by
$D^2\prod_{\ell\mid D,\ \ell\ {\rm prime}}(1-\ell^{-2})\gg D^2$.
For large $m$ the scaled support lies within the injectivity radius
before dilation, so each residue is counted at most once. This proves
(6). Independently, the probability of an exact-order point in a ball
of radius $O(M^{-1/2})$ about zero is $O(M^{-1})$. If the ball scaled
by $D$ misses nonzero lattice points it contributes zero, and otherwise
the number of points is $O(D^2/M)$. A translated ball has the weaker
bound $O(M^{-1}+D^{-2})$ by packing.

## 4. Proof of Theorem 1

All implied constants below may depend on the fixed shape, intervals
and $r$. Put

$$
 L=\left\lceil 8(r+4)m/\log m\right\rceil,\qquad
 a_m=m\log\log m/\log m .
$$

For each matrix $C$ let $W$ be the span of the column types occurring
at least $L$ times and let $j=\dim W$. For sufficiently large $m$ this
span is nonzero. At most $2^r L=O_r(m/\log m)$ columns are outside $W$,
so the number of matrices with this $W$ is at most
$b_W^m\exp(O_r(a_m))$ by the binomial bound. Every fitted $V$ contains
$W$, since each frequent type occurs at a large index.

Choose $j$ independent frequent types. Condition on all other types.
Replacing the sums for these $j$ types by independent Haar inputs makes
an absolute error $O(M^{-r-2})$ in the target probability, uniformly
in the conditioning. Here are details to fix the threshold. Each sum
is a uniform point of exact order $D$ at least $L!$ by coprimality.
For a Lipschitz test function the discrepancy is
$O(\operatorname{Lip}\,\tau(D)/D)$ by Möbius inversion and the
fundamental cell estimate, as in [the uniform estimates](poisson-signs.md#2-uniform-estimates-on-a-torus).
Use upper and lower envelopes of width $M^{-r-3}$ in the torus metric.
Under the replaced law every output marginal is Haar on $T$, so the
total boundary cost is $O_r(M^{-r-3})$. The replacement costs
$O_r(M^{r+3}/\sqrt{L!})$ since $\tau(D)\le2\sqrt D$.
Stirling's bound proves the asserted precision. Summing this error
over matrices with the factor $2^{-r}$ costs $O(M^{-2})$.

After replacement the conditional law is Haar on a translate of $H_W$.
Any translate has target probability $O(M^{-j})$ by projection to $j$
independent rows. All integral relations vanishing on $W$ depend only
on the remaining inputs. A relation $c$ has value
$\sum_i(c\cdot c_i)U_i$, uniform of exact order

$$
 D(c)=\prod_i \frac{N_i}{\gcd(N_i,c\cdot c_i)}
 \tag{7}
$$

where the product is over the individual quotients. Indeed multiplication
reduces a primitive point to a uniform primitive point of the reduced
order by the prime power decomposition, and then the Chinese remainder
theorem applies. If $D(c)>1$, all targets together require this point
to be within $O(M^{-1/2})$ of zero. This saves a factor $O(1/M)$ in
addition to the conditional bound.

We compare each matrix against **all** its fitted terms in (1), temporarily
including also $\rho_V\le1/2$. Give its actual probability value zero if
two rows agree up to sign. Sum absolute errors before applying the weights.
The factor $2^{-r}$ exactly cancels the possible choices of row signs,
because $2t=0$. Fitted spaces of dimension at least $j+2$ contribute
$O(M^{-2}\exp(O_r(a_m)))$ in total by the matrix count.

If $b_W<2^j$, the term for $W$ itself is exact after replacement whenever
$C$ fits $W$ and $W$ is separated. If $W$ forces a pair to agree up to
sign and $C$ fits $W$, the relation on that pair has evaluations $0,\pm2$.
As every $N_i\ge3$, the rows agree up to sign everywhere. Both sides then
omit this term. If $C$ fails to fit $W$, some basis relation in (7)
has order greater than one. The remaining actual and fitted terms cost
at most $O(M^{-1}\rho_W^m\exp(O_r(a_m)))$ in total for this $W$.

Suppose $b_W=2^j$. Projection to $j$ independent coordinates maps the
section bijectively onto the whole $j$-cube. Each other coordinate is
a linear form of constant absolute value one on that cube, hence a
signed coordinate. Indeed squaring and averaging against each product
of two different signs kills every cross coefficient. For $j=r$ the
full space term is exact. Otherwise $W$ forces a repeated signed row.
Valid matrices therefore fail to fit $W$ and the actual probability
is $O(M^{-j-1})$ by (7). There is no summand for $W$ itself.

Let $h$ be the number of large indices with $c_i\notin W$. For any fixed
$\epsilon>0$, if $h\le h_0=\lceil(c_0+\epsilon)m/\log m\rceil$, the
actual and remaining fitted terms, after summation, cost at most

$$
 \frac{O_r(1)}{M}\sum_{h\le h_0}\binom mh (2^r)^h
 \ \le\ M^{-1}\exp((c_0+\epsilon+o(1))a_m).
 \tag{8}
$$

The positions of the small indices were already fixed by the orders.
We treat $h>h_0$ by the number of extra dimensions these columns span
modulo $W$.

**Two or more.** Choose a most frequent type $v$ among the $h$ columns.
Some basis relation for $W+\mathbb Rv$ is nonzero on another of the
large columns. Its small-ball condition costs $O(1/M)$ and ignores
all copies of $v$. A basis relation for $W$ nonzero on $v$, conditional
on the other types, now imposes a translated small-ball condition.
The order contributed by these copies is at least
$\lfloor h/2^r\rfloor!/K_r$, since the product of their gcds in (7)
divides the fixed nonzero evaluation on $v$. The translated bound of
Section 3 saves $\exp(-\Omega_r(m))$ in addition. There is no fitted
space of dimension $j+1$ because it would contain all large columns.
The total error here is $o(M^{-1})$.

**One.** The unique candidate of dimension $j+1$ is the span $V$ of
$W$ and these large columns. If $C$ fails to fit $V$, a basis relation
has nontrivial order supported only at small indices. Its distance from
zero is bounded below uniformly, so there are no hits for large $m$.
If $C$ fits $V$ and $V$ forces a repetition, neither side counts it.
Otherwise (5) applies. The quotient point has order
$D=D(\gamma)\ge (h+1)!/\operatorname{lcm}(1,\ldots,K_r)$
by (7). For this last bound the nonzero
evaluations may differ, but the product of gcds divides the least common
multiple of the integers from $1$ to $K_r$ by coprimality.
Thus $D\ge\sqrt M\exp(\epsilon m/2)$ for large $m$.
Formula (6) and $\sum_{a\mid D}1/a\le1+\log D$ give the fitted term
$M^{-j-1}J_V$ with absolute error $O(M^{-j-1}\exp(-\epsilon m/3))$.
Again the matrix count absorbs the subexponential loss.

This proves (2) since $\epsilon$ was arbitrary. Formula (3) follows
by counting columns independently.

## 5. Proof of Theorem 2

Choose distinct primes $\ell_i>K_r$ with
$\ell_i\asymp i(\log(i+1))^2$, for instance primes of indices
$K_r+i\lceil\log(i+2)\rceil$ by the prime number theorem.
In particular $\prod_i(1+\ell_i^{-1})$ converges. All indices are
large and fitting a space is exactly inclusion of every column in it.

Let $\lambda$ be the length of a shortest nonzero vector of $\Lambda$,
let $R$ bound the radii of all the $A_a$, and choose $A>1+2R/\lambda$.
Set $M_m=2^{m-1}$, $T_m=\sqrt{M_m}/A$ and

$$
 H_m=\sum_{S\subseteq [m]}\min(1,T_m/D_S)=B_m+G_m,
 \qquad G_m=\sum_{D_S>T_m}T_m/D_S .
$$

We first verify

$$
 \log B_m\sim\log H_m\sim c_0 a_m,\qquad
 G_m=o(B_m)\quad\text{on a set of density one}.
 \tag{9}
$$

For the lower bound take all subsets of size
$\lfloor(c_0-\epsilon)m/\log m\rfloor$ with fixed $0<\epsilon<c_0$.
Their products are at most $T_m$ for large $m$ since
$\log\max_{i\le m}\ell_i=(1+o(1))\log m$. For the upper bound
the sizes up to $h_0$ in (8) contribute at most
$\exp((c_0+\epsilon+o(1))a_m)$. Larger sizes contribute at most
$\sum_{h>h_0}\binom mh T_m/(h+1)!$, which tends to zero. Its first
term is exponentially small and the successive ratios are at most
$m/((h+1)(h+2))$. Stirling's estimate and then
$\epsilon\downarrow0$ give both logarithmic equivalents.

Each subset contributing to $G_m$ is either new or its previous
contribution was smaller by a factor $\sqrt2$. All other contributions
are nondecreasing. Thus

$$
 (1-2^{-1/2})G_m\le H_m-H_{m-1}.
$$

Summing after division by $H_m$ gives
$\sum_{m\le n}G_m/H_m=O(1+\log H_n)=O(a_n)$.
For example on $n/2<m\le n$ the proportion with
$G_m/H_m>\sqrt{a_n/n}$ tends to zero. Using dyadic $n$ proves (9).

We now keep the sign of the error in Section 4. Terms of total size
$O(1/M)$ are negligible compared with $B_m/M$. This includes spaces
with $\rho_V\le1/2$ and the case $h=0$ for a proper saturated $W$
(that is, $b_W=2^j$). The case $b_W<2^j$ and the full space as
frequent span are already negligible. For two or more extra dimensions,
use (8) with cutoff $\lfloor c_0m/(2\log m)\rfloor$ instead of $h_0$.
Below it the sum is $o(B_m/M)$ by (9). Above it, the same translated
small-ball argument still gives exponential saving.

It remains to treat a saturated $W$ with one extra direction and
$h\ge1$. Now $V$ is exactly the span of the columns. If $V$ forces
a repetition the list is invalid. Otherwise the rows fall into groups
according to equality up to sign on $W$. Every group has size at most
two. Indeed after orienting a group to agree on $W$, an additional
sign column separates it into at most two classes, and that column
together with $W$ spans $V$.

Suppose there are $k$ pairs and hence $j=r-k$. Each column of
$V\setminus W$ breaks every pair, since otherwise the corresponding
signed equality would persist on $V$. The vector of differences of
the oriented pairs lies on a fixed line and has entries $\pm2$,
so there are at most two choices for that vector. The remaining
$r-2k$ entries are free. For a prescribed set $S$ of $h$ positions
outside $W$, there are therefore at most

$$
 2^{jm} 2^{-(k-1)h}
$$

matrices for fixed $W,V$. The order of the quotient point in (5) is
$D_S$ because every nonzero evaluation is a unit at the corresponding
prime. By (6), the crude small-ball bound and convergence of
$\prod_i(1+\ell_i^{-1})$, the error per matrix against the fitted
$V$ term is

$$
 O\left(M^{-j-1}\min(1,T_m/D_S)\right)
$$

apart from the already summed replacement error. For $k\ge2$ this
totals $o(B_m/M)$ along (9). In fact $\sum_S 2^{-|S|}
\min(1,T_m/D_S)=o(B_m)$, since bounded sizes give only polynomially
many sets and the tail has an arbitrarily small multiplier.
For $k=1$ the part $D_S>T_m$ costs $O(G_m/M)$.

Finally take $k=1$ and $1<D_S\le T_m$. Here $V$ is the full space.
The signed difference of the pair is a point of exact order $D_S$
because all primes are odd. Its distance from zero is at least
$\lambda/D_S>2R/\sqrt M$. The actual probability vanishes, and
the full space contributes $M^{-r}\prod_a|I_a|$.

For each of the $2\binom r2$ possible signed pair equations, both
the allowed columns and the columns breaking the equation have size
$2^{r-1}$. For each $S$ under consideration,
$(|S|+1)!\le T_m$ implies $|S|<L$ and $|S|=o(m)$.
Among the $2^{(r-1)m}$ assignments, a proportion $1-o(1)$ has frequent
span exactly $W$, uniformly in $S$. Indeed no type outside $W$ is
frequent, and among the remaining positions each of the finitely many
types in $W$ has frequency at least $L$ except on an exponentially
small proportion by the binomial bound. There is no double counting
because the frequent span is unique. Multiplying by $2^{-r}$ and
summing over $B_m-1$ nonempty subsets proves (4).

## 6. The first terms and checks

At $r=2,3$ only the full space contributes in (1). At $r=4$ there
are eight additional spaces, the hyperplanes
$\sum_a \varepsilon_a x_a=0$ with $\varepsilon_a\in\{\pm1\}$ modulo
overall sign. To see this, a separated rank-three section must project
to at least three antipodal pairs in the three-cube. It cannot project
to four by the signed-coordinate argument. On the three remaining
pairs, the fourth coordinate is either a signed coordinate or a signed
sum of the three, as one sees by making the omitted pair all equal
and solving on the three single flips. A lower rank would force a
repeated signed row. Each hyperplane has $b_V=6$ and its defining
relation has values $0,\pm2,\pm4$. Thus for $n\ge3$ we have
$|\mathcal C_n(V)|=6$ except for $n=4$, when the value is $8$.

For four copies of $[0,x]$, $J_V=J x^3$ with
$J=1-16/(3\pi^2)$. Indeed at $x=1$ it is the integral of the square
of the overlap area of two disks of radius $1/\sqrt\pi$ as a function
of displacement. Writing $u$ for separation divided by diameter gives

$$
 J=\frac{32}{\pi^2}\int_0^1 u\left(\arccos u-u\sqrt{1-u^2}\right)^2du.
$$

Integration by parts gives $\pi^2/32-1/6$ for the integral. Thus (3)
gives the correction
$(3+1_{\{4\in\{N_i\}\}})Jx^3(3/4)^{m-1}$.
A matrix fitting two such hyperplanes contributes to two terms of (1).
The dimension argument in Section 4 accounts for these intersections.

At six rows the hyperplane $\sum_a x_a=0$ has rank five and twenty
sign columns, giving the additional rate $5/8$. The sign columns span
the hyperplane because their differences include twice every coordinate
difference. For each fixed $r$ one can enumerate the finite list by
taking the spans of independent subsets of the sign cube, retaining
each span once.

[The independent finite checks](check_poisson_signs.py) enumerate
all nonzero cube spans through five rows, count the intersecting
four-row relations, and compare the torsion minima with direct scans.
They also test three individual Gross planes by ternary primitive
shell enumeration. The assertions of Theorems 1 and 2 follow from
the arguments above, independently of those finite calculations.
