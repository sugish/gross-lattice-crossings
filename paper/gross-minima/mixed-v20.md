# A mixed moment and an obstruction from permuting columns

We use exactly the parameters, boxes, and triangular cutoff of
[the diagonal reduction](diagonal-v20.md). We give a sufficient
weighted estimate for its signed sum (8). **The unweighted version is
false** near $2/7$, even after dropping all equal fractions, all small
denominators, and every minor represented by more than one block.
A permutation can make two different minors count the same ternary
matrix. This is an obstruction to a proposed second moment of pair
correlations. It gives no counterexample to the Haar law.

## 1. An estimate that would suffice

Write $F_C$ for the contribution of block $C$ to the full counting
function. Split $F_C=L_C+G_C$, where $L_C$ includes zero and all
reduced denominators $d\le Q=U^2H^\tau$. On these functions use the real
inner product
$$
 \langle f,g\rangle = \frac1{8N}\Re\sum_{n\in\mathbb Z}
             w(n-n_0) f(n)\overline{g(n)} .
$$
Equivalently one can use the finite triangular sum in (5), by real
polarization. The argument works with the resulting seminorm.

Sum over **ordered** block pairs with $D\ne D'$, and put
$$
 S_{CC'}=R^2\langle G_C,G_{C'}\rangle,\qquad
 \omega_{CC'}=1+H\,{\bf1}_{\{a,b\}\cap\{a',b'\}\ne\varnothing}.
 \tag{1}
$$
All high-frequency coincidences are absent across different minors by
§5 of the diagonal reduction. Thus $R^{-2}\sum S_{CC'}=\mathcal C_I$.
No assumption on $\gcd(D,D')$ enters this identity. To see the common
factors explicitly, write full grid indices $j\bmod D,j'\bmod D'$,
retaining only fractions whose reduced denominators exceed $Q$. The map
$(j,j')\mapsto jD'-j'D\bmod DD'$ has image the multiples of
$g=\gcd(D,D')$ and kernel size $g$, by Bézout and counting.
For each nonzero centered residue of magnitude below $DD'/(8N)$
there are either zero or $g$ lifts before restriction. Sum all retained
lifts with their original phases before taking the real part in (1).

There are $O(T)$ blocks, and a specified diagonal entry leaves
$O(HU)=O(T/H)$ choices. Thus $\sum\omega_{CC'}\ll T^2$.
Write $x_+=\max(x,0)$ and allow $R^{o(1)}$ in $\lesssim$.
A sufficient condition for every fixed $0<\alpha<2/7$ is
$$
 \sum_{D\ne D'}\frac{(S_{CC'})_+^2}{\omega_{CC'}}
       \lesssim T^2 U ,
 \tag{2}
$$
where the sum is over blocks as above, uniformly in $I$. Indeed, weighted
Cauchy–Schwarz gives
$$
 \frac{(\mathcal C_I)_+}{(Th)^2}
 \lesssim \frac{\sqrt U}{R^2 h^2}
 = (Th)^{-1/2}\asymp R^{-3/2+7\beta/4}.
$$
This suffices for (9) of the diagonal reduction. One may weaken (2)
by first grouping each ordered minor pair, replacing $S$ and $\omega$
by their respective sums and then using one term per group. The same
proof works, and Cauchy–Schwarz within each group proves the implication.
**We do not prove (2).**

## 2. An unweighted lower bound

**Proposition.** Fix $0<\tau<1/3$ and
$$
 \frac{2+3\tau}{5/2+3\tau}<\beta<\frac67.
 \tag{3}
$$
For a fixed box, parity and smooth test specified below, for every
sufficiently large local scale there is a set $\mathcal A$ of pairs
sharing the first diagonal, all of whose minors occur just once in
the box, such that
$$
 |\mathcal A|\ll T^2/H,\qquad
 \sum_{\mathcal A} S_{CC'}\gg R^2 Th,\qquad
 \frac{1}{T^2}\sum_{\mathcal A}(S_{CC'})_+^2
    \gg \frac{1}{R h^2}.
 \tag{4}
$$
In particular the ratio of this last lower bound to $U$ grows as
$R^{-2+5\beta/2}$, a positive power. This also disproves the
unweighted grouped version of (2). Any $\beta>4/5$ below $6/7$ admits
a sufficiently small fixed $\tau$ satisfying (3).

**The box.** Choose a small constant $c>0$. Use the ranges
$$
 0<(a-R)/H<c,\quad 2c<(b-R)/H<3c,\quad c<u/U<2c.
$$
Keep the prescribed even diagonals and odd $u$. Take both coordinates
of $v$ odd and a nonnegative smooth compactly supported $\phi$ equal
to one on $[c,2c]^2$. There are $\asymp T$ primitive blocks by the
elementary content count in §3 of the diagonal reduction.

Discard every block whose $D$ occurs more than once. If $ab=a'b'$,
then $a+b=a'+b'$ because the difference of sums is an integer
$O(H^2/R)=o(1)$ by expanding around $R$. The two intervals distinguish
$a,b$, and positivity distinguishes $u$. For $ab\ne a'b'$ the number
of collisions is $\lesssim H^4$ by factoring $u^2-u'^2$.
This is $o(T)$ since $H^2/U=R^{1-3\beta/2}\to0$.
Write $\mathcal B_a$ for the surviving blocks with first entry $a$.
Take $\mathcal A$ to consist of all ordered distinct pairs within these
groups. Since $\sum_a|\mathcal B_a|\asymp T$ and
$\max_a|\mathcal B_a|\ll T/H$, Cauchy–Schwarz over $O(H)$ groups gives
$|\mathcal A|\asymp T^2/H$.

**Full counts.** Given a pair, write the second block as
$C'=\left(\begin{smallmatrix}a&x\\x&\ell\end{smallmatrix}\right)$.
Each odd $y$ with $c<y/U<2c$ produces the integer $n$ with
$$
 2n=(ab-u^2)\ell-(bx^2-2uxy+ay^2)
    =(a\ell-x^2)b-(\ell u^2-2xuy+ay^2).
$$
The first block receives the vector $(x,y)$ and the second receives
$(u,y)$. They have unit weight. Distinct $y$ give distinct ordered
vector pairs, even if $n$ repeats. Since $R^3/2=\inf I$ and
$n-R^3/2=O(cN)$ with an absolute constant, choose $c$ small enough
that $|n-n_0|\le 2N$ for all large $R$. The sinc-squared weight is
bounded below there. This step concerns the weighted moment over all
integers, with no primality restriction. In particular
$$
 \sum_{\mathcal A}\langle F_C,F_{C'}\rangle
 \gg \frac{T^2}{H}\frac{U}{N}=Th .
 \tag{5}
$$

**Survival after the frequency cutoff.** Put $F_a=\sum_{\mathcal B_a}F_C$,
and similarly for $L_a,G_a$. We claim
$$
 E=\sum_a\|L_a\|^2
 \lesssim (Th)^2/H + T h^2 (Q/U)H^{1+2\tau}
 \ll Th\,R^{-\delta}
 \tag{6}
$$
for some $\delta>0$. For $d\le U$, including zero at $d=1$, distinct
reduced fractions are separated by $1/U^2>\Delta$. Each block has
squared coefficient mass $\lesssim h^2$ at each such divisor by (4)
of the diagonal reduction. For fixed $a$ and $d$, add the coefficients
by Cauchy–Schwarz at a cost of at most $O(T/H)$ blocks. Sum over all
blocks and their divisors, giving the first term. For $U<d\le Q$, a
given fraction can come from $O(1+U^2/d)$ blocks in each group by
uniqueness of the surviving minors. Each block has squared mass
$\lesssim h^2d/U$ at that divisor. After grouping, the spacing cost
is $O(1+Q^2/N)=O(H^{1+2\tau})$. Summing over the blocks and divisors
gives the second term. Split the two ranges by the squared triangle
inequality. Dividing the two terms by $Th$ gives respective powers
$R^{2-5\beta/2}$ and $R^{2-5\beta/2+3\tau(1-\beta)}$, both saving
a power by (3).

For one block the full grid has spacing $1/D>\Delta$, so
$\|G_C\|^2\le\|F_C\|^2$, and the full-grid estimate (4) of the
diagonal reduction including the constant gives
$B_0=\sum_C\|F_C\|^2\lesssim Th$ on the surviving blocks.
Equation (5) gives $\sum_a\|F_a\|^2\ge B_0+c_1Th$ for some $c_1>0$.
Take $e=R^{-\delta/2}$. Young's inequality yields
$$
 \sum_a\|G_a\|^2\ge (1-e)(B_0+c_1Th)-E/e .
$$
Subtracting $\sum_C\|G_C\|^2$ leaves at least $c_1Th/2$ for large $R$.
This proves the signed lower bound of (4). Squaring it and dividing by
$|\mathcal A|$ proves the positive-part bound. On these same pairs the
weight in (1) divides the resulting lower bound by $1+H$, bringing its
ratio to $U$ down to order $1/(Th)$. This removes the contradiction,
without supplying the missing upper bound.

**The power of the weight is necessary for this criterion.** If the
extra weight on a shared diagonal is $H^\kappa$ for a fixed
$0\le\kappa<1$, the ratio forced by (4) is at least a constant times
$$
 R^{-2+5\beta/2-\kappa(1-\beta)}.
$$
The exponent tends to $(1-\kappa)/7>0$ as $\beta$ increases to $6/7$.
For every fixed $\tau<1/3$ admissible here, (3) holds sufficiently
near that endpoint. A negative $\kappa$ gives only a bounded weight.
Thus no smaller fixed power works throughout this range in (2).
This is a necessity for the proposed uniform moment criterion alone.
The signed sum and the colored alternative below remain open.

## 3. Separating boxes

A fixed box in which the range of $|u|/U$ is disjoint from both
$|x|/U$ and $|y|/U$ excludes this construction. Every signed permutation
changing the leading minor moves a different edge to the first pair
of indices. This argument makes no claim about other correlations.

A fixed fine subdivision can leave only strips of width $O(\eta)$ about
$u=\pm x$ and $u=\pm y$ in scaled coordinates. Their volume is $O(\eta)$
on a bounded region. For the prime count, the [first-arrival sieve](first-arrival-v19.md#recovering-the-logarithm)
also bounds their contribution. In the dyadic six-coordinate box there,
replace $x$ by $x\pm u$ (or $y$ by $y\pm u$), an integral change of
determinant one. The shortened side has length $O(\eta U)$, still larger
than $H$ eventually for fixed $\eta$. Thus the same sieve gives
$O(\eta P^2 P^{-7\alpha/2}/\log P)$ matrices of prime half-determinant,
with an absolute implied constant for the fixed ambient box and a
threshold depending on $\eta$. By Markov this controls the proportion
of primes with strip count above any fixed positive multiple of
$p^{1-7\alpha/2}$ by $O(\eta)$ with tolerance-dependent constant.
Letting $\eta$ tend to zero after $P$ would suffice for a density-one
statement if the separated tests were proved. Retaining a power saving
by this subdivision would require quantitative control, for example
with $\eta$ shrinking as a small power and estimates uniform over the
growing family of tests.

## 4. An exact coloring alternative for the count

A finite average removes the permutation in §2 without a strip of
positive width. For each interval $I$ color the finitely many possible
absolute entries by a single map $\chi$ to $\{1,2,3\}$, independently
and uniformly at each integer. Use **the same map for every block**.
Retain a vector in its block precisely when
$$
 (\chi(|u|),\chi(|x|),\chi(|y|))=(1,2,3).
 \tag{7}
$$
A tuple with three distinct absolute entries survives with probability
$1/27$. A tie never survives. No two signed permutations of the same
matrix with different leading edges can both survive, since one absolute
entry would be required to have two different colors.

Denote the restricted count by $F^\chi$ and the portions of the original
count with distinct absolute entries and with ties by $F_*$ and $F_{\rm tie}$,
respectively. Write superscripts on counts for projection onto reduced
denominators, including the constant at $d=1$. Finite linearity gives
$$
 F=F^{\le z}+F_{\rm tie}^{>z}+F_*^{z<d\le Q}
          +27\,\mathbb E_\chi (F^\chi)^{>Q}.
 \tag{8}
$$
Here the first term is the original, smooth, uncolored sum. In particular
we need no low-frequency cancellation theorem for arbitrary colorings.

* A tie leaves $O(U)$ choices of $v$ per block by the three equations
  $x=\pm u$, $y=\pm u$, $y=\pm x$. Each vector admits one residue of
  $n$ modulo $D$, and $N/D\asymp H\to\infty$. Thus
  $N^{-1}\sum_{n\in I}|F_{\rm tie}(n)|\ll Th/U$. Also
  $\|F_{\rm tie}^{\le z}\|_\infty\ll Th z^2/U$ by the number of frequencies and
  the trivial coefficient bound. Both costs save a power, so Markov's
  inequality treats $F_{\rm tie}^{>z}$ outside a power-saving exceptional set.
* The bounds (2)–(4) in the diagonal reduction use only support and the
  supremum of the vector weights. Thus §§4–5 there still bound the
  weighted second moment of $F_*^{z<d\le Q}$. Its equal-frequency
  bound (7) also applies uniformly to $(F^\chi)^{>Q}$.

By Jensen's inequality the squared norm of the last term in (8) is at
most $27^2\mathbb E_\chi\|(F^\chi)^{>Q}\|^2$. Consequently it suffices
for (H1) to prove (9) of the diagonal reduction with $\mathcal C_I$
replaced by
$$
 \mathbb E_\chi\mathcal C_I^\chi
   = R^{-2}\sum_{D\ne D'}\mathbb E_\chi S_{CC'}^\chi ,
 \tag{9}
$$
formed from the colored high frequencies. In particular (2) with
$S$ replaced by $\mathbb E_\chi S^\chi$ would suffice. This route
targets the prime count directly. It need not give an upper bound for
the original uncolored off-diagonal sum.

The average in (9) is explicit. For each pair of vector terms in the
coefficient products, multiply the old product by zero if its color
requirements conflict, and otherwise by $3^{-r}$, where $r$ is the
number of distinct absolute entries among the six. In particular a
generic pair with six distinct entries survives with weight $3^{-6}$.
Coloring alone gives **no automatic cancellation** among the surviving
phases. The signed estimate with these modified coefficients remains
an additional arithmetic problem.

[MixedMoment.lean](../../lean/GrossCrossings/Directional/MixedMoment.lean)
checks the weighted and surplus inequalities, the determinant identity,
the algebra of low-frequency removal, and the exponent comparisons
including the obstruction to smaller shared-diagonal weights.
[ColoredMoment.lean](../../lean/GrossCrossings/Directional/ColoredMoment.lean)
checks the exact coloring probabilities, the complex mean identity and
the Jensen factor 729. The box count, Fourier estimates and limiting
arguments are on paper.
