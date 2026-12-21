# The remainder after averaging over all torus shapes

Averaging over the modular surface preserves the entire finite list of
corrections in the [fixed-shape expansion](poisson-expansion.md) and
reduces the error to a power of $\log m$ times $2^{-m}$. The main
cancellation occurs when the less frequent sign columns supply one
new direction. Counting **all lifts** of a single primitive torsion
point gives an exact mean even for small orders. Two new directions
require a separate estimate for short parallel lifts.

## 1. Statement

Use $F_m(w)$ and $\mathcal S_m(w)$ of [equation (1)](poisson-expansion.md#1-statement).
Thus $r$ is fixed, $M=2^{m-1}$, the $N_i\ge3$ are pairwise coprime,
and the torus has area one. Given the lattice $\Lambda$, take the
$U_i$ independently and uniformly of exact orders $N_i$. The common
shift $t\in T[2]$ may be chosen conditionally on the lattice,
independently of these inputs. Each sign label is taken modulo global
negation, and its statistic is $\pi M$ times the squared distance of
$t+\sum_i\sigma_i U_i$ from zero. The weights $|w|\le1$ on ordered
$r$-tuples of labels are deterministic and are defined even at repetitions.
Write $\mathbb E_\Lambda$ for the Haar probability average over unit
area lattices.

**Theorem.** Uniformly for $1\le B\le M^{1/16}$ and intervals
$I_a\subset[0,B]$, one has
$$
 \left|\mathbb E_\Lambda F_m(w)-\mathcal S_m(w)\right|
 \ll_r \frac{B^{r+1}}{M}(\log(2m))^{C_r}.                 \tag{H}
$$
Here $C_r$ depends only on $r$. This controls the absolute value
**after** taking the mean. The cancellation below uses weights
independent of shape.

We set $R=\sqrt{B/M}$ and work for sufficiently large $m$ depending
on $r$. Constants implicit in the proof can depend on $r$.

## 2. A mean for primitive lifts

Put $s=\lambda_1(\Lambda)$. For a bounded nonnegative radial function
$f$ of compact support,
$$
 \mathbb E_\Lambda\sum_{v\in\Lambda\setminus\{0\}} f(v)
     =\int_{\mathbb R^2} f(x)\,dx.                      \tag{2}
$$
For completeness use the modular domain with $z=x+iy$ and lattice
$y^{-1/2}(\mathbb Z+z\mathbb Z)$ up to rotation. Its probability
measure is $3\,dx\,dy/(\pi y^2)$. Primitive vectors up to sign
correspond to bottom rows $(c,d)$ in
$\Gamma_\infty\backslash\mathrm{PSL}_2(\mathbb Z)$, with lengths
$|cz+d|/\sqrt y$. Unfolding to the strip of width one and counting
both signs gives
$$
 \frac6\pi\int_0^\infty f(y^{-1/2}e_1)\frac{dy}{y^2}
     =\frac1{\zeta(2)}\int_{\mathbb R^2} f.
$$
Summing over positive integer multiples gives (2). In particular
$\Pr(s<x)\ll x^2$, $\mathbb E_\Lambda s^{-1}\ll1$ and
$\mathbb E_\Lambda(s^{-1}1_{s<C R})\ll_C R$.

If $U$ is uniform of exact order $D>1$, its lifts are obtained by
dividing vectors primitive modulo $D$ by $D$. Möbius inversion
over nonzero vectors in (2) gives
$$
 \mathbb E_{\Lambda,U}\sum_{y\bmod\Lambda=U} f(y/R)
 =\frac{\sum_{a\mid D}\mu(a)(DR/a)^2}{J_2(D)}\int_{\mathbb R^2}f
 =R^2\int_{\mathbb R^2}f,                               \tag{3}
$$
where $J_2(D)=D^2\prod_{p\mid D}(1-p^{-2})\gg D^2$.
At fixed shape a disk of radius $z$ about zero contains
$O(z^2+z/s)$ nonzero lattice vectors. Indeed there are none for
$z<s$, and otherwise a reduced basis with first length $s$ has
rows spaced $1/s$ apart and points spaced $s$ along each row.
It follows that the expected number of lifts with length at most
$C R$ is $O_C(R^2+R/(Ds))$. Its integral over $s<C'R$ is
$$
 O_{C,C'}(R^4+R^2/D).                                   \tag{4}
$$

## 3. The frequent span

Let $\mathcal C=\{\pm1\}^r$. Sum over all sign matrices $C$ with
columns $c_i\in\mathcal C$, divide by $2^r$ and orient each row to
have positive first entry when evaluating $w([C])$. Row negations
preserve distances since $2t=0$. In the actual statistic give zero
contribution to matrices with repeated rows up to sign.

For a sign-spanned space $V$ write $j_V=\dim V$,
$b_V=|V\cap\mathcal C|$ and $L_V=V^\perp\cap\mathbb Z^r$. Say
$C$ fits $V$ if $N_i\mid\gamma\cdot c_i$ for all $i$ and all
$\gamma\in L_V$. The term to subtract for each fitted separated $V$
is $M^{-j_V}J_V$, where $J_V$ uses a basis of the saturated integral
lattice in $V$. In particular $J_V\ll B^{j_V}$. We can include all
separated spaces here. For $b_V\le2^{j_V-1}$ there are
$O_r(b_V^m)$ fitting matrices, since only bounded orders allow a
column outside $V$. This adds $O_r(B^r/M)$ in total.

Let $W$ be spanned by column types occurring at least
$\lceil m/\sqrt{\log m}\rceil$ times, and set $j=\dim W$.
There are at most $b_W^m\exp(o_r(m))$ matrices for each such $W$,
since only $o_r(m)$ entries can lie outside it. Every fitted $V$
contains $W$.

Replace the aggregate inputs of $j$ independent frequent types by
independent Haar points as in [the sign model](poisson-signs.md#3-frequent-column-types).
Here are the uniformity details. Each aggregate has exact order
$D$ equal to the product of its input orders by coprimality and
is uniform at that order. Thus $D\ge\lceil m/\sqrt{\log m}\rceil!$.
The Lipschitz discrepancy is
$\ll (1+\log D)\operatorname{Lip}/(sD)$ by partition into reduced
fundamental cells and Möbius inversion as in
[the cusp estimates](poisson-rates.md#2-controlling-the-cusp).
Sandwich the interval tests in distance coordinates with transition
width $M^{-2r-4}$. The area of each transition band is
$O(M^{-2r-4})$ by using the Voronoi cell. Each output row is Haar
after all replacements, and $\mathbb E_\Lambda s^{-1}\ll1$.
The integrated sandwich error summed over all matrices is
$O_r(M^{-2})$.

After replacement, conditional on the remaining inputs the law is Haar
on a translate of the subtorus $H_W$ associated to $W\cap\mathbb Z^r$.
Any $j$ independent coordinate rows have joint Haar law. Consequently
the required conditional probability is always $O(R^{2j})$.
For any $\gamma\in L_W$, the shift vanishes under $\gamma$ because
$\gamma\cdot\mathbf1$ is even by reduction of a sign column modulo two.
The residual is
$$
 Y_\gamma=\sum_{i:c_i\notin W}(\gamma\cdot c_i)U_i,
 \qquad D_\gamma=\prod_{i:c_i\notin W}
                   \frac{N_i}{\gcd(N_i,\gamma\cdot c_i)}.            \tag{5}
$$
It is uniform of exact order $D_\gamma$ by reduction on primitive
residues and coprimality. All hits require
$\operatorname{dist}(Y_\gamma,0)\ll_\gamma R$.

If $C$ fails to fit $W$, some basis relation in $L_W$ has
$D_\gamma>1$. Equation (3) gives the extra factor $O(R^2)$ after
averaging. If $C$ fits $W$, the translate is $H_W$ itself.
For separated $W$ its Haar contribution is $M^{-j}J_W$ when
$s>C_r'R$. Indeed in small lifts each bounded integral relation
has length $<s$, hence vanishes in the plane. Integral coordinates
on the saturated sublattice then give the indicated integral.
The exceptional shapes cost $O(R^{2j+2})$. A fitted nonseparated
$W$ forces repeated rows up to sign since $N_i\ge3$.
In that case both its term and the actual contribution vanish.

These bounds give error $O(R^{2j+2})$ per matrix, including the
larger fitted spaces. If $b_W<2^j$, the exponential gap absorbs the
factor $\exp(o_r(m))$ on summation. If $j=r$, there are at most
$2^{rm}$ matrices, so (H) again follows for this part.

## 4. One new direction

It remains to treat $j<r$ and $b_W=2^j$. Project onto $j$
independent rows. The whole sign cube occurs, and any other
coordinate is a linear form taking only values $\pm1$ on that cube.
Squaring the linear form shows that all pairwise products of
distinct coefficients vanish, so it is a signed coordinate.
Thus $W$ is nonseparated. Fitted terms of dimension at least $j+2$
cost $O(R^{2j+4})$ per matrix, already acceptable even with
$\exp(o_r(m))$ losses.

Fix the finitely many integral functionals and projections used
below for every possible pair of sign-spanned spaces. Choose $K_r$
to dominate all absolute values of their evaluations and two by two
determinants on the cube. Call $N_i>K_r$ large. There
are only $O_r(1)$ small indices. Put
$$
 S=\{i:c_i\notin W\},\qquad Q=\prod_{i\in S}N_i .
$$
If $S$ contains no large index, there are only $O_r(2^{jm})$
matrices and the preceding per-matrix error suffices. Otherwise
a functional $\gamma\in L_W$ nonzero on every type outside $W$
gives $D_\gamma>1$ and $D_\gamma\asymp_r Q$. Such a functional
exists by avoiding finitely many hyperplanes. The loss in (5)
divides the least common multiple of $1,\ldots,K_r$ by coprimality.
By (4), the part $s<C'_r R$ contributes at most
$$
 O_r(R^{2j+4}+R^{2j+2}/Q)                                \tag{6}
$$
to the actual probability. The same bound covers the omitted part
of any main term of dimension $j+1$.

For later use put $\theta=1/\log(2m)$. For fixed $a,c>0$,
$$
 \prod_i (1+cN_i^{-1+a\theta})\ll_{a,c}(\log(2m))^{C_{a,c}}.         \tag{7}
$$
The terms with $N_i>m^2$ have bounded product since $a\theta\le1/2$
eventually. For the others $N_i^{a\theta}\le e^{2a}$. Choose a
distinct prime divisor of each $N_i$ and use
$\sum_{p\le m^2}1/p\le e\log\zeta(1+1/\log(m^2))\ll\log\log(3m)$.
In particular the sum of $1/Q$ over the matrices in question is
at most $2^{jm}\prod_i(1+2^r/N_i)$, so (6) is acceptable.

Suppose now that $W$ together with the large columns spans a space
$V$ of dimension $j+1$. This is the sole possible fitted space of
that dimension. If $C$ fails to fit $V$, some bounded basis relation
of $L_V$ has residual of order greater than one supported only on
small indices. That order is bounded in terms of $r$, so the residual
has distance at least $s/O_r(1)$ from zero. Hits are impossible
for $s\ge C'_r R$ on taking $C'_r$ sufficiently large. A fitted
nonseparated $V$ forces repetitions. Conversely a separated $V$ here
excludes repetitions because it is spanned by actual columns.

Assume that $C$ fits separated $V$. Extend a saturated basis of $W$
by one column to a saturated basis of $V$, then to an integral basis
of the whole ambient lattice. The new coordinate functional on $V$
gives a quotient point $Y$ of exact order $D\asymp_r Q$, $D>1$.
Indeed it lies in $L_W$, and it is nonzero on every large column
outside $W$. Small indices can cost only a bounded factor.
Conditional on the quotient, the distribution is Haar on its fibre.
For $s\ge C'_rR$ the conditional probability is
$$
 R^{2j}\sum_{y\bmod\Lambda=Y} f(y/R).
$$
Here $f$ is obtained by integrating out the first $j$ variables in
$J_V$ for intervals $I_a/B$, leaving the last variable free.
This is the same small-lift argument as in §3, now in the extended
basis. All lifts satisfying the row conditions are unique in their
classes and the integral coordinates recover their fibre parameters.
The function $f$ is radial, bounded with bounded support, and
$\int f=B^{-j-1}J_V$. Extend this all-lifts expression to every
shape. Equation (3) gives exactly $M^{-j-1}J_V$, while (4) bounds
the part added by (6). This proves (H) for one new direction.

## 5. Two independent new directions

Suppose the large columns span at least two dimensions modulo $W$.
There is no fitted space of dimension $j+1$. Choose two bounded
integral functionals in $L_W$ sending a column $v$ to
$(\alpha_v,\beta_v)$. Require both entries to be nonzero for every
$v\notin W$ in the cube, and require distinct projected directions
for any two types independent modulo $W$. These choices exclude only
finitely many proper algebraic sets and can be fixed for each $W$
before choosing $K_r$.

The two residuals must have lifts $x/Q,y/Q$ of length $O_r(R)$
with $x,y\in\Lambda$ both nonzero. The probability of a prescribed
pair of residues is $O_r(Q^{-2})$. Indeed at each active index the
map $u\mapsto(\alpha_{c_i}u,\beta_{c_i}u)$ has kernel of size
$\gcd(N_i,\alpha_{c_i},\beta_{c_i})^2$ on two-dimensional residues.
The product of these sizes is bounded, while the input count is
$\prod_{i\in S}J_2(N_i)=J_2(Q)$. Each coordinate row of $(x,y)$
in a reduced lattice basis belongs to
$$
 \mathcal L=\{(b,c)\in\mathbb Z^2:
      N_i\mid L_{c_i}(b,c)\ \ (i\in S)\},\qquad
 L_v(b,c)=\beta_v b-\alpha_v c.
$$
By the Chinese remainder theorem $\mathcal L$ has index
$\prod_{i\in S}N_i/\gcd(N_i,\alpha_{c_i},\beta_{c_i})\asymp_r Q$.

**Independent lifts.** For independent $x,y$, the two independent
rows have sup norms at most $T_1\ll QR/s$ and $T_2\ll QRs$
respectively, choosing constants with $T_1\ge T_2$.
There are $O(T_1^2/Q)$ choices for the first row since its box
contains two independent vectors of $\mathcal L$. Indeed their
parallelogram gives covering radius $O(T_1)$, so disjoint Voronoi
cells fit in a fixed dilation of the box. There are
$O(T_2^2/Q+T_2)$ choices for the nonzero second row, using the same
argument or counting on one integral line. Multiplying by $O(Q^{-2})$
bounds the probability by $O(R^4+R^3/s)$. Its integral is $O(R^3)$.
After multiplying by $O(R^{2j})$ and summing over at most
$2^{jm}\exp(o_r(m))$ matrices, this is $O_r(B^{r+1}/M)$.

**Parallel lifts.** Work on $s\ge C'_r R$, having already bounded the
other shapes by (6). Write $x=bw_0,\ y=cw_0$ for a nonzero lattice
vector $w_0$ and coprime signed integers $b,c$. Their height
$H=\max(|b|,|c|)$ satisfies $H\ll_r Q$.
Crucially $N_i\mid L_{c_i}(b,c)$ for every active index. This
follows from the exact equality of the torus residuals after taking
the combination $bY_2-cY_1$, since the inputs have coprime exact
orders. It does not require $w_0$ to be primitive.

For every type $v$ outside $W$, even an unused one, we have
$L_v(b,c)\ne0$. Otherwise $(b,c)$ is the reduced direction of
$(\alpha_v,\beta_v)$. Some active large column projects in a
different direction, yielding $0<|L_{c_i}(b,c)|\le K_r<N_i$,
a contradiction. For each admissible pair $(b,c)$, (2) bounds the
integrated number of choices of $w_0$ by $O_r((QR/H)^2)$. Multiplying
by the residue probability gives $O_r(R^2/H^2)$.

## 6. Summing the parallel contribution

For a fixed $(b,c)$ the number of eligible sign matrices is at most
$$
 O_r(2^{jm} H^{-\theta})
   \prod_{v\in\mathcal C\setminus W}
        \prod_{i:N_i\mid L_v(b,c)}(1+N_i^\theta).             \tag{8}
$$
Indeed insert the majorant $(C_r''Q/H)^\theta\ge1$.
Each inactive column has $2^j$ choices, and each active column has
weight $N_i^\theta$ and must obey its divisibility constraint.
Expanding the product in (8) allows additional choices and bounds
the sum of these weights.

For $T\le H<2T$ the sum of the displayed product over admissible
pairs is $O_r(T^2(\log(2m))^{C_r})$. Apply Hölder with
$h=|\mathcal C\setminus W|$ factors. For each $v$, the absolute
value $n=|L_v(b,c)|$ satisfies $1\le n\ll_r T$ and occurs $O_r(T)$
times. Expanding and counting multiples of products of coprime
orders gives
$$
 \sum_{1\le n\le C_r''' T}
     \prod_{i:N_i\mid n}(1+N_i^\theta)^h
 \le C_r''' T\prod_i\left(1+\frac{(1+N_i^\theta)^h-1}{N_i}\right)
 \ll_r T(\log(2m))^{C_r}
$$
by (7). Finally $\sum_{T=1,2,4,\ldots}T^{-\theta}\ll\log(2m)$.
Combining (8) with $R^2/H^2$ and the conditional hit bound
$O(R^{2j})$ gives $O_r(2^{jm}R^{2j+2}(\log(2m))^{C_r})$,
as required. This proves (H).

## 7. Gross planes

For the [Gross plane population](poisson-planes.md) use the hypotheses
and external input of the [whole-surface comparison](poisson-level.md#5-transferring-comparisons-over-the-whole-surface).
In particular take $m\to\infty$, $k\le p^\eta$, $\eta<1/3$ and
$\eta A<\delta$ with the constants there. Use its independent uniform
choice of reference label for weights that depend on this choice.
The statistic in (H) is bounded by $M^r$ and needs at most $2r$
thresholds. Thus that comparison costs $o(M^{-1})$, and the actual
plane average satisfies (H) with the same finite correction sum for
its orders. This last step uses the moving-level estimate. The
geometric proof of (H) uses only the torsion model.

## 8. The second factorial moment and its sharp logarithmic loss

For $x>0$ fixed, let $N(x)$ count labels with $Z_\sigma\le x$,
and take the expectation over all lattices and inputs. Define
$$
 D_i=N_i/\gcd(2,N_i),\qquad D_S=\prod_{i\in S}D_i,\qquad
 c(D)=\frac{6}{J_2(D)}
 \left(\varphi(D)+D^2\sum_{\substack{n>D\\(n,D)=1}}\frac1{n^2}\right)
 \quad(D>1).
$$
The tail in this formula can also be evaluated by subtracting the
finite sum through $D$ from $\zeta(2)J_2(D)/D^2$.

**Proposition.** Uniformly in the input orders,
$$
 \begin{aligned}
 M\big(x^2-\mathbb E[N(x)(N(x)-1)]\big)
  &=x^2+\left(\frac3{\pi^2}+\frac{16}{\pi^4}\right)x^3\\
  &\quad+\frac{x^2}{\pi^2}\sum_{\varnothing\ne S\subseteq[m]}c(D_S)
    +O_x(M^{-1+o(1)}).                                      \tag{9}
 \end{aligned}
$$
In particular the deficit is
$$
 \frac{12x^2}{\pi^2 M}
   \prod_i\left(1+\frac{\varphi(D_i)}{J_2(D_i)}\right)+O_x(M^{-1}).
                                                                  \tag{10}
$$
Its largest possible order is $(\log m)/M$, achieved by taking
the first $m$ odd primes. The same formulas apply under §7 since
the comparison there saves every fixed power of $M$.

**The pair and its two lifts.** For this section put
$R=\sqrt{x/(\pi M)}$. In a pair of distinct labels, change the
sign of the second row if needed to leave at most half the columns
in disagreement. Let $\mathcal P$ contain one representative $S$
from each complementary pair of nonempty proper subsets of $[m]$,
choosing a smaller set and breaking ties deterministically.
For each $S\in\mathcal P$ there are exactly $M$ ordered pairs.
The aggregate of agreeing columns has order at least
$\lfloor m/2\rfloor!$. Replace it by Haar as in §3 at a cost
smaller than every power of $M^{-1}$ by taking the smoothing
width a sufficiently high power of $M^{-1}$. The two points now
have the law of a uniform point and its translate by an independent
point of exact order $D_S$.

Let $A_\Lambda$ be the projection of the disk of radius $R$.
For a shift $z$ define the overlap
$K(z)=|A_\Lambda\cap(A_\Lambda+z)|$. Its all-lifts version
$\widetilde K(z)$ sums the Euclidean disk overlap over all lifts of
$z$. Equivalently it uses disk multiplicities in place of both
indicators on the torus. Thus $\widetilde K\ge K$, with equality
for $s>2R$. By (3) the mean of $\widetilde K$ for any exact
order $D>1$ is $\pi^2R^4$. Write
$\Delta(D)=\mathbb E_{\Lambda,z}(\widetilde K-K)$.

**The horizontal part.** When $s\le2R$, orient the shortest vector
horizontally. These shapes have measure $(6/\pi)s\,ds$ after
integration over the shear. The row spacing $1/s$ exceeds $2R$.
A horizontal shift has the form $st$ along this row with
$t=u/D$, $1\le u<D$, $(u,D)=1$. Each such shift has probability
$1/J_2(D)$. On a horizontal slice of width
$L=2\sqrt{R^2-y^2}$ the overlap difference vanishes for $s\ge L$.
For $s<L$ the projected slice fills its circle. The difference is
$\sum_{n\in\mathbb Z}(L-s|n+t|)_+-s$. Therefore its integral against
$s\,ds$ from $0$ to $L$ is
$$
 L^3\left(\frac13+\frac16\sum_{n\ne0,-1}\frac1{(n+t)^2}\right).
$$
Indeed the terms $n=0,-1$ give $2L^3/3$ before subtracting the
projected overlap. Since $\int_{-R}^R L^3\,dy=3\pi R^4$, summing
over reduced $u$ and including the shape density gives exactly
$R^4c(D)$. The positive and negative tails each run through
integers coprime to $D$ beyond $D$ in absolute value.

**The other shifts.** For a nonhorizontal shift, the number of
possible lifts of length $\le2R$ across all residues is
$O(D^2R^2)$. Indeed the nonzero vertical row index has absolute
value at most $2RsD$, and there are $O(1+RD/s)=O(RD/s)$ choices
per row. Each overlap is $O(R^2)$, and the shape mass here is
$O(R^2)$. Thus $\Delta(D)=R^4c(D)+O(R^6)$ uniformly.

For $D>M^8$ replace $z$ by a continuous uniform shift in the
average of $K$. Its Lipschitz constant is $O(R)$, since the
symmetric difference of projected disks is bounded by the
symmetric difference before projection. The integrated error is
$O(R(1+\log D)/D)$ by §3, and the all-lifts mean remains unchanged.
The resulting difference is
$$
 \pi^2 R^4-\mathbb E_\Lambda|A_\Lambda|^2
 =\frac{6R^6}{\pi}\int_0^2 a\big(\pi^2-A(a)^2\big)\,da
 =(3\pi+16/\pi)R^6,
$$
where $A(a)=\int_{-1}^1\min(a,2\sqrt{1-y^2})\,dy$ at $a=s/R$.
For the last equality set $a=2\sin(v/2)$, giving
$A(a)=v+\sin v$ and $a\,da=\sin v\,dv$ for $0\le v\le\pi$.

**Summation.** Only $\exp(o(m))$ subsets satisfy $D_S\le M^8$.
Indeed the $D_i$ are distinct integers at least two, so
$D_S\ge(|S|+1)!$ and such subsets have size $o(m)$.
Use the horizontal formula with $O(R^6)$ error for them and the
continuous estimate for the rest. The bound $c(D)\ll1/D$ allows
us to restore the horizontal term for $D>M^8$ and extend its sum
to every nonempty subset, since omitted complements have at least
$m/2$ indices. Hence
$$
 \sum_{S\in\mathcal P}\Delta(D_S)
 =R^4\sum_{\varnothing\ne S\subseteq[m]} c(D_S)
    +M(3\pi+16/\pi)R^6+O_x(M^{-3+o(1)}).
$$
Multiplying by $M$ gives the deficit from the $M(M-1)$ distinct
ordered pairs. The missing diagonal contributes $x^2/M$, proving
(9).

Möbius inversion of the tail gives
$c(D)=12\varphi(D)/J_2(D)+O(\tau(D)/D^2)$, where $\tau$ counts
divisors. Indeed $\sum_{n>u}n^{-2}=u^{-1}+O(u^{-2})$ for $u\ge1$.
The $D_S$ are all distinct and $\sum_D\tau(D)/D^2<\infty$, so
multiplicativity gives (10).

For clarity the product in (10) is $O(\log m)$. Choose one distinct
prime divisor $p$ per $D_i$, use $\varphi(D_i)/J_2(D_i)\le1/p$,
and discard $p>m^2$ at bounded cost. For $z=m^2$ the product
$\prod_{p\le z}(1-p^{-1})^{-1}$ is $O(\log z)$ by comparison
with $\zeta(1+1/\log z)$. The log of their partial Euler product
ratio is $O(\sum_{p\le z}(\log p)/(p\log z))=O(1)$ by dyadic
summation, using $\prod_{n<p\le2n}p\le\binom{2n}{n}\le4^n$.
For the first $m$ odd primes the factors are $1+1/(p+1)$,
whose ratios to $(1-1/p)^{-1}$ have product bounded below by a
positive constant since each ratio is $1-2/(p(p+1))$.
The latter Euler product includes the harmonic sum over odd
integers up to $m$. This proves the asserted sharp order.
