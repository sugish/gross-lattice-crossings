# The contribution of signed permutations across moving radii

The signed sum in [the distinct-minor reduction, (8)](diagonal-v20.md#6-what-remains)
contains pairs obtained by choosing two different principal blocks
of a single ternary matrix. The [permutation extraction (Harm4)](harmonics-v22.md#3-extracting-the-permutation-contribution)
isolates them before summing the other correlations. We evaluate their
coefficient, including the two primitive conditions, all parity restrictions
and the local center. We then average the result over the changing boxes
in (9). This leaves the contribution of *other* ordered pairs open.

## 1. Local formula

Use $1/2<\beta=3\alpha\le6/7$, a fixed bounded box $\Omega$, a fixed
real smooth compactly supported test $\phi$ and a parity
$\epsilon=(\epsilon_1,\epsilon_2)$. For an interval $I$ put
$$
 t=\inf I,\quad R=(2t)^{1/3},\quad h=t^{-\alpha},\quad
 H=Rh,\quad U=R\sqrt h,\quad N=RU^2,\quad T=H^2U,\quad
 z_I=(n_0-t)/N.
$$
The integer $n_0$ is a nearest integer to the midpoint of $I$.
Write
$$
 M=\begin{pmatrix}a&u&x\\u&b&y\\x&y&\ell\end{pmatrix},\qquad
 Z=(A,B,L,s,v,w)=
 ((a-R)/H,(b-R)/H,(\ell-R)/H,u/U,x/U,y/U).
$$
Its diagonals are even and its edge parities, indexed by $12,13,23$,
are $(1,\epsilon_1,\epsilon_2)$. Set
$$
 f(Z)=1_\Omega(A,B,s)\phi(v,w),\qquad
 q(Z)=\tfrac12(A+B+L-s^2-v^2-w^2).
$$
A signed permutation acts on $Z$ by permuting the diagonal entries and
permuting and signing the edges, as in $M\mapsto S M S^t$.
Let $\mathcal S_\epsilon$ consist of the signed permutations modulo
$\{\pm I_3\}$ that preserve the edge parity pattern and move the third
vertex. In the parity order $(0,0),(1,0),(0,1),(1,1)$ their counts
are $0,4,4,16$. Indeed an allowed ordinary permutation has four
sign lifts. For two odd edges only the transposition of the ends of
the even edge moves the third vertex while preserving the pattern.

With $\operatorname{sinc}(x)=\sin(\pi x)/(\pi x)$ extended at zero, put
$$
 \begin{aligned}
 \mathfrak d&=\prod_{p\ {\rm odd\ prime}}(1-2p^{-3}+p^{-5}),\\
 \mathcal K(z)&=\frac{\mathfrak d}{512}\!
 \sum_{S\in\mathcal S_\epsilon}
 \int_{\mathbb R^6} f(Z)f(SZ)
 \operatorname{sinc}^2\!\left(\frac{q(Z)-z}{8}\right)\,dZ .
 \end{aligned} \tag{R1}
$$
The product of tests has compact support because the partner block
contains the original third vertex. In particular $\mathcal K$ is
smooth in $z$.

**Proposition.** Let $\mathcal P_I$ denote the signed high-frequency
contribution in (Harm4), counting each ordered pair of block and
vector labels once, with distinct leading minors. For some $\delta>0$,
uniformly for the prescribed intervals,
$$
 \mathcal P_I=Th\big(\mathcal K(z_I)+O(R^{-\delta})\big). \tag{R2}
$$
For a nonnegative test the coefficient is positive whenever any product
$f(Z)f(SZ)$ is positive on a set of positive volume. The zeros of the
sinc factor are a countable union of null sets since $q$ is affine in
$L$ with nonzero slope. For parity $(0,0)$ the contribution is empty.

## 2. Counting the ordered pairs

By (Harm4) it suffices to sum the weight
$$
 \frac1{8N}\,f(Z)f(SZ)\,
 \operatorname{sinc}^2\!\left(\frac{\det M/2-n_0}{8N}\right)
$$
with the original and transformed leading blocks both primitive,
up to a power-saving error on the $Th$ scale. To see why the sum over
$S$ has the right multiplicity, the completion of any fixed tuple
of block and vector labels fixes $\det M/2$ modulo each minor.
For distinct minors $D,E$ the common period is
$\operatorname{lcm}(D,E)\gg R^4/U^2\gg N R^{2\beta-1}$
because $(D,E)\le|D-E|\ll U^2$. All completions have
$\det M/2=t+O(N)$, so the two last entries are unique for large $R$.
Away from repeated diagonal entries and zero edges, the stabilizer
of $M$ is exactly $\{\pm I_3\}$. The excluded matrices cost
$O(H^3U^3/H)$ before division by $8N$, by fixing either one
diagonal or one edge. The restriction $D\ne E$ may also be dropped
in this sum at the same cost. With one diagonal shared, equality fixes
the third diagonal once the other five entries are fixed. This step
extends only the spatial sum, never the frequency pairs in (8).

On the bounded region in (R1) direct expansion gives
$$
 (\det M/2-t)/N=q(Z)+O(\sqrt h).
$$
The cubic edge product costs $O(U^3/N)=O(\sqrt h)$ and all remaining
errors are $O(h)$. Replacing the argument accordingly costs
$O(Th\sqrt h)$.

## 3. Two blocks sharing one entry

For clarity name the shared diagonal $a$. The gcd conditions then read
$(a,b,u)=(a,\ell,x)=1$ after relabeling the other coordinates, with
both $u,x$ odd. The odd local factor follows from inclusion-exclusion
on two triples sharing one coordinate. This special case also agrees
with the hypergraph density of
[Sittinger and Chen, Theorem 1.5](https://arxiv.org/pdf/2106.14061#page=2)
over $\mathbb Z$ for the two three-element edges and ordinary
coprimality. Here we require a uniform estimate on translated boxes
of unequal side lengths with fixed parities, which we prove directly.

Fix even $a$ and put
$$
 d(a)=\sum_{\substack{r\mid a\\r\ {\rm odd}}}\frac{\mu(r)}{r^2}.
$$
In the normalized sum over the pair $(b,u)$ the density is $d(a)/4$
with error $O_\varepsilon(R^\varepsilon/H)$. Indeed for odd $r\mid a$
the required multiples of $r$ have spacings $2r$ in both variables.
On subintervals of the box, after division by $HU$, rounding both
counts contributes
$O(1/(Hr)+1/(Ur)+1/(HU))$. Sum over the divisors of $a$.
The pair $(\ell,x)$ gives an independent factor $d(a)/4$, and the
remaining edge gives $1/2$ with error $O(1/U)$. These estimates hold
for the weighted integral as well by partial summation in each variable.
The box intersections are rectangular and the smooth factors have
uniformly bounded mixed derivatives.

Finally $d(a)^2=\sum_{r\mid a}g(r)$, where $g$ is multiplicative,
supported on odd squarefree integers, and
$g(p)=-2/p^2+1/p^4$ at odd primes. Since $\sum |g(r)|<\infty$,
the even $a$ average on the normalized scale has density
$\frac12\sum_r g(r)/r=\mathfrak d/2$ with error $O(1/H)$ by the same
rounding argument. This proves the density $\mathfrak d/64$ on the
six coordinates. The additional factor $1/8$ in (R1) is from the
Fourier kernel since $H^3U^3/N=Th$. This proves (R2).

## 4. The scale of the aggregate in (9)

For every admissible subdivision the contribution to (9) is
$O(P^{7\alpha/2})$, since $N/(Th)=t^{5\alpha/2}$ and there are
$O(P^\alpha)$ intervals. For a concrete asymptotic take
$m=\lceil P^\alpha/\rho\rceil$ equal intervals in $(P,2P]$ with
$0<\rho<1$ fixed. Then for some $\delta'>0$,
$$
 \sum_I\frac{N_I}{(T_I h_I)^2}\mathcal P_I
 =P^{7\alpha/2}
 \left\{\frac1\rho\int_1^2 r^{5\alpha/2}
   \mathcal K\left(\frac{\rho}{4}r^{\alpha-1}\right)\,dr
 + O(P^{-\delta'})\right\}. \tag{R3}
$$
Indeed $t=Pr$ at the left endpoints, $N=2t^{1-\alpha}$ and
$z_I=\rho r^{\alpha-1}/4+O(P^{-\alpha})$. Apply (R2) and a Riemann sum.

Thus this part saves a power in (9) for $\alpha<2/7$ even after
taking its absolute value interval by interval. It can have order $P$
at equality. A positive coefficient does not bound the sign of the
remaining terms.

## 5. Small boxes at the endpoint

For the [positive box of (Harm3)](harmonics-v22.md#1-the-endpoint-statement),
write $\mathcal K_c$ for (R1) with $\phi(z)=\phi_*(z/c)$.
As $c$ tends to zero, uniformly for bounded $z$,
$$
 \begin{aligned}
 \mathcal K_c(z)
 &=\frac{\mathfrak d}{512}\,c^6\operatorname{sinc}^2(z/8)
 \int_{\mathbb R}\left[
   \left(\int_1^2\phi_*(s,t)\,ds\right)^2+
   \left(\int_1^2\phi_*(t,s)\,ds\right)^2
 \right]dt+O_{\phi_*}(c^7).
 \end{aligned}
$$
Indeed all three edges must stay positive, so just one sign choice
survives modulo global reversal. The two separated diagonal intervals
allow precisely the swaps $23$ and $13$. Each gives diagonal volume
$c^3$, and $q(Z)=O(c)$ throughout. Rescale the three edges by $c$.
In the first swap the free edge is $23$, while in the second it is
$13$. Integrating the other two edges gives the two squares displayed
above. The outer integral is at least two. This calculation expands
the coefficient after taking the large-radius limit at fixed $c$.
It gives no uniformity as $c$ shrinks with $R$.

## 6. Other congruence transformations on the local boxes

Consider a list of $K$ real matrices $S$ with $|\det S|=1$, none a
signed permutation. The list can vary with $I$. Mark the remaining
ordered vector tuples admitting completions $M'=SMS^t$ for some
listed matrix, with **both** last diagonals even and $R+O(H)$.
Use fixed implied constants, require distinct leading minors and
count each tuple just once. Any subset of the marked tuples is allowed.

**Proposition.** Their contribution to (8) has absolute value
$\ll K Th\sqrt h$. For $4/7\le\beta\le6/7$ let $Z_b^S$ denote the part
of the [gap array](gap-covariance-v21.md#1-one-condition)
from the whole marked set, with $b=(D,E,d,e)$ and $a_b=(d,e)$.
For every positive shift length $J$,
$$
 \frac1J\sum_b\sum_{r=1}^{J-1}\sum_g
     |Z_b^S(g+r) Z_b^S(g)|
 \lesssim K^2 R^{5-11\beta/2}. \tag{R4}
$$
In particular if $K\le R^{1/14-\lambda}$ for fixed
$0<\lambda<1/14$, even the absolute shift sum saves a power against
$R^{9-10\beta}$ throughout this range. For the $J$ in (G) deleting
these tuples preserves the existence of a power saving in (G) for
the [residual after signed permutations](harmonics-v22.md#4-what-a-residual-estimate-would-have-to-bound).
We do not assert that the other tuples satisfy that estimate.

**Counting tuples.** Fix a listed matrix. Among the $O(H^3 U^3)$
possible source matrices, at most $O(H^4 U^2)$ qualify. Indeed if a
row of $S$ has two nonzero entries, fix all source entries except the
edge joining their indices. That edge maps injectively to the corresponding
target diagonal, an integer with only $O(H)$ possible values. This
argument is uniform even for arbitrarily small nonzero slopes.
Otherwise $S$ is monomial. The absolute row scales are $1+O(h)$ by
the two sets of diagonal bounds and have product one. Some pair has
product $c\ne1$. The associated source edge $x$ has target edge
$\pm cx$, so $(c-1)x$ is integral and has size $O(hU)$. It determines
$x$ and gives $O(1+hU)\ll H$ choices. This proves the count.
The per-tuple bound in the
[proof of (Harm4)](harmonics-v22.md#3-extracting-the-permutation-contribution)
is $O(1/N)$ here as well because the two ternary determinants agree
and the completion is local. Thus $K H^4U^2/N=K Th\sqrt h$ suffices.

For each pair of blocks let $n_{CC'}$ count marked vector pairs.
We claim
$$
 \sum_{C,C'} n_{CC'}^2\ll K^2 H^4 U^3 . \tag{R5}
$$
By the triangle inequality in the second norm it suffices to prove this
for one transformation. Write its first two rows as $[A\ p]$ with $p$
a column. If $p\ne0$, fixing $C,C'$ prescribes
$$
 C'-ACA^t= yp^t+py^t,\qquad y=Av+\ell p/2.
$$
This fixes $y$ since the displayed linear map is injective. The matrix
$[A\ p/2]$ has rank two, so $(v,\ell)$ is on a line, giving $O(U)$
possibilities. Multiplying by the preceding count proves (R5).

If $p=0$ then $C'=ACA^t$ is fixed by $C$. With $c=S_{33}$ the map
to the partner vector is $v'=cAv+b_C$ for a constant $b_C$.
Now $|\det(cA)|=1/|\det A|=\sqrt{D/E}=1+O(h)$ differs from one.
The subgroup of $v\in\mathbb Z^2$ with $cAv$ integral, if of rank
two, has covolume $\gg 1/h$. Indeed multiplication by $|\det(cA)|$
takes its integer covolume to a different positive integer.
All allowable $v$ lie in a translate of this subgroup. Slicing parallel
to a shortest vector gives $O(1+U+hU^2)$ points in the box, including
the lower ranks. Thus this case costs
$O(T(U+H^2)^2)\ll H^4 U^3$ in (R5), using $H\le U$.

**Shift estimate.** We have $m_D\lesssim H$ uniformly. Indeed fix
$s=(a+b)/2$ in $O(H)$ ways. The identity
$((a-b)/2)^2+u^2=s^2-D>0$ gives a divisor bound for the remaining
choices. As in [the gap estimate](gap-covariance-v21.md#2-two-unconditional-bounds)
put $X=R/h$. The fibre bound gives
$$
 |Z_b^S(g)|\ll
 \frac{a_b^{3/4}}{R^2 m_E}\sum_{\det C=D,\ \det C'=E}n_{CC'} .
$$
There are $O(X/a_b)$ nonzero gaps. Two of them can differ only
by a multiple of $a_b$, so each first gap has at most $J/a_b$
positive shifts below $J$. By Cauchy inside each pair of minors,
the left side of (R4) is at most
$$
 \ll \frac X{R^4}\sum_b
 \frac{m_D}{m_E\sqrt{a_b}}
 \sum_{\det C=D,\ \det C'=E}n_{CC'}^2
 \lesssim \frac X{R^4} H K^2 H^4 U^3 .
$$
The choices of $d,e$ cost only a divisor factor. This proves (R4)
since $X H^5 U^3/R^4=R^{5-11\beta/2}$ up to constant factors.

For the zero shift divided by $J$, replace $1/\sqrt{a_b}$ inside
the sum by $\sqrt{a_b}/J\ll U/J$, since $a_b\le|D-E|\ll U^2$.
With $J\ge X/H^2$ this costs
$\lesssim K^2 X H^5 U^4/(JR^4)\ll K^2 R^{7-9\beta}$ up to subpowers.
The differences from the target exponent, before $K^2$, are
$4-9\beta/2\ge1/7$ and $2-\beta$, respectively.
The normalized squared norm of the length-$J$ moving averages is
the zero shift divided by $J$ plus twice the real weighted shift sum
divided by $J$, by the [moving sum identity](gap-covariance-v21.md#3-subtracting-the-shift-diagonal).
For the original residual its zero shift already saves a power by
(Harm5) and the gap diagonal bound. Therefore the triangle inequality
for these moving averages proves the deletion assertion in both
directions. This argument puts no restriction on how the listed maps
approach permutations. It gives no control on a separate map chosen
for each pair from an unbounded family.
