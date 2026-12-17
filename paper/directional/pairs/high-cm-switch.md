# A power-saving obstruction for two divisor tests together

Here is a limitation even if the [test with two unrestricted
factors](high-cm-zero.md#5-a-maximal-type-i₂-consequence) could
be carried over to the actual rounded rows. We use the same
comparison $b_n$, window positions and class modulo four as in
[the quadratic model](strip-balanced-model.md).
This construction concerns other nonnegative sequences.
It preserves no quadratic parametrization.

Put $x=2P$, $L=\log P$. There exist weights $0\le a_n^*\ll b_n$
with no primes, and some $\delta>0$, such that for every fixed
$B\ge0$, writing $w_n^*=a_n^*-b_n$,
$$
 \sum_{m\le x^{.376}}\tau(m)^B
  \max_{\mathcal L}
  \left|\sum_{m\mid n,\ n\in\mathcal L}w_n^*\right|
 \ll_B P^{1-\delta},                                               \tag{1}
$$
$$
 \sum_{a\le x^{.01125}}\tau(a)^B
  \max_{I,J,\mathcal L}
  \left|\sum_{\substack{u\in I,\,v\in J\\auv\in\mathcal L}}
                           w_{auv}^*\right|
 \ll_B P^{1-\delta}.                                               \tag{2}
$$
All maxima are over intervals. The two bounds even allow the
maxima to be taken separately in each row and then summed.
The weights agree with $b_n$ on all triples of primes whose
normalized logarithms are in the [triple region](strip-least.md)
for the cutoff $.3759$. Thus the corresponding signed sum is
$-B_P+o(B_P)$ by the exact identity there. There is also a sparse
version at the end.

The [single-band switch](strip-least-switch.md) leaves a visible
extra mass of divisors in the balanced range. We cancel this by
matching products of two and of three small primes very close
in size, with opposite signs on their full products. The changes
on proper divisors cancel by inclusion-exclusion.

## 1. Prime completions

Use constants
$$
 \xi=.00025,\qquad \rho=P^{-\xi},\qquad
 d=.012,\qquad b_0=.377,\qquad b_1=.497 .
$$
In a row partition $(Z_r+2Y_r,Z_r+4Y_r]$ into equal half-open
cells of length $y\asymp \rho Y_r\asymp P^{.749875-\xi}$.
In a cell $\mathcal C=(Z,Z+y]$ define
$$
 \mathcal T_s=
 \{t\ {\rm prime}:st\in\mathcal C,\quad st\equiv3\bmod4\},
 \qquad \beta_s=\frac{\log s}{L}
$$
for odd $s\le P^{b_1}$. Every such $t$ exceeds $\sqrt{2P}$
for large $P$. We shall use the estimate
$$
         |\mathcal T_s|=(1+o(1))
                \frac y{2s(1-\beta_s)L}.                            \tag{3}
$$
For $s\le P^{.37}$ this holds uniformly. For larger $s$ it holds
apart from a set of $O_A(M L^{-A})$ integers in $s\sim M$,
for any fixed $A>0$. The exceptional set may depend on the cell.
All estimates are uniform over the cells without taking unions
across them.

For the first assertion use [Thorner and Zaman, Theorem 1.1
and Remark 1.2](https://arxiv.org/pdf/2108.10878v2#page=1)
with modulus four. The relevant reduced class is $3s^{-1}$.
The relative excess in the length exponent is positive since
$.749875-\xi-.37>(1-.37)7/12$. The fixed-modulus exceptional
factor tends to one and the logarithms of primes on this interval
are $(1-\beta_s)L+O(1)$.

For the second use
[Matomäki, Radziwiłł, Shao, Tao and Teräväinen, Theorem 1.1(ii),
(1.1) and (1.4)](https://arxiv.org/pdf/2411.05770#page=3)
with the constant nilsequence one. At scale $X=P/M$ and length
$2y/M$ there is a fixed margin above $X^{1/3}$ since
$.749875-\xi-b_1>(1-b_1)/3$, and a fixed power margin below $X$.
The theorem applies on the required fixed multiples of $X$
by dyadic subdivision. It bounds the discrepancy between $\Lambda$
and its rough model on every subprogression by $O_A((y/M)L^{-A})$
except at initial points of measure $O_A(XL^{-A})$.
The rough model on the progression in $(Z/s,(Z+y)/s]$ has
sum $(1+o(1))y/(2s)$ uniformly. Indeed the model removes primes
below $\exp((\log X)^{1/10})$ and divides by their local density.
The odd class already removes two. Apply Bonferroni to the
remaining primes through two successive orders around
$(\log X)^{1/3}$. The count of rounding errors is $X^{o(1)}$.
The elementary symmetric sums in reciprocal primes at these
orders are bounded by $(O(\log\log X))^j/j!$ by Mertens,
more than enough for the normalization. Higher prime powers
contribute $O((1+y/(s\sqrt X))L^2)$, by the spacing of consecutive
powers of each fixed exponent.

If the required progression discrepancy fails, every starting
point in $[Z/s-y/M,Z/s]$ is exceptional, since the enlarged
interval contains the tested one. The multiplicity of these
intervals is $O(1+y/X)\ll y/X$ by the spacing of $Z/s$.
Comparing measures gives $O_A(M L^{-A})$ bad integers, proving
the second assertion of (3).

## 2. Matching the full products

Call $m$ a label of order $k=2,3$ if it is a product of $k$
distinct primes above $P^d$ and $P^{b_0}<m\le P^{b_1}$.
Allow weight up to
$$
            w_m^{\max}=\frac{y}{2L}\frac{c_k}{m},
                    \qquad c_2=.60,\quad c_3=.38.
$$
We need labels for which (3) holds at **every** divisor
$s\mid m$, including $1$ and $m$. We may discard all others
at total capacity cost $o(y/L)$. Indeed the sum of $1/s$
over bad $s$ is $O_A(L^{1-A})$ by Section 1, and even counting
all multiples up to $P$ loses only another $O(L)$.

Partition $(P^{b_0},P^{b_1}]$ into intervals whose logarithmic
lengths $\Delta$ are between $\rho$ and $2\rho$, using natural
logarithms. Before discarding any labels, a bin with left endpoint
$P^\beta$ satisfies
$$
 \sum_{\substack{m\ {\rm in\ bin}\\\text{order }k}}\frac1m
     \ \ge\ (g_k(\beta)-o(1))\frac{\Delta}{L},                     \tag{4}
$$
uniformly, where
$$
 g_2(\beta)=\frac{\log((\beta-d)/d)}{\beta},\qquad
 g_3(\beta)=\frac1{2\beta}
   \int_{\substack{x_1,x_2\ge d\\x_1+x_2\le\beta-d}}
       \frac{dx_1\,dx_2}{x_1x_2}.
$$
To see this, sum over ordered choices for the first $k-1$
primes with exponents $x_i=\log p_i/L>d$,
$\sum x_i\le\beta-d$. For the last prime use the same
Thorner–Zaman theorem with both odd classes. Its lower endpoint
$X$ is at least $P^d$, so $X\Delta\gg X^{1-\xi/d}$ has a
fixed margin above $X^{7/12}$. Its reciprocal sum is
$(1+o(1))\Delta/((\beta-\sum x_i)L)$. Removing any coincident
prime at this step costs $O(P^{-d})=o(\Delta/L)$, and coincidences
among the earlier primes cost $o(1)$ in their reciprocal sums.
Use Mertens on these earlier variables and divide by $k!$.
The resulting integral has the density $1/(k!\prod x_i)$
on the simplex $\sum x_i=\beta$, using the first $k-1$ coordinates.
Symmetrizing via $\beta=\sum x_i$ gives the displayed formulas.
Uniformity follows by bracketing the compact range of $\beta$
on a fixed mesh and then refining the mesh, since all coordinates
are bounded below by $d$.

With $\ell=\log((\beta-d)/d)$ one has
$$
             g_3(\beta)\ge\frac{\ell^2-\pi^2/6}{2\beta}.
$$
Indeed start with the square $[d,\beta-d]^2$. The discarded
corner has integral bounded by
$\int_0^1-\log(1-x)\,dx/x=\pi^2/6$ after scaling by $\beta-d$.
Both $g_2$ and this lower bound decrease over the stated
range, by differentiation using $\ell>3.4$ and
$\beta/(\beta-d)<1.04$. At $\beta=b_1$ we have $\ell>3.69$.
Consequently both $c_k g_k(\beta)>4.4$.

In each bin take the smaller total available weight of the two
orders. Before exclusions their sum of minima is at least
$$
        (4.4(b_1-b_0)-o(1))\,y/(2L)
                     =(.528-o(1))\,y/(2L).
$$
Discarding the bad labels costs $o(y/L)$ also for these minima.
By (3) we can thus assign $0\le w_m\le w_m^{\max}$ to the
remaining labels so that each bin has equal weight of both orders
and each order has total weight exactly $|\mathcal T_1|/2$.
Fractional weights suffice.

## 3. The signed change and positivity

Use the notation $b_n=C_r W_r(n)$ in the allowed class on
this row, so
$$
 C_r=\frac{4P M_r}{\mathcal M Y_r},\qquad
 W_r(n)=W((n-Z_r)/Y_r),\qquad h_{\mathcal C}=\inf_{\mathcal C}W_r .
$$
Here $C_r$ denotes a scalar, distinct from the rounding indicator
$C_r(j)$ of the model. For each retained label $m$ and each
divisor $s\mid m$, change the weight at **each** $st$ for
$t\in\mathcal T_s$ by
$$
         C_r h_{\mathcal C}\,
          (-1)^{\Omega(s)+1}\frac{w_m}{|\mathcal T_s|}.              \tag{5}
$$
At $s=1$ the total decrement is exactly $C_r h_{\mathcal C}$
at every prime. Remove also the remaining prime weight, which
is $O(C_r\rho)$ per prime by smoothness. This last removal
costs $O(P\rho)$ in total since $\sum_r C_rY_r=4P$.
The number $t>\sqrt{2P}$ is unique, so every changed integer
determines $s$ uniquely.

Only $s$ with two prime factors can incur any other negative
change. Put $\theta=\beta_s$. Such an $s$ might itself be a
label of order two, or part of an order-three label. The total
decrement in units of $C_r h_{\mathcal C}$ is bounded, by (3)
and Mertens, by
$$
 (1+o(1))(1-\theta)\left[
  .60\,\mathbf1_{\theta\ge b_0}+
  .38\,\log^+\frac{b_1-\theta}{\max(d,b_0-\theta)}
                         \right] .                                \tag{6}
$$
Take the logarithm contribution to be zero when $b_1-\theta\le d$.
For $\theta<b_0$ the bracket is at most $.38\log 11<1$.
Otherwise the whole expression is at most
$(1+o(1))(.623)(.60+.38\log 10)<1$.
There is therefore enough comparison mass at every integer.
All positive additions are $O(C_r h_{\mathcal C})$ by (3)
and the bounded reciprocal-prime sum on $[P^d,P^{b_1}]$.
Thus the resulting weights are nonnegative and $\ll b_n$.
Every changed composite contains a prime above $\sqrt{2P}$,
so no triple in the specified region changes.

## 4. The two cancellations

For any divisor $e\mid m$,
$$
 \sum_{e\mid s\mid m}(-1)^{\Omega(s)+1}
       =(-1)^{\Omega(m)+1}\mathbf1_{e=m}.                          \tag{7}
$$
Every changed integer is squarefree with at most four prime factors.
Its divisors below $\sqrt{2P}$ are precisely the divisors of $s$,
all at most $P^{.497}$.

For (1) consider any modulus $e\le x^{.376}$. In a full cell
each label contributes zero on multiples of $e$ by (7), since
$e<m$. For a cut cell the total absolute change on these
multiples before the final prime removal is
$O(C_r y/(e L))$. Indeed $\sum_{m:e\mid m} w_m\ll y/(eL)$
by the capacity bound and Mertens, and each label has at most
eight divisors. At most two cells are cut per row and modulus.
Summation with divisor weights, together with the final prime
removal, costs $\ll P\rho L^{O_B(1)}$. This proves (1).

For (2) every term with $a>1$ is unchanged since all prime factors
of every modified integer exceed $P^{.012}$. For $a=1$ count each
ordered factorization with the smaller factor $e\mid s$ first,
then interchange the intervals to count the reverse orientation.
The factors cannot tie. Fix the first orientation.

* A boundary in the product $uv$ costs $O(C_r y/L)$ per cut
  cell by the total label weights and their bounded multiplicities.
* For a fixed $e$, the restriction on the larger factor selects
  $n\in eJ$. The at most two cells cut by $eJ$ cost
  $O(C_r y/(e L))$ as above. Summing over $e\le P^{.497}$
  costs $O(C_r y)$ per row.
* On all other cells the tests on $n$ are constant for that $e$.
  By (7) only $e=m$ survives, with coefficient $-w_m$ for
  order two and $+w_m$ for order three, in units of
  $C_r h_{\mathcal C}$. For a full product cell $\mathcal C$,
  the conditions $m\in I$ and $\mathcal C\subset mJ$ define
  an interval of $m$ (with endpoint conventions immaterial).
  Thus the equal totals of the two orders cancel in every
  complete label bin. At most two bins remain. In each the
  trivial bound $\sum 1/m\ll \rho+P^{-b_0}\ll \rho$ gives cost
  $O(C_r y\rho/L)$.

Summing over cells and rows proves (2) with any fixed
$0<\delta<\xi$ after allowing for logarithms. The same applies to
(1). No estimate for a prime count **inside** the original
quadratic rows was used.

## 5. Sparse version

One can require in addition that all nonzero weights equal
$K=P/\mathcal M$ and the support have size $(1+o(1))\mathcal M$.
The pointwise upper bound by a constant times $b_n$ and exact
equality on the triple region are then replaced by support inside
$\{b_n>0\}$ and a power-saving error in the weighted triple sum.
Use the [independent thinning](strip-least-parity.md#2-matching-the-sparsity-and-the-pointwise-scale)
with probabilities $a_n^*/K$. For (1) and (2) the simultaneous
thinning error for one test with modulus $m$ (respectively outer
factor $a$), within one row, is
$$
 \ll P^{o(1)}
       \left(\sqrt{K C_rY_r/m}+K\right)
$$
with $a$ in place of $m$ for the second test. Indeed the expected
count of retained multiples is $O(C_rY_r/(mK))$ since $m=o(Y_r)$.
The second test groups by integer with multiplicities at most
$\tau(n)=P^{o(1)}$, as in [the weighted version](high-cm-parity.md#4-keeping-the-sparse-weights).
There are polynomially many tests. Add the weighted triple sum
to them, with multiplier bounded by two and modulus one.
Using at most $O(P^{1/8})$ rows and $\sum C_rY_r=4P$, summation
through $m\le x^{.376}$ costs
$$
 \lesssim \sqrt{K P^{1+1/8+.376}}+K P^{1/8+.376}
          \le P^{.9381875+o(1)} ,
$$
where the suppressed factors are $P^{o(1)}$. This suffices for
both estimates. The total mass follows from the test $m=1$,
and the prime weights remain zero after thinning.

## 6. A small incidence check

Take $19\cdot173=3287$ and $11\cdot13\cdot23=3289$. For each
subset of either list, multiply its product $s$ by the first prime
$t$ giving $st\equiv3\bmod4$ in $(150000000,150600000]$.
Assign the sign in (5) with one unit of mass per subset.
The change on primes is $-2$ and the total change is zero.
Among all divisors up to $\sqrt{2\cdot10^8}$ the only nonzero
signed counts on multiples are $-1$ at $3287$ and $+1$ at $3289$.
This illustrates (7) and the need for the final matching step.
It makes no claim about prime supply at the asymptotic scales.

The [standalone check](high-cm-switch-check.py) reproduces that
example and verifies the numerical margins for the main terms
in Sections 2 and 3 by rational bounds. Run the following command
in this directory.

    python -B -O high-cm-switch-check.py
