# A signed main term for comparisons across unshifted rows

Use the [unshifted matrices](high-delay-rectangles.md) $A_r,B_r$ before
normalization. Keep the unit condition on $A_r$ and no such condition
on $B_r$. The row set, masses and smooth windows are those of
[the quadratic model](strip-balanced-model.md). Write $L=\log P$,
$R=P^{1/8}$, $T=P^{.250125}$ and $K=\#\mathcal R\gg R/L^{A_0}$.
Thus $Z_r\asymp P$, $Y_r\asymp P/T$ and $M_r\asymp\mathcal M/K$.

Let $UV=P$ with $P^{.3754}\ll U,V\ll P^{.6246}$, in either order.
We share the variable $v$ and put the coefficients on $u\asymp U$.
Let $\alpha$ be one of the two indicator functions of
[a fixed rough rectangle](strip-least-boxes.md#1-the-rectangles)
restricted to an interval in $[cU,CU]$, for fixed $0<c<C$.
We allow fixed real linear combinations, including their signs.
The individual endpoints can vary with $P$.
Set
$$
 D_v=\sum_{r,u}\alpha(u) A_r(u,v),\qquad
 E_v=\sum_{s,u'}\alpha(u') B_s(u',v),\qquad
 \langle D,E\rangle=\frac V{\mathcal M^2}\sum_v D_v E_v .
$$
Write $\|D\|^2=\langle D,D\rangle$. No translations or multipliers
are applied.

## 1. The mixed term

Replace the prime factors in $\alpha$ by their continuous densities
as in Section 2, without imposing any congruence, and call the
resulting density $\rho(x)$. Define
$$
 C_v=\mathbf1_{v\ {\rm odd}}\,\frac2v\sum_s M_s\rho(Z_s/v),\qquad
 F_r(u)=\frac{2u}{Z_r}\sum_s M_s\rho(Z_s u/Z_r).
$$
The factors of two use the restriction $uv\equiv3\bmod4$.
Uniformly for every fixed $A>0$,
$$
 \|E-C\|\ll_A L^{-A},\qquad
 \|E\|+\|C\|\ll L^{-1}.                                      \tag{1}
$$
In particular, writing $G_r=A_r-B_r$,
$$
 \begin{aligned}
 \langle D,E\rangle-\|E\|^2
   &=\mathcal L+O_A\big((1+\|D-E\|)L^{-A}\big),\\
 \mathcal L&=\frac V{\mathcal M^2}
      \sum_{r,u}\alpha(u)F_r(u)\sum_vG_r(u,v).
 \end{aligned}                                                \tag{2}
$$
Thus the mixed term reduces to a **single divisor sum** with a
signed coefficient determined in advance. The congruence in the
second row has disappeared. Equivalently
$$
 \|D-E\|^2=\|D\|^2-\|C\|^2-2\mathcal L
                +O_A\big((1+\|D-E\|)L^{-A}\big).                 \tag{3}
$$
The left side is smaller than every negative power of $L$ if and
only if $\|D\|^2-\|C\|^2-2\mathcal L$ has such an upper bound.
For the reverse implication absorb the linear error by
$xy\le x^2/2+y^2/2$. The assertion about the mixed difference
in (2) also holds on restricting both terms on the left and the
sum inside $F_r$ to $s\ne r$.

For $u\le(2P)^{.376}$, $\mathcal L$ saves a fixed power, and so
does the left side of (2) by Section 5. In the remaining range we
have not bounded the first marginal $\mathcal L$ or the actual
second moment $\|D\|^2$ to the precision required for (3).
This is a reduction for the original problem.

## 2. The continuous density

The number of prime factors is bounded in terms of the fixed
roughness cutoff $P^\epsilon$. Split by this number $k\ge1$.
On squarefree integers write a product of $k$ primes as an
ordered tuple with weight $1/k!$. A least prime in $(a,b]$ is
specified by subtracting the all-factors-$>b$ case from the
all-factors-$>a$ case. Squarefreeness and the sign of the Möbius
function then impose only the exclusion of repetitions and a
choice of $k$. Thus each density is a fixed linear combination
of pushforwards under $x=\prod_{i=1}^k y_i$ of
$$
 \mathbf1_{\prod y_i\in I}\prod_i
       \mathbf1_{y_i\in I_i}\frac{dy_i}{\log y_i},
$$
including the coefficients $1/k!$. Here $I\subset[cU,CU]$,
$I_i\subset[P^\epsilon,CU]$, with $(a,b]$ conventions at
the endpoints. We use the pointwise representative obtained
by integrating out $y_k$. The formula with $z=\prod_{i<k}y_i$ has
factor $\mathbf1_{x\in I}\mathbf1_{x/z\in I_k}/(z\log(x/z))$,
interpreted as zero off the indicated set. Its supremum and total
variation are $O(1/(zL))$. Integrating over the other variables
gives
$$
                 \|\rho\|_\infty+\operatorname{Var}\rho\ll L^{-1},   \tag{4}
$$
since $\int_{P^\epsilon}^{CU}dy/(y\log y)=O_\epsilon(1)$.

For $a=1,3$ let
$$
 J_a(t)=\frac1U\left(
     \sum_{u\equiv a\bmod4}\alpha(u)(u/U)^{it}
             -\frac12\int_0^\infty \rho(x)(x/U)^{it}dx\right).
$$
We need, for every fixed $B>0$,
$$
 \sup_{|t|\le P^{.26}}|J_a(t)|\ll_B L^{-B},\qquad
 \int_{|t|\le P^{.26}}|J_a(t)|^2dt\ll L.                        \tag{5}
$$
For the first estimate the repeated-prime cases cost
$O(P^{-\epsilon})$ after division by $U$, by the union bound on
multiples of squares and bounded tuple multiplicities. Detect the
product class using the two characters modulo four. Subdivide the
factors into dyadic ranges of lengths $M_i\gg P^\epsilon$ and
$\prod M_i\asymp U$, then change one prime at a time into its
integral in the principal character term. All other variables
fixed, the product cutoff gives an interval. On each subinterval
of $[M_i,2M_i]$ the twisted prime sum differs from the integral
by $O_B(M_i L^{-B})$, with zero integral in the nonprincipal term.
Indeed the [Perron estimate](strip-regular.md#2-prime-tuples-in-boxes)
and [its character version](strip-classes-b.md) apply unchanged
at $|t|\le P^{.26}$ with contour height $P^3$ and the same
Vinogradov–Korobov zero-free region through height $2P^3$.
Retain the pole term $x^{1+it}/(1+it)$ for the principal character
and use partial summation to remove $\log p$. The gain at the
left edge of the contour uses $\log M_i\gg_\epsilon L$.
The $O_\epsilon(L^k)$ subdivisions are harmless. The second
estimate follows by expanding the discrete square, using
$|\log(u/u')|^{-1}\ll U/|u-u'|$ off the diagonal and $P^{.26}<U$,
and by Plancherel for the continuous term.

## 3. Large Mellin values of the row centres

Write
$$
 S(t)=\mathcal M^{-1}\sum_s M_s e^{-it\log(Z_s/P)}w_s(t),
 \qquad
 w_s(t)=\int W(y)e^{-it\log(1+yY_s/Z_s)}dy .
$$
Then $|w_s(t)|\ll_j(1+|t|/T)^{-j}$ for each $j$ by integration
by parts. We show that for each fixed $B>0$ the set
$$
       \{t: |t|\le TL^{B+1},\quad |S(t)|\ge L^{-B}\}
$$
has measure $O_B(L^{O_B(1)})$. Only the density of the chosen
rows in the ambient integer interval is needed.

Extend $Z_s,Y_s$ to all real $s$ in the fixed interval
$[c_0R,C_0R]$ containing the row indices, with $c_0>0$.
In the indicated frequency range the function $w_s(t)$ has
supremum $O(1)$ and variation $O(L^{B+1})$ in $s$, by differentiation.
For $\psi(s)=\log(Z_s/P)$ one has $\psi'''(s)=16/s^3+O(R^{-5})$.
On every subinterval the third derivative bound gives
$$
 \frac1R\left|\sum_s e^{i\tau\psi(s)}\right|
   \ll |\tau|^{1/6}R^{-1/2}+|\tau|^{-1/6}
    \qquad(1\le|\tau|\le 2TL^{B+1}).
$$
Indeed use van der Corput differencing with
$J\asymp R|\tau|^{-1/3}$ and the second derivative estimate
$O(R\sqrt{h|\tau|/R^3}+1/\sqrt{h|\tau|/R^3})$ on shift
$1\le h\le J$. The interval can be shortened using zero extension.

Let $\phi_t$ be the vector with entries
$R^{-1/2}e^{-it\psi(s)}w_s(t)$ over **all** integers in that
interval. Its squared norm is bounded. For $|t-t'|\ge L^D$,
partial summation gives
$|\langle\phi_t,\phi_{t'}\rangle|\ll L^{-2B-A_0-2}$
on taking $D$ sufficiently large, since $T=R^{2.001}$.
The row vector with entries $\sqrt R M_s/\mathcal M$ on selected
rows and zero elsewhere has squared norm $O(R/K)=O(L^{A_0})$.
Thus for any $L^D$-separated set of $m$ large values the Gram
row-sum bound gives
$$
 m L^{-2B}\ll L^{A_0}(1+m L^{-2B-A_0-2}).
$$
This gives $m\ll L^{2B+A_0}$ and proves the measure estimate.

## 4. From the transform to the signed comparison

For each odd residue of $v$ choose $a$ such that $av\equiv3\bmod4$.
Extend $E_v$ smoothly to positive real $v$ using that choice of
$a$ in the sum over $u$. Replace this discrete sum by its integral
with density $\rho/2$, giving
$$
 E_v^*=\frac2v\sum_s M_s\int W(y)\rho((Z_s+yY_s)/v)\,dy.
$$
Under the Fourier transform $\int f(z)e^{-itz}dz$ in
$z=\log(v/V)$, the transform of $(v/\mathcal M)(E_v-E_v^*)$
is exactly $4 S(t)J_a^*(t)$, where $J_a^*$ denotes $J_a$ with
both discrete and continuous weights multiplied by $U/u$ and
$U/x$, respectively. This follows by changing $v$ to
$y=(uv-Z_s)/Y_s$. Estimate (5) still holds by partial summation.
On the large-value set use its measure and the first bound of
(5) with a sufficiently large exponent. Off that set use
$|S(t)|\ll L^{-B}$ and the second bound of (5) up to $P^{.26}$.
The remaining tail is negligible by rapid decay and the trivial
bound on $J_a^*$. Plancherel gives any logarithmic saving in the
mean square of the normalized difference. This transfers to
the discrete sum on $v\asymp V$ since both normalized functions
are bounded with $z$-derivative $O(T)$ by counting the
$O(1+U/T)$ integers in each window or integrating the smooth
kernel. Thus the normalized Riemann sum costs $O(T/V)$.

For fixed $v$, the intervals around $Z_s/v$ with widths
$O(Y_s/v)$ are disjoint since the centres have spacing
$\gg P^{.875}$. By (4) their total oscillation of $\rho$ is
$O(1/L)$. Consequently $|E_v^*-C_v|\ll\mathcal M/(VKL)$.
Together with (4) this proves (1).

Replace $E$ by $C$ in $\langle D-E,E\rangle$ using Cauchy
and (1). On the support of $G_r(u,v)$ one has $v$ odd and
$v=(Z_r/u)(1+O(1/T))$. In $C_v$ replace $1/v$ by $u/Z_r$
and $Z_s/v$ by $Z_s u/Z_r$. Again the intervals swept out
by the arguments as $s$ varies are disjoint, so the total change
in $C_v$ is $O((\mathcal M/V)(K^{-1}+T^{-1})/L)$. The summed
absolute mass of $G_r$ over all rows and both variables is
$\ll \mathcal M P^{o(1)}$ by divisor counting. This proves (2).
For the same-row terms separately, the comparison column of
one row has supremum $O(M_r/V)$ by the length of its window in
$u'$. The corresponding part of $F_r$ has the same bound.
Both diagonal costs in (2) are therefore $O(K^{-1}P^{o(1)})$,
as claimed. Expanding the square now proves (3).

## 5. Individual row pairs up to the divisor level

For this last assertion the coefficients may be arbitrary of
modulus at most one, independently on the two sides. Suppose
$u\asymp U$, $u\le (2P)^{.376}$ and $u'\asymp U$. Then
$$
 \sum_{u,u'}\left|\sum_v G_r(u,v)B_s(u',v)\right|
                 \ll \frac{M_r M_s}V P^{-\delta}                  \tag{6}
$$
for some fixed $\delta>0$, uniformly in $r,s$.
Indeed $G_r(u,v)$ forces $v$ into one odd class modulo four.
The class in $B_s$ is therefore either incompatible or automatic.
Its smooth factor has supremum and variation $O(M_s/Y_s)$.
For fixed $u$ the number of possible $u'$ is $O(U/T)$ since
$u'=(Z_s/Z_r)u+O(U/T)$. Partial summation and
[the maximal Type I estimate](strip-typei-nonzero.md) give
(6), since $(U/T)/Y_s\asymp1/V$. Restricting $A_r$ to units
costs a power saving by [the nonunit estimate](strip-balanced-i.md#1-the-main-mass-and-common-divisors).
The bound for $\mathcal L$ in this range follows directly
from $\sup|F_r|\ll\mathcal M/(VL)$ and the same Type I input.
