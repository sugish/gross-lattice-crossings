# Type II with a small factor and many prime centres

This is the bilinear input to the [prime count](strip-primes.md).
All estimates below are on integers. Primality of the *centres* is
used to bound how often two distinct centres have nearly the same ratio.
The integer being tested for primality is allowed to be composite.

## 1. Parameters and statement

Put $1/6<t<3/16$, $h=P^{-t}$, $R=P^{1/8}$, $B=P^{1/2}$,
$H=hB$, $Y=hP$, $D=h^2 B$. Use the primes $r$ with
$X_r=(r/\lambda)^8\in[1.2P,1.8P]$, so $r\asymp R$.
For each take a set $\mathcal D_r$ of at most $O(D)$ odd integers
$d\asymp B$. We require the sets to be disjoint, with each member
free of prime divisors below $P^\kappa$ for a fixed $\kappa>0$, and

$$
 \#\{d\in\mathcal D_r:f\mid d\}
 \ll D(1/f+1/J),\qquad J=hP^{1/4}.                 \tag{1}
$$

Write $W_r(l)=W((l-X_r)/Y)$ with $W$ fixed, smooth, nonnegative,
supported in $(-1/2,1/2)$. Let $\phi_d$ be nonnegative, bounded,
of uniformly bounded total variation, supported in an interval of
length $O(H)$. Put

$$
 S_d(l)=\sum_{4l+v^2\equiv0\bmod d}\phi_d(v),\quad
 \mu_d=d^{-1}\sum_v\phi_d(v),\quad
 A_l=\sum_{r,d} W_r(l) S_d(l),\quad
 B_l=\sum_{r,d} W_r(l)\mu_d .
$$

Here $d$ runs over $\mathcal D_r$ and $v$ over integers. For
$M=P^a$, $N=P/M$, take $a$ in a compact subinterval of

$$
                  4t-5/8<a<1/2-2t.                \tag{2}
$$

For arbitrary complex coefficients bounded by $P^{o(1)}$ there is
a fixed $\delta>0$ such that

$$
 \left|\sum_{m\sim M,n}\alpha_m\beta_n(A_{mn}-B_{mn})\right|
 \ll P^{-\delta}\mathcal W,\qquad
 \mathcal W=YRDh=P R D h^2.                         \tag{3}
$$

Here $m\sim M$ means $M\le m<2M$. The scale $\mathcal W$ ignores
logarithms in the number of centres and of moduli.
We also prove $\sum_l A_l^2\ll\mathcal W P^{o(1)}$.

## 2. Cauchy and overlaps

Discard terms with $(m,d)>1$ in (3). In fact, if $\ell$ is a prime
dividing both $m$ and $d$, then $\ell\mid l=mn$ and a solution forces
$\ell\mid v$. For a fixed $r,d,\ell$ the cost for $A$ is

$$
 \ll P^{o(1)}(1+H/\ell)(1+Y/d)
$$

by counting $v$, then $l$, then its divisors. For $B$ the cost is
$\ll P^{o(1)}h(1+Y/\ell)$. Summing gives a power saving by roughness.

Apply Cauchy in $n\asymp N$, leaving the square of the sum over
$m,r,d$ with $(m,d)=1$. It suffices to bound the expanded second moment
by $\mathcal W^2/N$ with a power saving. The $n$ sum can now run over
all integers, with the smooth weights $W_{r_i}(m_i n)$. We need

$$
 (r_1/r_2)^8=m_1/m_2+O(h).
$$

For fixed $m_1,m_2$, distinct $r_1,r_2$ give distinct reduced fractions
spaced by $\gg R^{-2}$. Their count is $O(hR^2)$ since $t<1/4$.
For $r_1=r_2$ we have $m_1=m_2$ since $hM=o(1)$. There are therefore

$$
 O(M^2R^2h+MR)=O(M^2R^2h)                         \tag{4}
$$

overlapping quadruples, using $MRh\to\infty$ by (2). We also use
that $m_1,r_1,r_2$ allow at most $O(1)$ values of $m_2$.

Write $e_d(x)=\exp(2\pi i x/d)$ and

$$
 S_d(l)-\mu_d=\sum_{0<b<d}c_d(b)e_d(bl),\qquad
 c_d(b)=d^{-1}\sum_v\phi_d(v)e_d(\overline4 b v^2).
$$

The bar denotes inversion modulo $d$. Poisson summation in $n$ gives
a bound $O(hN)$ with arbitrary power decay in $hN$ times the distance
of $m_1b_1/d_1-m_2b_2/d_2$ to the nearest integer. Indeed the product
cutoff has support length $O(hN)$ and derivatives of order $j$ bounded
by $O_j((hN)^{-j})$. Thus, up to negligible errors, the least absolute
residue

$$
 k=m_1 b_1 d_2-m_2 b_2 d_1\pmod{d_1d_2}
$$

satisfies $|k|\le K=P^\epsilon M/h$, for $\epsilon>0$ sufficiently
small in terms of the margins in (2).

## 3. Nonzero frequencies, including shared factors

For a fixed overlapping pair of triples we claim

$$
 \sum_{0<|k|\le K}|c_{d_1}(b_1)c_{d_2}(b_2)|
 \ll P^{o(1)}KH/B^2,                              \tag{5}
$$

summing over the frequency pairs. Let $g=(d_1,d_2)$, $e_i=d_i/g$.
Then $k=g l$, so we need only $g\le K$. Modulo $e_i$ we have
$b_i\equiv A_i l$ for a unit $A_i$ depending on the fixed data.
For each $l$ the at most $g$ lifts on one side determine the other
frequency uniquely modulo its modulus, by $(m_i,d_i)=1$.
By Cauchy it suffices on either side to show, writing $d=ge$,

$$
 \sum_{0<|l|\le K/g}\sum_{j\bmod g}
 \left|\sum_v\phi_d(v)e_d(\overline4(A l+je)v^2)\right|^2
 \ll KH P^{o(1)} .                                 \tag{6}
$$

Expanding and summing over $j$ forces $g\mid v^2-v'^2$ and contributes
$g$. The diagonal $v=v'$ costs $O(KH)$. Otherwise put
$u=v-v'$, $s=(u,g)$ and $u=sw$. Since $g$ is odd, $v'$ runs over
one class modulo $g/s$. Write $v'=v'_0+(g/s)i$. The phase in $i$
has frequency $2\overline4 A l w/e$ modulo one. The length is
$O(1+Hs/g)$ and partial summation costs a constant. The nonzero
products $lw$ have absolute value at most $Z\ll KH/(gs)$ and
multiplicity $P^{o(1)}$. In each complete or incomplete period of
length $e$, nonmultiples of $e$ cost $O(e\log(2e))$ by the geometric
sum bound. There are $O(Z/e)$ nonzero multiples of $e$. Thus the
cost for each $s\mid g$, including the factor $g$, is at most

$$
 P^{o(1)}g\left(Z+e+\frac{Z}{e}\frac{Hs}{g}\right)
 \ll P^{o(1)}(KH/s+d+KH\cdot H/d).
$$

This proves (6) since $KH\ge B$, $H\ll d$, and hence (5).
By (4) the resulting second moment is at most

$$
 P^{o(1)} hN M^2R^2h D^2 KH/B^2
 =P^{o(1)}(\mathcal W^2/N)\, K/H .
$$

Here $K/H=P^{a+2t-1/2+\epsilon}$ saves a power by (2).

## 4. Exact coincidences

When $k=0$, reduction to lowest terms gives a common denominator
$f>1$ dividing both moduli, because $(m_i,d_i)=1$. For a given
$f$ each frequency on one side determines at most one on the other.
For $f\mid d$ orthogonality gives

$$
 \sum_{b\bmod f}|c_d(bd/f)|^2
 \ll P^{o(1)}(H^2+Hf)/B^2.                         \tag{7}
$$

Indeed, count $v,v'$ in the support with $f\mid(v-v')(v+v')$.
The diagonal costs $O(H)$. With $u=v-v'\ne0$, the number of $v'$
is $O(1+H(u,f)/f)$ as $f$ is odd. Summing via divisors gives
$O(H+H^2\tau(f)/f)$, before the factor $f/d^2$.

For $1<f<H$, Cauchy and (7) cost $P^{o(1)}h^2$ per pair and
denominator. After fixing an overlap and $d_1$, there are only
$P^{o(1)}$ divisors to try. Each is at least $P^\kappa$, so (1)
saves a power in the number of $d_2$. Multiplying (4) by
$hN D^2 h^2$ gives just $\mathcal W^2/N$, as needed before the saving.

For $f\ge H$, fix $m_1,r_1,d_1$ and $f\mid d_1$. There are at most
$O(B/f)$ possible $d_2$ **over all centres together**. Each determines
$r_2$ by disjointness and then $O(1)$ choices of $m_2$. By Cauchy
and (7) the cost in coefficients is $O(P^{o(1)} Hf/B^2)$ per choice.
The total second moment here is therefore at most

$$
 P^{o(1)} hN MRD h
 =P^{o(1)}\frac{\mathcal W^2}{N}\frac1{MRDh^2}.
$$

The last factor is $P^{4t-5/8-a}$, giving the other endpoint of (2).
This proves (3).

## 5. Forgetting multiplicities

For the second moment of $A_l$ take just $m_1=m_2=1$. The windows
are disjoint, so there are $O(R)$ overlaps. The same proof of (5)
with $K=P^\epsilon/h$ still applies. Its contribution and that of
$f<H$ are together $\ll P^{o(1)}Y R D^2 h^2$, even without a saving
from (1). The $f\ge H$ contribution is $\ll P^{o(1)}Y R D h$.
The zero Fourier coefficient contributes to $\sum_l B_l^2\ll Y R D^2h^2$,
and we use $A_l^2\le2(A_l-B_l)^2+2B_l^2$.
Since $Dh=P^{1/2-3t}<1$, this proves the stated bound.

For the application we can save the subpower loss in the lower count.
Assume also that each $\mathcal D_r$ has diameter $O(H)$ and each
admissible $v$ satisfies $0<d/2-v\ll H$. Count **ordered distinct**
witnesses $(d,v),(d',v')$ at the same $l$ and centre, with
$|l-X_r|\le Y/2$, both congruences satisfied. Their total number is

$$
                     \ll P^{o(1)}\mathcal W(Dh+h).   \tag{8}
$$

To see this, majorize the window by a slightly larger smooth one
and take the indicators of the indicated $v$ intervals. For $d\ne d'$
use the preceding Fourier calculation with $M=1$. Exact common
denominators now divide $d-d'$, hence are $O(H)$, so (7) costs
$\ll P^{o(1)}h^2$ per pair including all nontrivial exact coincidences.
The constant-constant term costs $O(h^2)$ in coefficients, terms with
just one constant are negligible since $Y\gg B P^{1/4}$, and (5)
costs $O(P^{o(1)}h^2)$ since $K\ll H$. This gives $P^{o(1)}YRD^2h^2$.

For $d=d'$ and $v\ne v'$, the nonzero product
$(v-v')(v+v'-d)$ is a multiple of $d$ of size $O(H^2)$.
Each value gives at most $P^{o(1)}$ pairs by factoring and solving
two linear equations. Each pair allows $O(Y/d)$ integers $l$.
Thus this part costs at most $P^{o(1)}YR D H^2/B^2$, as claimed.
