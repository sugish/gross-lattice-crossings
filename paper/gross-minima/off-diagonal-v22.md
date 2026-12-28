# Averaging the off-diagonal entry in the exceptional fourth moment

**Proposition.** In [the diagonal estimate (S1)](sharpen-v22.md#1-result)
one can take $K=H^{1/3}$ throughout $4/7\le\beta\le6/7$.
Thus in (Gw) one can discard
$R^{(1-\beta)/3-1/4000-\epsilon}$ ordinary or reciprocal shifts per
block pair, as in [the degree bound](sharpen-v22.md#5-sparse-sets-of-shifts).
At $\beta=6/7$ the exponent before $\epsilon$ is $1/21-1/4000$.

The [short-arc proof](sharpen-v22.md#2-counting-short-arcs-with-a-common-divisor)
and [finite sum bound](sharpen-v22.md#3-the-fourier-support-of-the-finite-sum)
already hold for this $K$. We replace just the exceptional summation.
We retain the notation there, writing $C=(a,u;u,b)$ in symmetric
matrix notation. Fix a dyadic band $Y_0\le W<2Y_0$, $Y_0\le K^2$.
Uniformly in the blocks,
$$
 Z_0=R/H^2\asymp D/(BH),\quad
 1\le q\le2Y_0,\quad 0<|s|\ll Y_0 Z_0,\qquad
 (Y_0/K)^2\le r=(q,s)=(q,D)\le2Y_0 .
$$

## 1. A linear phase in the block entry

Fix $a,b,q,s$ and a residue class $u\bmod q$ containing an eligible
block. The congruence $cD\equiv-s\bmod q$ permits at most $r$ values
of $c\bmod q$ since $D=ab-u^2$ is fixed modulo $q$. Each gives at
most one $j\bmod D$ by $qj=cD+s$. For one such class of $c$ admitting
a retained fraction, the finite coefficient $G(m)$ in (S4)'s proof
is constant across this progression of $u$. In fact $q_C(v)$
changes by $-qv_1v_2$ when $u$ increases by $q$. In particular
$|G(m)|\ll q\sqrt r$ on the whole progression.

Put $M=|s|\sqrt h$. For $M<1$ use (S4) directly. Suppose $M\ge1$.
Write $t=u/U$, $\lambda_0=|s|H/q\gg H^{1/3}$ and $S=R C^{-1}$.
In $I(Um/(2q))$ the Hessian is $L=(sU^2/q) C^{-1}$ and
the linear term is $-y^t x$ with $y=Um/(2q)$. Thus
$$
 L^{-1}y=Cm/(2sU),\qquad
 \tfrac12 x^t Lx-y^t x
  =\tfrac12(x-L^{-1}y)^t L(x-L^{-1}y)-\frac{m^t C m}{8qs}.
$$
Completing the square gives the factor
$$
 e(-m^t C m/(8qs))
$$
and the remaining integral
$$
 \int\phi(x+C m/(2sU))
      e(\operatorname{sgn}(s)\lambda_0 x^t S x/2)\,dx .
$$
We may restrict to $|m|\le c_6 M$ with $c_6$ fixed sufficiently
large. The omitted contribution is $O_A(R^{-A})$ for every fixed $A$
by the nonstationary bound of the finite sum proof. Indeed the
sum of the omitted integral bounds is $O_L(M^2\lambda_0^{-L})$
for $L>2$, and $M$ and the prefactors are polynomially bounded
while $\lambda_0$ grows by a power. On the retained disk the
translation is $O(RM/(|s|U))=O(1)$ and its first $t$ derivative
is $O(M/|s|)=O(1)$. Change variables by
$z=S^{1/2}x$ to make the quadratic phase independent of $t$.
The matrix and its inverse vary smoothly with uniformly bounded
derivatives on a fixed bounded interval covering the $t$ range,
by uniform positive definiteness. The transformed amplitude and its
$t$ derivative have bounded smooth norms and common compact support.
The square-and-difference estimate for $I$ therefore bounds the
integral and its $t$ derivative by $O(1/\lambda_0)$.

Absorbing the diagonal part of the phase and the Poisson prefactors,
we have, to negligible error,
$$
 R A_C(j/D)=\frac{\sqrt r}{|s|}
 \sum_{|m|\le c_6 M} b_m(u/U)e(-u m_1m_2/(4qs)),\qquad
 \|b_m\|_{C^1}\ll1 .
$$
Indeed $R U^2/(qD\lambda_0)\asymp1/|s|$ with the same derivative
bound. This representation extends the coefficients smoothly between
the eligible points by holding $G(m)$ fixed.

## 2. Averaging and summing

On the progression $u=u_0+qn$ the phase changes by
$-m_1m_2/(4s)$ per step. Thus the common period is $d=4|s|$,
even if individual products have shorter periods. The mean square of
the last sum (without its prefactor), summed over this progression,
is
$$
 \lesssim (U/q+d)(1+M^2/d)M^2.
$$
For constant bounded coefficients, cover the index interval by
$O(1+U/(qd))$ periods and use orthogonality modulo $d$. Each
residue groups $O(1+M^2/d)$ possible products $k=m_1m_2$.
The sum of the squared multiplicities of these products is
$\lesssim M^2$ by the divisor bound for $k\ne0$ and the $O(M)$
points on the axes including the origin. Cauchy within each residue proves the estimate.
For varying coefficients, write each as its initial value plus the
integral of its derivative up to $u/U$. Apply the constant case on
each resulting subinterval and the triangle inequality in $\ell^2$.
Any parity, primitive or retention restriction can be dropped in this
nonnegative mean square after extending the coefficients as above.

Use (S4) for the other two powers. For $M\ge1$ its square is
$\ll (r/|s|^2)(M^2+M^4/r^2)$. Summing over the $q$ progressions
and their at most $r$ choices of $c$, the fourth-power sum for fixed
$a,b,q,s$ is thus
$$
 \lesssim U r h^2(r^2+M^2)(1+qd/U)(1+M^2/d).
$$
Since $d=4|s|$, we have $M^2/d=|s|h/4\ll Y_0/H\le H^{-1/3}$.
Using $U=\sqrt{RH}$ and $Y_0\le H^{2/3}$ gives
$$
 (1+qd/U)(1+M^2/d)\ll 1+Y_0^2 Z_0/U
 \le 1+\sqrt R\,H^{-7/6}.
$$

For fixed $a,b$, sum over all possible $r\mid q$ with $r\mid s$.
Unlike the single-block argument, $D$ now varies. We must account
for the number of $r$'s. For $M\ge1$ the weighted cost divided by
$U$ is at most, up to subpowers,
$$
 \sum_{(Y_0/K)^2\le r\le 2Y_0}
 \frac{\sqrt r}{Y_0}\frac{Y_0}{r}\frac{Y_0Z_0}{r}
 r h^2 (r^2+Y_0^2 Z_0^2 h) (1+\sqrt R\,H^{-7/6}).
$$
The three factors before $r h^2$ are the weight, the count of
$q$ and the count of $s$. Using $\sum_{r\le 2Y_0}r^{-1/2}\ll\sqrt{Y_0}$,
the last display is
$$
 \ll H^{7/3}(R^{-1}+H^{-3})(1+\sqrt R\,H^{-7/6})
 \ll 1+H^{-2/3}+1+H^{5/3}.
$$
Here $Z_0h^2=R^{-1}$, $Z_0^2h=R/H^3$, $Y_0^{7/2}\le H^{7/3}$
and $H^{7/3}\ll R\ll H^7$.
For $M<1$ work at fixed $C$ as in
[the single-block summation](sharpen-v22.md#4-summing-the-exceptional-contribution).
Only the $r^{-3/2}$ term is needed since (S4) gives
$|R A_C|\ll\sqrt r/|s|$ in this range.

Summing the bands and the $O(H^2)$ diagonal pairs, the exceptional
fourth powers weighted by $\sqrt r/W$ cost $\lesssim T H^{5/3}$.
This is the required $T H^2/K$. The remaining terms and the transfer
to $Y^\circ$ are unchanged from (S1). This improves the sparse shift
estimate. It leaves the unrestricted nonzero shift correlation open.
