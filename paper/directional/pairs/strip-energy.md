# A Type I bound from collisions of exact frequencies

The estimate below uses one quadratic modulus at a time. The key
point is that the frequency in the coefficient variable still has
denominator dividing $d/g$ after the quadratic sum is completed.
We count coincidences before estimating the oscillatory integral.

## 1. Statement

Fix $1/6<t<7/40$, $\kappa>0$, $B>0$ and a reduced class $a\bmod Q$
with $Q\ge1$ fixed. Write

$$
 x=2P,\qquad T=P^t,\qquad H=\sqrt P/T,\qquad Y=P/T,\qquad
 \gamma=23/40.
$$

Take $X\asymp P$, $v_0\in\mathbb R$, an odd positive integer
$d\asymp\sqrt P$ with least prime factor above $P^\kappa$, and
nonnegative smooth compactly supported $W,V$. Uniformly bounded
supports and derivatives suffice, so constant changes in $H,Y$ can
be absorbed in the functions. Put

$$
 V_0(v)=V((v-v_0)/H),\quad
 A_d(u)=\sum_{\substack{v\in\mathbb Z\\4u+v^2\equiv0\bmod d}}V_0(v),
 \qquad \mu_d=\frac1d\sum_{v\in\mathbb Z}V_0(v).
$$

**Proposition.** For some $\delta>0$ and all sufficiently large $P$,

$$
 \sum_{m\le x^\gamma}\tau(m)^B
 \max_{I\ {\rm interval}}
 \left|\sum_{\substack{n\in I\\mn\equiv a\bmod Q}}
 W\left(\frac{mn-X}{Y}\right)(A_d(mn)-\mu_d)\right|
 \ll (YH/d)P^{-\delta}. \tag{1}
$$

Here $m,n$ are positive integers. There is no unit restriction on
$n$ or $v$ and no squarefreeness assumption on $d$.

## 2. Completing the two sums

First suppose $(m,d)=1$. Since $(d,Q)=1$ for large $P$, we can
treat each unit class $m\equiv j\bmod Q$ separately, so the
restriction on $n$ is $n\equiv n_j=a\bar j\bmod Q$. On a block
$M\le m<2M$ use arbitrary coefficients $|\alpha_m|\le P^{o(1)}$.
First omit $I$ and allow $W$ to have derivatives
$\|W^{(i)}\|_\infty\ll_i P^{i\epsilon/2}$ on a fixed compact set,
where $\epsilon>0$ will be chosen small. We estimate the sum with
coefficients $\alpha_m$ on this block.

Write $e(z)=\exp(2\pi i z)$, $e_q(z)=e(z/q)$, and use a negative
sign in the Fourier transform. For each $v$, Poisson summation over
the unique allowed class of $n\bmod dQ$ gives

$$
 \frac{Y}{mdQ}\sum_{k\in\mathbb Z}
 \widehat W\left(-\frac{kY}{mdQ}\right)
 e\left(\frac{kX}{mdQ}\right)
 e_Q(-k\bar d n_j)e_d(k\overline{4mQ}\,v^2).
$$

The term $k=0$ after summing over $v$ is
$Y\mu_d\widehat W(0)/(mQ)$. It cancels the comparison main term.
The other comparison modes are negligible to any power by smoothness
and $Y/(mQ)\gg P^{1-t-\gamma}$. Put

$$
 K=dM/Y,\qquad J=d/H\asymp T.
$$

For $k\ne0$ write $g=(k,d)$, $f=d/g$, $k=gl$, $(l,f)=1$.
Completing the $v$ sum modulo $f$ gives

$$
 \frac{H}{\sqrt f}\epsilon_f
 \left(\frac{lQ}{f}\right)\left(\frac m f\right)
 \sum_{s\in\mathbb Z}
 \widehat V\left(\frac{gs}{J}\right)
 e(-s v_0/f)e_f(-mQ\bar l s^2). \tag{2}
$$

Indeed the linear term in the complete sum is removed by translation,
and the multiplier of a unit quadratic coefficient is its Jacobi
symbol. This follows over an odd prime by counting square roots,
over higher powers by reducing the exponent by two, and over $f$ by
the Chinese remainder theorem. The Gauss factor has modulus $\sqrt f$
by squaring and orthogonality, so $|\epsilon_f|=1$.

Integration by parts allows the truncations

$$
 0<|l|\le L=QP^\epsilon K/g,\qquad |s|\le S=P^\epsilon J/g
$$

with total error smaller than any prescribed negative power of $P$.
A nonempty block has $K\gg P^{-\epsilon}$, hence
$M\gg P^{1/2-t-\epsilon}$. In particular $T P^{5\epsilon}=o(M)$
for small $\epsilon$. The bounds

$$
 K^2/d\ll P^{2\gamma+2t-3/2},\qquad J^2/d\ll P^{2t-1/2}
$$

have strictly negative exponents. Thus $L^2,S^2\le f$ for small
$\epsilon$ and large $P$. The terms $s=0$ alone cost, relative to
$YH/d$, at most $P^{o(1)}L/\sqrt f\ll P^{\epsilon+o(1)}K/\sqrt d$
for each $g$, already a power saving.

## 3. An elementary collision estimate

For $0<|s|\le S$ use the exact frequency
$\xi=-Q\bar l s^2/f\bmod 1$, and let $A(\xi)$ be its multiplicity
over the indicated $l,s$. We claim

$$
 \sum_\xi A(\xi)^2\ll P^{o(1)}LS. \tag{3}
$$

Split by $a_0=(s,f)$. Cauchy over the at most $\tau(f)$ groups costs
$P^{o(1)}$, so within a collision we can assume the same $a_0$ on
both sides. Set $F=f/(a_0^2,f)$ and $u=s/a_0$. The integers $u,l$
are units modulo $F$. The exact coincidence is equivalent to

$$
 l/l'\equiv (u/u')^2\bmod F.
$$

For $1\le U\ll P$ let $R_U(z)$ count ordered pairs of nonzero
integers of absolute value at most $U$, both units modulo $F$,
with ratio $z$ modulo $F$. Then

$$
 \sum_z R_U(z)^2\ll P^{o(1)}U^2(1+U^2/F).
$$

In fact the cross products must agree modulo $F$. After fixing the
two factors of the first product, the second product has
$O(1+U^2/F)$ possible nonzero integer values, and each has
$P^{o(1)}$ factorizations by the divisor bound. This permits both
signs. Each unit modulo the odd number $F$ has at most
$2^{\omega(F)}$ square roots by lifting and the Chinese remainder
theorem. Therefore Cauchy bounds the collisions in this group by

$$
 \sum_z R_L(z^2)R_{S/a_0}(z)
 \ll P^{o(1)}
 \frac{LS}{a_0}
 \sqrt{(1+L^2/F)(1+S^2/(a_0^2 F))}
 \ll P^{o(1)}LS.
$$

The last step uses $F\ge f/a_0^2$ and $L^2,S^2\le f$.
Summing over $a_0\mid f$ proves (3).

## 4. The oscillatory mean square

Fix $g$ and absorb the factor $(m/f)M/m$ into $\alpha_m$.
After division by $YH/d$, the sum from (2) with $s\ne0$ is a
constant of bounded modulus times

$$
 \frac1{M\sqrt f}\sum_{m\sim M}\alpha_m
 \sum_{l,s} c_{l,s}\widehat W\left(-\frac{glY}{mdQ}\right)
 e\left(m\xi+\frac{glX}{mdQ}\right),
$$

where $|c_{l,s}|\ll1$ is independent of $m$. Apply Cauchy in $m$,
then enlarge the mean square of the inner sum to all $m$ with a
smooth nonnegative majorant of $[M,2M]$ supported in $[M/2,3M]$.
The enlarged expression is defined even off the original unit class.

For a pair of terms put
$U=g|l-l'|T/K\ll P^\epsilon T$ and $D=\|\xi-\xi'\|$ (distance
modulo one). Poisson summation in $m$ gives integrals with factor
$M$ and phase, in $y=m/M$,

$$
 M(\xi-\xi'-j)y+\frac{g(l-l')X}{MdQ y},
 \qquad j\in\mathbb Z.
$$

The amplitude and its $i$th derivative are $O_i(P^{i\epsilon})$
by the frequency truncation and bounded support of $W$. Repeated
integration by parts gives negligible total contribution from
$M|\xi-\xi'-j|>P^{3\epsilon}(1+U)$, since the derivative there
is dominated by the linear term and every derivative of the
reciprocal term is $O_i(U)$. At most one translate remains.
Its integral is $O(P^\epsilon/\sqrt{1+U})$ before the factor $M$.
For $U>1$ the phase has second derivative of fixed sign and
magnitude comparable to $U$ on the support. The region of first
derivative at most $\sqrt U$ in absolute value has length
$O(1/\sqrt U)$, and one integration by parts on either side gives
the stated bound. For $U\le1$ use the trivial bound.

Consequently the pair costs at most
$MP^{O(\epsilon)}(1+MD)^{-1/2}$ apart from a negligible error,
and may be dropped for $MD>P^{5\epsilon}T$. On the grid of
denominator $f$ the sum of this kernel without $MP^{O(\epsilon)}$,
for each fixed frequency, is bounded by

$$
 1+2\sum_{1\le i\le fP^{5\epsilon}T/M}(1+Mi/f)^{-1/2}
 \ll P^{O(\epsilon)}(1+f\sqrt T/M).
$$

Use $2A(\xi)A(\xi')\le A(\xi)^2+A(\xi')^2$ and (3). The square of
the relative error from this block is at most

$$
 \begin{aligned}
 &P^{O(\epsilon)+o(1)}\,\frac{LS}{f}(1+f\sqrt T/M)\\
 &\quad\ll P^{O(\epsilon)+o(1)}\,\frac{KJ}{d}(1+d\sqrt T/M)\\
 &\quad\ll P^{O(\epsilon)+o(1)}
       \big(P^{\gamma+2t-1}+P^{5t/2-1/2}\big).
 \end{aligned}
$$

Both exponents are strictly negative. The number of $g$ is at most
$\tau(d)$, so summing over $g$, blocks and fixed classes costs
$P^{o(1)}$.

## 5. Independent intervals and nonunits

For each $m$ choose its interval and absorb the sign of its discrepancy
and the factor $\tau(m)^B$ into the coefficient. In the variable
$z=(mn-X)/Y$ take a smooth nonnegative partition of unity of bounded
overlap formed by translates of a fixed bump rescaled to width
$P^{-\epsilon/2}$. Only $O(P^{\epsilon/2})$ cells meet the support.
For each cell contained in the chosen interval, its selection can
be imposed on the coefficient of $m$ in the preceding argument.
The product of $W$ and the cell cutoff has the derivative bounds
allowed in Section 2.

A cell meeting an endpoint may instead be majorized by its full
smooth sum against $A_d+\mu_d$ with absolute coefficients on the
corresponding $m$. Its discrepancy has the same bound as before.
Its main term for each $m$ is $O(P^{-\epsilon/2}\mu_d Y/m)$ by
the integral of the cell cutoff and the comparison Poisson formula.
There are only boundedly many such cells per $m$, so their main
terms together cost $O(P^{-\epsilon/2+o(1)}YH/d)$ on a block.
Choosing $\epsilon$ sufficiently small in terms of $t$ absorbs
the number of cells in the power savings of Sections 2 and 4.

Finally, if $(m,d)>1$, put $u=mn$. Some prime $\ell\mid d$ divides
$u$ and hence also $v$ in the congruence. The total divisor weight
at $u$ is $P^{o(1)}$. Dropping the interval and class restrictions
in this positive majorant, the contribution before that factor is

$$
 \ll \sum_{\ell\mid d,\ \ell\ {\rm prime}}
 \big((1+H/\ell)(1+Y/d)+\mu_d(1+Y/\ell)\big).
$$

For fixed $v$ there is just one admissible class of $u\bmod d$.
Since $Y/d,H\gg P^{1/2-t}$ and $\ell>P^\kappa$, this saves a
fixed power relative to $YH/d$. This proves (1).
