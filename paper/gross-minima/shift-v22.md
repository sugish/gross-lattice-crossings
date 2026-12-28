# A weighted shift condition and a saving on the shift diagonal

The unweighted [short-difference condition (G)](gap-covariance-v21.md)
puts too much weight on coherent pairs sharing a diagonal entry.
The [three-diagonal construction](three-diagonals-v20.md#1-statement-and-normalization)
motivates the weights below. We keep the two complex phases and group
all denominators of a block pair at their **physical gap**.

We prove an unconditional power saving on the zero shift and on a
specified sparse set of nonzero shifts. The remaining estimate (Gw)
is a sufficient condition. It is open even with these weights.

## 1. Weighted reduction

Use the [box, parity, test and coefficients](diagonal-v20.md#1-parameters-and-coefficients).
Take $4/7\le\beta\le6/7$, $h\asymp R^{-\beta}$,
$H=Rh$, $U=R\sqrt h$, $B=U^2$, $T=H^2U$, $N=RB$, $X=R/h$ and
$\Delta=1/(8N)$. Write $\lesssim$ for bounds up to $R^{o(1)}$.
The ordered pair $i=(C,C')$ has diagonals $a,b$ and $a',b'$, and
distinct minors $D,E$. Set $A=(D,E)$, $M=DE$ and
$$
 \omega_i=1+
 \frac{H^2}{(1+|a-a'|)(1+|b-b'|)}
 +\frac{H^2}{(1+|a-b'|)(1+|b-a'|)}.
$$
This gives at least a constant times $H$ for one shared entry and
at least $H^2$ for two matching entries, in either order.

Take full grid indices $j\bmod D$, $j'\bmod E$, retaining only
fractions of reduced denominator greater than $BH^\tau$ on both
sides. Let $\xi$ be the centred lift of $j/D-j'/E$, and $p=M\xi$.
Here $p$ is a signed integer gap, with no primality restriction.
Define
$$
 Y_i(p)=\frac{R^2}{A^{1/4}\sqrt{\omega_i}}\,
 e(n_0p/M)\left(1-\frac{|p|}{M\Delta}\right)
 \sum_{\substack{j,j'\ {\rm retained}\\M\xi=p}}
 A_C(j/D)\overline{A_{C'}(j'/E)},\qquad 0<|p|<M\Delta ,
$$
where $e(x)=\exp(2\pi i x)$. Extend by zero elsewhere. In particular
$A\mid p$ on the support, and $|p|\ll X$. For reduced denominators
$d,e'$ the earlier gap was $g=de'\xi$, so $p=(D/d)(E/e')g$.
No equal fractions survive since their common denominator would
divide $D-E=O(B)$. The [signed sum (8)](diagonal-v20.md#6-what-remains)
is exactly
$$
 \mathcal C_I=R^{-2}\sum_i A^{1/4}\sqrt{\omega_i}\sum_p Y_i(p).
$$

**Proposition.** Put $P=R^{1/1000}$. Uniformly in the stated range,
$$
 \sum_i \sqrt A\,\omega_i\lesssim T^2,\qquad
 \mathcal D_w=\sum_{i,p}|Y_i(p)|^2
 \lesssim P^{-1/2}R^2h^2T^2 . \tag{1}
$$
Choose $J=\lceil P^{-1/4}X/H^2\rceil$. It suffices, for some
$\delta>0$, to prove
$$
 \mathcal V_w=\operatorname{Re}\sum_i\sum_{1\le r<J}(1-r/J)
          \sum_{p\in\mathbb Z}Y_i(p+r)\overline{Y_i(p)}
 \ \ll\ J R^{9-10\beta-\delta}. \tag{Gw}
$$
Indeed, summing the squares of all length-$J$ moving sums gives
$J(\mathcal D_w+2\mathcal V_w)$. Each gap occurs $J$ times, and
each pair has $O(X)$ relevant starts. Cauchy over the starts and
then over $i$ gives
$$
 \frac{|\mathcal C_I|^2}{(Th)^4}
 \lesssim\frac{X(\mathcal D_w+2\mathcal V_w)}{JR^4T^2h^4}
 \lesssim P^{-1/4}+R^{-\delta},
$$
using $R^4T^2h^4/X\asymp R^{9-10\beta}$ and (Gw) in the last step.
For $\beta<6/7$ a uniform bound would suffice for the distinct-minor
part of the return problem. The endpoint is included in (1) only
as an estimate. We make no endpoint conjecture about (Gw).

In (Gw) one may omit any at most $P^{1/8}$ shifts per pair, even
choosing them separately for each pair. Their absolute cost is
at most $P^{1/8}\mathcal D_w$ by Cauchy, saving $P^{1/8}$ against
$JR^{9-10\beta}$. In particular one can remove every pair with
$A\ge J/P^{1/8}$, since both gaps must be multiples of $A$.

## 2. Divisibility and multiplicities

Fix $C$ and a divisor $l\mid D$ which also divides $E$. Necessarily
$l\ll B$ since $D\ne E$. For given $a',b'$ count the possibilities
$u'=O(U)$ with $u'^2\equiv a'b'\bmod l$. Write
$s=\prod_{p^v\Vert l}p^{\lfloor\min(v,v_p(a'b'))/2\rfloor}$,
so $s^2\mid l,a'b'$. The prime power root calculation in
[the earlier reduction](gap-covariance-v21.md#2-two-unconditional-bounds)
gives at most a divisor number of classes modulo $l/s$.
Thus the count is $\lesssim 1+Us/l\ll U/\sqrt l$ up to subpowers.
Summing $\omega_i$ over the $O(H)$ choices for each diagonal costs
$\lesssim H^2$ by two harmonic sums. Multiply by $\sqrt l$, sum over
$l\mid D$ and then over $C$ to obtain the first part of (1).

We also need an unweighted tail bound
$$
 \sum_{i:A\ge P}\sqrt A\lesssim T^2 P^{-1/2}. \tag{2}
$$
For $P\le l\le U^{3/2}$ average the sharper root count before
using $s\le\sqrt l$. Given $s^2\mid l$, the condition $s^2\mid a'b'$
puts a factor $f\mid s^2$ in $a'$ and $s^2/f$ in $b'$ for some $f$.
There are $\lesssim H^2/s^2+H$ such diagonal pairs by counting
multiples in each interval. The count for fixed $C,l$, multiplied
by $\sqrt l$, is therefore
$$
 \lesssim \sqrt l H^2+\frac U{\sqrt l}
            \sum_{s^2\mid l}s(H^2/s^2+H)
 \lesssim T(\sqrt l/U+1/\sqrt l+1/H)
 \ll T P^{-1/2}.
$$
For $l>U^{3/2}$ count distinct minors first. At a given $D$,
at most $O(B/l)$ possible $E\ne D$ have $l\mid D,E$ by spacing.
Use $2m_Dm_E\le m_D^2+m_E^2$ for their multiplicities and sum over
divisors on the corresponding side. The total weighted by $\sqrt l$
is $\lesssim B U^{-3/4}(T+H^4)$ by
[the multiplicity bound](diagonal-v20.md#1-parameters-and-coefficients).
After division by $T^2$ this is $\lesssim U^{-3/4}(1+U/H^2)
\ll U^{-1/4}$ since $\beta\le6/7$. This proves (2).

## 3. A concentration test for the partner

Let $\theta=j/D$ be a retained fraction. Call it exceptional if for
some real $\rho$ at least $U/P$ integers $x$ with $|x|\le c_1U$
satisfy
$$
 \|\theta x^2-\rho\|\le c_2/H .
$$
Here and below $\|\cdot\|$ denotes distance to an integer. The fixed
constants cover the box and $E\Delta\le c_2/H$. A partner requires
$\|E\theta\|\le E\Delta$, so this test works for all its possible
diagonals with $\rho=a'b'\theta$.

**Inverse estimate.** At an exceptional $\theta$ there are integers
$1\le q\ll P^4$ and $c$ such that
$$
 0<|s|=|qj-cD|\ll P^{10}D/(U^2H). \tag{3}
$$
Take $L=\lfloor c_3H\rfloor$ with $c_3$ sufficiently small. On the
indicated arc the squared modulus of
$L^{-1}\sum_{v=1}^L e(v(\theta x^2-\rho))$ is bounded below.
Sum over $x$ and expand. The constant term is $O(U/L)=o(U/P)$.
Since each nonconstant coefficient is at most $1/L$, at least
$\gg H/P$ positive $t<L$ satisfy
$|\sum_{|x|\le c_1 U} e(t\theta x^2)|\gg U/P$.
Square and group by $r=x-x'$. The zero difference costs $O(U)$,
and each positive difference costs
$O(\min(U,\|2rt\theta\|^{-1}))$ by geometric summation.
Thus $\gg U/P^2$ positive $r\ll U$ satisfy
$\|2rt\theta\|\ll P^2/U$ for each such $t$.

By the divisor bound there are $\gg HU/P^4$ distinct integers
$z=2rt\ll HU$ with $\|z\theta\|\le \xi_0=c_4P^2/U$.
Some consecutive pair gives a difference $1\le q\ll P^4$ with
$\psi=\|q\theta\|\le2\xi_0$. Since the reduced denominator exceeds
$BH^\tau$, $\psi>0$. Group $z$ by its residue modulo $q$.
On each progression the lifted values move by $\pm\psi$ per step.
The count per progression is
$O((1+HU\psi/q)(1+\xi_0/\psi))$, by counting the crossed integer
neighborhoods and the steps in each. Hence
$$
 HU/P^4\ll q\xi_0/\psi+HU\xi_0 .
$$
Since $P^4\xi_0=o(1)$, this gives (3).

## 4. Fourth powers on the exceptional set

We claim, uniformly for each primitive block,
$$
 \sum_{j\bmod D\ {\rm retained,\ exceptional}}
          |R A_C(j/D)|^4
 \ll P^{74}(1+R^{-5+6\beta})
 \ll P^{-1}R^2h^2. \tag{4}
$$
Indeed $q_C(v)=v^t(\operatorname{adj}C)v/2$ is integral. For the
approximation (3), split the primal sum for $A_C$ modulo $2q$,
including the parity and $e(cq_C(v)/q)$ in these classes.
Apply Poisson summation on each class and bound the finite sum over
classes by $(2q)^2$. Put $\lambda=|s|RU^2/(qD)\asymp |s|H/q\gg1$,
$F=(\operatorname{adj}C)/R$. The matrix $F$ and its inverse are
uniformly bounded. We obtain
$$
 |R A_C(j/D)|\ll H\sum_{m\in\mathbb Z^2}|I(Um/(2q))|,
 \quad I(y)=\int\phi(x)
 e\big(\operatorname{sgn}(s)\lambda x^tFx/2-y\cdot x\big)\,dx .
$$
Uniformly $|I(y)|\ll\lambda^{-1}$: expand $|I(y)|^2$, fix the
difference $z$ of the two variables and integrate by parts in the
other variable with frequency $\lambda Fz$. The resulting integral
over $z$ is $O(\lambda^{-2})$. For $|y|>c_5\lambda$ with $c_5$
sufficiently large, integration by parts in the direction of $y$
gives $|I(y)|\ll_L |y|^{-L}$ for every fixed $L$. Summing the
inner disk and outer dyadic shells gives
$$
 |R A_C(j/D)|\ll H\lambda^{-1}(1+\lambda q/U)^2
             \ll q(|s|^{-1}+|s|h).
$$
Each fixed $q,s$ leaves at most $q$ residues $j\bmod D$. Sum fourth
powers over $q\ll P^4$, $1\le |s|\ll P^{10}R^{2\beta-1}$ to get
$O(P^{24}(1+P^{50}R^{6\beta-5}))$. Relative to $R^2h^2$ the two
powers before the $P^{74}$ loss are at most $R^{-2/7}$ and
$R^{-1/7}$. This proves (4).

## 5. The shift diagonal

The [fourth moment at each high denominator](dual-energy-v21.md#2-the-fourth-moment-at-every-high-denominator)
summed over divisors gives
$$
 \sum_{j\bmod D\ {\rm retained}}|R A_C(j/D)|^4\lesssim R^2h^2 .
$$
For each $p$ the full-grid fibre has size at most $A$ by the
homomorphism $(j,j')\mapsto Ej-Dj'\bmod M$. Across the whole support
for a fixed pair, each $j$ and each $j'$ occurs at most once since
$2\Delta<\min(1/D,1/E)$. Apply Cauchy on each fibre, then
$2|xy|^2\le |x|^4+|y|^4$ to the resulting matched products.
Dropping $1/\omega_i\le1$ and using symmetry bounds $\mathcal D_w$
by
$$
 \sum_i\sqrt A\!
  \sum_{j\ {\rm retained\ with\ a\ partner\ at}\ C'}
       |R A_C(j/D)|^4.
$$
For $A\ge P$ use (2). For $A<P$ and exceptional $j$, use (4) and
the $O(T)$ partners per block. Otherwise at most $O(H^2U/P)$ blocks
can be partners, by Section 3 with $x=u'$. These last two bounds
each gain $P^{-1}$ before the factor $\sqrt A\le\sqrt P$.
This proves (1).

## 6. Keeping both gaps before the shift average

There is a common modulus for the two Fourier coefficients, even
when the reduced denominators at $p$ and $p+r$ are different. Put
$L=M/A$ and define
$$
 G_C(n)=\sum_{j\bmod D\ {\rm retained}} A_C(j/D)e(jn/D),
 \quad f_i(n)=G_C(n)\overline{G_{C'}(n)},\qquad
 \widehat f_i(t)=L^{-1}\sum_{n\bmod L}f_i(n)e(-nt/L).
$$
Write $W(p)=(1-|p|/(M\Delta))_+$ for $p\ne0$, $W(0)=0$.
By orthogonality the inner sum in $Y_i(p)$ is $\widehat f_i(p/A)$
on the support. Indeed $L(j/D-j'/E)$ is an integer and its residue
modulo $L$ fixes the centred gap. Thus for $A\mid p,r$ we have
$$
 Y_i(p+r)\overline{Y_i(p)}
 =\frac{R^4 W(p+r)W(p)}{\sqrt A\,\omega_i}
 e(n_0r/M)\widehat f_i((p+r)/A)\overline{\widehat f_i(p/A)}.
$$
This also explains why introducing independent lifts for the two
denominators inside a single gap would miscount it.

For comparison, consider just the full-denominator component on both
gaps when $(D,E)=1$. Here $p_1=p$, $p_2=p+r$ must both be units
modulo $M$. Write $m_j,m'_j$ for the two integer dual half norms at
$p_j$, $B_j=E^2m_j+D^2m'_j$, $Q=4p_1p_2$, $c=B_1p_2-B_2p_1$.
The [Poisson formula](four-main-v21.md#2-from-unit-frequencies-to-gram-differences)
and the [Gauss character](return-haar-v19.md#3-the-high-frequencies-including-nonsquarefree-minors)
give the following simultaneous reciprocity formula. Apart from
the dual weights, the triangle, the common normalizations and the
central phase $e(n_0r/M)$, the factor is
$$
 \chi_M(p_1p_2)\, e_M(c\overline Q)
   =\chi_M(p_1p_2)\, e_Q(-c\overline M)\,e(c/(MQ)). \tag{5}
$$
Here $\chi_M$ is the Jacobi symbol and $e_q(x)=e(x/q)$ for either
sign of $q$. In fact, at $p_j$ the two numerators are $p_j/E\bmod D$
and $-p_j/D\bmod E$. Their additive phase is
$e_D(-E m_j\overline{4p_j})e_E(-D m'_j\overline{4p_j})=
e_M(-B_j\overline{4p_j})$. Conjugate the first gap and multiply.
The constant Gauss phases cancel, and reciprocity uses only
$(M,Q)=1$. No inverse of $p_1$ modulo $p_2$ is needed.

At the top of the gap range $|Q|\asymp X^2$ is smaller than $M$,
but both the modulus and the numerator in (5) move. Even
$B_1=B_2$ leaves $c=rB_1$. The relevant sums differ from the
disjoint-interval mean square with one prime modulus and a fixed
unit numerator in [Browning–Haynes, Theorem 2](https://arxiv.org/pdf/1204.6374#page=2).
The [Shparlinski–Xiao preprint, Theorem 2.5](https://arxiv.org/pdf/2601.10113#page=6)
uses a shifted product in a modular square root at a prime modulus
with separate bilinear weights. In (5) the two gaps and four norms
occur in the same fraction. Neither result as stated supplies (Gw).

[ShiftReciprocity](../../lean/GrossCrossings/Directional/ShiftReciprocity.lean)
formalizes the integer congruences and the wave identity in (5).
[SparseShift](../../lean/GrossCrossings/Directional/SparseShift.lean)
checks the cost of an arbitrary limited number of shifts per row.
The [common-divisor refinement](sharpen-v22.md) and
[averaging in the block entry](off-diagonal-v22.md) increase that number.
