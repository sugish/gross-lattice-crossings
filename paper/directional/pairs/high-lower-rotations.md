# Simultaneous estimates for almost all multipliers

Use the [rotation notation](high-limit-rotation.md#1-statements).
In particular $K=|\mathcal R|=R^{1-o(1)}$, $R=P^{1/8}$,
$q=q(r)=(13r^4+2r^2-3)/12\asymp R^4$,
$H=P^{0.249875}$, $J=P^{0.24975}$ and
$\mathcal M\asymp KJH$. All prime factors of $q$ exceed
$R^\kappa$ for fixed $\kappa>0$, which we may decrease to be
at most $1/2$. The **same** positive multiplier $\lambda$ is used in
every row, with $n\equiv-4\lambda j^2\bmod q$ on the sampled classes.
The window, the rounding mask and the condition $n\equiv3\bmod4$
do not rotate.

**Theorem.** Fix $0.2505<\alpha\le1$, $P^\alpha\le A\le P$, and put
$$
 s=\min(1/10,(16\alpha-4)/2),\qquad
 \delta=(s-0.004)/32>0,\qquad
 \delta_1=\min(\delta,\kappa/16).
$$
Write $\|Y\|_A^2=A^{-1}\sum_{1\le\lambda\le A}|Y(\lambda)|^2$.
For the fixed signed rectangles $F(\lambda)$ and the prime mass
$Q(\lambda)$ one has
$$
 \|F\|_A\ll P^{1-\delta+o(1)},\qquad
 \|Q-Q_{\rm pr}\|_A\ll P^{1-\delta_1+o(1)},\qquad
 Q_{\rm pr}(\lambda)=(1+o(1))B_P                                   \tag{1}
$$
uniformly in the indicated range, where $Q_{\rm pr}$ is the
principal-character component and $B_P\sim2P/\log P$.
Thus **simultaneously** $F(\lambda)=o(B_P)$ and
$Q(\lambda)\sim B_P$ outside $O(A P^{-2\delta_1+o(1)})$ exceptions
(use threshold $P/\log^2 P$ for the two fluctuations).
The conclusion survives inside any prescribed subset of density
$\ge P^{-2\delta_1+\epsilon}$ for fixed $\epsilon>0$, with a vanishing
relative exceptional fraction there. For $F$ alone use $\delta$
instead of $\delta_1$, e.g. $\delta=0.002375$ for $\alpha=0.26$.

The proof bounds the mean square in $\lambda$ of the **sum of row
errors** with any fixed row phases independent of $\lambda$.
It does not identify any one prescribed
multiplier as good. In particular the estimate at $\lambda=1$
and the unrotated lattice problem remain open.

## 1. How often can a high additive frequency recur?

Take the multiset of points $b/q(r)$ on the circle over the rows,
keeping only fractions with reduced denominator $>R$ and taking
$0\le b<q(r)$ once per row. In an arc of length $O(A^{-2})$ there are
at most
$$
                        R^{1-s+o(1)}                               \tag{2}
$$
points. To see this pick any one point $\zeta$ in the arc. Each
row contributes at most one point, and must satisfy
$$
                \|\zeta q(r)\|\ll R^4/A^2\le R^{-2s}=:\Delta.
$$
Keep $r$ prime in the small-denominator argument below.

Write $e(x)=\exp(2\pi i x)$ and let $D=\lfloor R^s\rfloor$.
For every $1\le k\le D$, apply Dirichlet approximation to obtain
coprime $a,d$ with
$$
 1\le d\le R^{4-8s},\qquad |26k d\zeta-a|\ll R^{-4+8s}.
$$
Here $26k\zeta$ is $4!$ times the leading coefficient of $k\zeta q(r)$.
If any such $d\le R^{8s}$, reduce $a/(26kd)=b/Q$.
Put $E=Q\zeta-b$. This is nonzero since $Q\ll R^{9s}<R$ for large $R$.
Thus $V=R^4|E|$ satisfies $1\ll V\ll R^{8s}$, using the denominator
of $\zeta$ which is $O(R^4)$. Write $\Phi(r)=12q(r)=13r^4+2r^2-3$.
Each hit supplies an integer $t$ with
$$
 t\equiv b\Phi(r)\pmod Q,\qquad |t+E\Phi(r)|\ll Q\Delta,\qquad
 |t|\ll V+Q\Delta .
$$
For fixed $t$ there are
$\ll R^{o(1)}\sqrt{(Q,13t+40b)}$ possible residue classes of $r$.
Indeed $b(13r^2+1)^2\equiv13t+40b\bmod Q$. At each prime power
the number of square roots is at most four times the square root
of the gcd of the argument and the modulus, by extracting its
even valuation or counting roots of zero. From $13r^2+1$ one
recovers $r^2$ with at most thirteen choices, each with at most
$4\cdot 2^{\omega(Q)}$ unit roots. Here $r$ is a unit since it
is prime and exceeds $Q$ for large $R$.

Summing over $t$, the number of pairs of an integer and a residue
class is at most $R^{o(1)}(V+Q\Delta+\sqrt Q)$. In fact majorize
the gcd factor by $\sum_{m\mid(Q,13t+40b)}\sqrt m$.
For $m\mid Q$ there is at most one class of $t$ modulo $m$
since $13\mid m$ would contradict $(b,Q)=1$.
For each pair, $E\Phi(r)$ is monotone with derivative of size
$\asymp V/R$ on the fixed positive interval $r\asymp R$. The
number of possible integers in its prescribed class is therefore
$$
                   O\left(1+\frac RQ\min(1,Q\Delta/V)\right).
$$
Multiplying the bounds gives $O(R^{1-s+o(1)})$. Indeed the
initial $1$ contributes at most $R^{8s+o(1)}$ and the other term
paired with $V+Q\Delta$ gives $O(R\Delta)$. Paired with $\sqrt Q$
it gives $O(R\sqrt{\Delta/V})$ by $\min(1,x)\le\sqrt x$.

Otherwise each $d>R^{8s}$. In this case first extend the count
to all integers in the fixed interval $r\asymp R$ containing
the rows, using the real polynomial $q(r)$. We have
$$
 \left|\sum_{r\asymp R} e(k\zeta q(r))\right|^8
 \ll R^{8+o(1)}(R^{-1}+d^{-1}+d/R^4)
 \ll R^{8-8s+o(1)}.
$$
For completeness, three differencings with Cauchy give $O(R^7)$
for zero shifts and at most
$$
 R^{4+o(1)}\sum_{1\le m\ll R^3}
                   \min(R,\|26k\zeta m\|^{-1})
$$
for the others. Indeed the final linear slope is $26k\zeta$
times the product of the three shifts, with divisor-bounded
multiplicity. The sum inside is
$O((1+R^3/d)(R+d\log(2d)))$ by cutting into intervals of length
a sufficiently small constant times $d$. In one interval the
frequencies have spacing at least $1/(2d)$ because
$|26k\zeta-a/d|\ll d^{-2}$. Finally on the hits,
$|D^{-1}\sum_{j=1}^D e(j\zeta q(r))|^2\gg1$. Expanding and using
the preceding estimates gives (2), including the diagonal $O(R/D)$.

## 2. A pooled fourth moment for an arbitrary multiplier vector

Let $\sum_{\lambda\le A}|\xi_\lambda|^2\le A$ on the positive
integers and set
$$
 L_\chi=A^{-1}\sum_{\lambda\le A}\xi_\lambda\overline{\chi(\lambda)}
$$
with characters extended by zero on nonunits. We use the conductor
$f=\operatorname{cond}(\chi)$ itself in this section. Then
$$
       \frac1K\sum_r\sum_{\chi\bmod q:\ f>R}|L_\chi|^4
                               \ll R^{-s+o(1)}.                     \tag{3}
$$
Indeed put $b_n=\sum_{\lambda\lambda'=n}\xi_\lambda\xi_{\lambda'}$
with both inputs in the range. This temporary notation is local
to (3). We have $\sum |b_n|^2\le A^2 P^{o(1)}$ by the divisor bound,
and $A^2L_\chi^2=\sum_{n\le A^2} b_n\overline{\chi(n)}$.

In the space of functions modulo $q$, each such $\chi$ belongs
to the span of additive frequencies $u/q$ of reduced denominator
$>R$. Indeed at reduced denominator $d$ the additive character
is invariant under multiplication by units equal to $1\bmod d$.
A nonzero Fourier coefficient would force $\chi$ to be trivial
on these units, hence $f\mid d$. This avoids any primitivity
assumption. By orthogonality and Bessel, grouping $b_n$ by
classes modulo $q$,
$$
 A^4\sum_{\chi\bmod q:\ f>R}|L_\chi|^4
 \le\frac{\varphi(q)}q\sum_{u/q\ {\rm retained}}
                     \left|\sum_n b_n e(nu/q)\right|^2 .
$$
Sum over rows. For $S(t)=\sum b_ne(nt)$, cut the circle into
$\lceil A^2\rceil$ equal arcs. On each arc $I$,
$$
 \sup_I|S|^2\le |I|^{-1}\int_I |S|^2+2\int_I |SS'|.
$$
Parseval and Cauchy give a total of $O(A^2\sum |b_n|^2)$ over
the arcs. Multiplying by (2) and dividing by $K A^4$ proves (3).

## 3. Small nonprincipal conductors

For the prime count we also need
$$
       \frac1K\sum_r\sum_{\chi\bmod q:\ 1<f\le R}|L_\chi|^2
                               \ll R^{-\kappa+o(1)} .               \tag{4}
$$
First replace each character by its primitive inducer modulo $f$.
The difference is a sum over $\lambda$ with $(\lambda,q)>1$.
For arbitrary $\xi$ the energy on this set need not be small.
Instead, for fixed $r,f$, bound the square of the sum of absolute
coefficients in each residue class by the count of excluded
indices there times their squared norm. We need only classes
coprime to $f$, so count multiples of primes $\ell\mid q$ outside
$f$. The maximum count is $O_\kappa(A R^{-\kappa}/f+1)$ by CRT.
Character orthogonality, with the normalization $A^{-2}$, gives
$O_\kappa(R^{-\kappa}+f/A)$ for the squared errors at that $r,f$.
There are boundedly many $f$ per row and $R/A\ll R^{-\kappa}$.

Each remaining $f>1$ occurs in $O_\kappa(R^{1-\kappa})$ rows:
take any prime $\ell\mid f$ and use the at most four roots of
$13r^4+2r^2-3\bmod\ell$. Each primitive character induces only one
character modulo a given $q$. Over all $f\le R$, primitive
characters have additive support at fractions with denominator
exactly $f$, by the same argument as for (3). Distinct such
reduced fractions have spacing at least $R^{-2}$. The same
Bessel and arc argument with $\xi$ in place of $b$, degree at
most $A$ and $A\gg R^2$, gives a total normalized second moment
$O(1)$ before row multiplicities. This proves (4).

## 4. Duality and the common set of multipliers

Use $U_\chi(t), X_\chi(t)$ of the
[two row moments](high-limit-rotation.md#3-two-other-moments-and-the-principal-term)
for any bounded input $g$, possibly depending on the row but
independent of $\lambda$. The bounds needed for $0\le t\le5$ are
$$
 \max_\chi |U_\chi(t)|/J\ll1,\qquad
 \sum_{\chi\bmod q}|U_\chi(t)/J|^4
      \ll P^{0.0005+o(1)},\qquad
 \sum_{\chi\bmod q}|X_\chi(t)/(\varphi(q)H)|^2\ll1 .
$$
The fourth bound uses $q/J^2\asymp P^{0.0005}$.
For any row-dependent subset of nonprincipal characters let
$E_r(\lambda)$ denote its contribution to the row sum, before
global normalization. This includes the high projection for
$g=D_P$, since $\operatorname{cond}(\chi^2)>P^{0.3745}$ implies
$f>R$. For $g=\mathbf1_{\rm prime}$ include all nonprincipal
characters. Partial summation gives
$$
 \frac1{AJH}\sum_{\lambda\le A}\xi_\lambda E_r(\lambda)
 =-\int_0^5 \sum_{\chi\ {\rm selected}}
 L_\chi\frac{U_\chi(t)}{J}\frac{X_\chi(t)}{\varphi(q)H}\,dt .
$$
Taking absolute values of these **averages**, then averaging in
$r$, is allowed. Hölder with exponents $4,4,2$ and (3) for $f>R$
costs $P^{0.000125+o(1)}R^{-s/4}=P^{-\delta+o(1)}$.
For $1<f\le R$ use the supremum for the first row polynomial
$U_\chi$, and Cauchy with (4), at cost $R^{-\kappa/2+o(1)}$.
In particular the same bounds hold for the absolute value
after summing the rows. Taking the supremum over the common
vector $\xi$ proves (1) for these errors by duality, since
$KJH\asymp\mathcal M$.

For the principal component, [the prime number theorem in
the row windows](high-limit-rotation.md) gives the contribution
$(2+o(1))M_r/L$ in each row where $(\lambda,q)=1$, since
$q/\varphi(q)=1+o(1)$. Here $L=\log P$. The other rows give zero.
For each fixed $\lambda\le P$, at most $O_\kappa(1)$ prime
divisors exceed $R^\kappa$, and each divides $q$ on only
$O(R^{1-\kappa})$ rows. The omitted row mass is thus uniformly
negligible. This proves (1).
