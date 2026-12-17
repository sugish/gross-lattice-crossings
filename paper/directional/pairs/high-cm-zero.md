# A dual quadratic surface for smooth balanced divisor sums

Here is a different test on the rows from
[the square-root problem](strip-balanced.md). It uses the constant
rounding coefficient $c_r$ and smooth weights on both factors.
The first factor may also be required to be divisible by a specified
small integer. The proof obtains a saving by pooling the rows in
a single quadratic variable on the **dual** side.

This does not prove the signed prime test. The two restrictions on
the weights are discussed at the end.

## 1. Statement

Use $R=P^{1/8}$, $H=R^{1.999}$, the rough rows and the weights
of [the comparison model](strip-balanced-model.md). Write $K$
for the number of rows, so $K\ge R^{1-o(1)}$. For each row put
$q=q(r)$, $s=(n-3q^2)/(4qH)$ and let
$$
 w_r^0(n)=
  \sum_{j,l:\,N(r,j,l)=n} W_1(j/H)W_2(l/H)
   -\mathbf1_{n\equiv3\bmod4}\frac Hq W(s).
$$
The superscript means that the rounding coefficient has been
factored out. For a fixed smooth function $\Phi$ compactly
supported in the positive quadrant, put $UV=P$,
$P^{.27}\le U\le P^{.73}$. Uniformly for odd
$1\le a\le R^{.09}=P^{.01125}$, one has
$$
 \frac1K\sum_r\left|
 \sum_{u,v\ge1}\Phi(au/U,v/V)w_r^0(auv)
 \right|\ll_\Phi \frac{H^2}{a} R^{-\delta}                 \tag{1}
$$
for some $\delta=\delta(\kappa)>0$. The even case vanishes.
Fixed finite sums of separated weights or fixed compact
families with uniformly bounded derivatives are allowed.
In particular one can multiply the sums for the different $a$
by arbitrary $R^{o(1)}$ coefficients and sum over that range of
$a$. Multiplying each row by $c_r$ and using the global
normalization $P/\mathcal M$ gives a power saving relative to $P$.
Indeed $M_r=c_r H^2+O(rH)$, so using the original comparison mass
costs a further power-saving error by the divisor bound.

All estimates below permit losses of $R^{O(\epsilon)+o(1)}$
for an arbitrarily small fixed $\epsilon>0$. We denote such
inequalities by $\lesssim$. In frequency truncations the number
of derivatives used can be chosen after fixing $\epsilon$.
All lengths and frequencies used in the proof are polynomial in
$R$. Write $e(t)=\exp(2\pi i t)$ and $e_d(t)=e(t/d)$.

## 2. A norm on a dual surface

Suppose $M,N\gg1$, $L=\sqrt{MN}$, $\lambda=ZL\ge1$,
$Z=z/\sqrt a$ with $z\ge1$, and $B\ge1$ satisfies
$L\lesssim\sqrt a B$. Let $F$ be smooth on the fixed scaled
box $m\asymp M,n\asymp N, |b|\ll B$ with all derivatives of
order $i$ in the scaled coordinates $\ll_i R^{O((1+i)\epsilon)}$.
Put $c=\pm\sqrt3/2$ and
$$
 A(h)=\sum_{\substack{m,n>0,\ b\in\mathbb Z\\mn+ab^2=h}}
 F(m/M,n/N,b/B)\, e(c Z\sqrt{mn}).
$$
Then
$$
                  \sum_h |A(h)|^2\lesssim Z a^2 L B^2.         \tag{2}
$$

It suffices to separate the $b$ weight smoothly by a Fourier
series. The Fourier modes of the $b$ weight give arbitrary
linear twists, which cost nothing in the following estimate.
In fact one may separate all three variables by Fourier series
on a larger box and restore fixed smooth cutoffs. Modes beyond
$R^{C\epsilon}$ are negligible by integration by parts for a
sufficiently large absolute $C$. The remaining modes only incur
the allowed losses. Parseval now gives
$$
 \int_0^1 |\mathcal F(\alpha)|^2|\mathcal G(a\alpha)|^2\,d\alpha,
$$
where $\mathcal F$ sums $e(c Z\sqrt{mn}+\alpha mn)$ with the
smooth $m,n$ weight and $\mathcal G(\theta)$ sums $e(\theta b^2)$
with the smooth $b$ weight.

Apply Dirichlet approximation to $a\alpha$ with denominators
$s'\le Q_0$, where $Q_0=R^{C'\epsilon}B$ rounded up.
Reducing the corresponding fraction for $\alpha$ gives a cover
by arcs $\alpha=t/s+\beta$, $(t,s)=1$, $s'=s/(s,a)$,
$s\le a Q_0$ and $|\beta|\le1/(a s' Q_0)$. The constant $C'$
can be taken large enough that $|\beta|L^2=o(\lambda)$ by a
power since $L/(aZ)\lesssim B$. We have
$$
 |\mathcal G(a\alpha)|
       \lesssim \frac B{\sqrt{s'}}(1+aB^2|\beta|)^{-1/2}.
$$
To see this bound, complete in $b$ modulo $s'$. The complete
quadratic sums are $\ll\sqrt{s'}$ by a single differencing step.
The rescaled integrals are $\ll(1+aB^2|\beta|)^{-1/2}$ by excluding
the short interval where the phase derivative is small and
integrating by parts elsewhere. Only $O(1+s'/B)$ frequencies
are needed up to the allowed losses, since
$s'aB|\beta|\ll1$.

For $\mathcal F$ apply two-dimensional Poisson summation modulo
$s$. For each dual pair $(m',n')$ the complete sum supplies
$s^{-1}e_s(-\bar t m'n')$ including the Poisson prefactor.
After scaling, the oscillatory integral has an outer factor $L^2$
and phase
$$
 c\lambda\sqrt{xy}+\beta L^2xy-xM m'/s-yN n'/s .
$$
We may suppose $\lambda\ge R^{C''\epsilon}$, since otherwise
$L\lesssim\sqrt a$ and the trivial estimate
$\sum_h|A(h)|^2\lesssim L^4 B$ suffices for (2). Here one uses
$MN=L^2$ and at most two $b$ for each $h,m,n$, or the
triangle inequality in $\ell^2$ over $m,n$.
By first derivatives the only significant terms have
$M m'/s,N n'/s$ of the sign of $c$ and absolute sizes
$\asymp\lambda$. Writing $x=\rho e^v$, $y=\rho e^{-v}$,
the dependence of the phase on $v$ is
$$
 -\rho\left((M m'/s)e^v+(N n'/s)e^{-v}\right).
$$
Its second derivative has magnitude $\asymp\lambda$ on the support.
It localizes to within $R^{O(\epsilon)}\lambda^{-1/2}$ of the
unique critical point, with error smaller than any prescribed
power by integration by parts in dyadic shells. Thus each integral,
including its outer factor, is $\lesssim L^2/\sqrt\lambda$.
On this short range the expression in parentheses equals
$\operatorname{sgn}(c) 2 L\sqrt{m'n'}/s+O(R^{O(\epsilon)})$.
Integrating by parts in $\rho$ restricts the positive integer
$m'n'$ to
$$
 \left|m'n'-\frac{c^2 Z^2s^2}{4}\right|
 \lesssim \frac{Zs^2}{L}(1+|\beta|L^2).
$$
The total length of the interval thus needed is
$\lesssim Zs aB/L$, since $s(1+|\beta|L^2)\lesssim aB$.
Each product has $R^{o(1)}$ factorizations.
Orthogonality in $\bar t\bmod s$, enlarging from units after
taking squares, now gives
$$
 \sum_{t\bmod s}^*|\mathcal F(t/s+\beta)|^2
 \lesssim\frac{L^3}{s Z}
       \left(1+\frac{Zs aB}{L}\right)
       \left(1+\frac{Z aB}{L}\right).
$$
The last factor bounds the number of products in one residue class.
The integrated upper bound for $|\mathcal G|^2$ on the arc costs
$\lesssim1/(a s')\le1/s$. Summing first over reduced residues,
then over $s$, yields
$$
 \lesssim\frac{L^3}{Z}
       \left(1+\frac{Z aB}{L}\right)^2
 \lesssim Z a^2 L B^2 ,
$$
because $L\lesssim\sqrt a B\le Z aB$. This proves (2).

## 3. Dualization of a row

First omit the rows with $g=(a,q)>1$. The condition $a\mid N$
implies $g\mid j^2$, leaving $O(H/\sqrt g)$ choices for $j$.
For each, $l$ is in one class modulo $a/g$ since $(a/g,q/g)=1$,
so there are $O(Hg/a)$ choices. This bounds the actual row by
$\lesssim H^2\sqrt g/a$ using the divisor bound. The comparison
costs $\lesssim H^2/a$ by counting multiples of $a$ in the window.
For fixed $g\mid a$ there are $\lesssim R/g$ such rows by simple
lifting for the quartic as in Section 4, using $g\le R^{.09}$.
As $g>R^\kappa$, the loss in the average saves a fixed power.

On the support $n=auv$ the actual condition on $l$ is equivalent
to $n\equiv3\bmod4$ and $n+4j^2\equiv0\bmod q$, with weight
$W_1(j/H)W_2(j/H-s-j^2/(qH))$. Replace $W_2$ by $W_2(j/H-s)$.
The error is $\lesssim H^3/q$ by counting the $O(H^2)$ inputs
in slightly enlarged intervals with the divisor bound. Replacing
the congruence by $1/q$ now produces the comparison to negligible
error by smooth summation in $j$. Expand the difference in additive
characters, grouped by their exact denominator $d\mid q$, $d>1$,
each with factor $1/q$.

Fix one of the pairs of classes $u\equiv u_0,v\equiv v_0\bmod4$ with
$a u_0v_0\equiv3\bmod4$. Apply Poisson in $u,v,j$ with periods
$4d,4d,d$ respectively, using frequencies $m,n,b$ in this order.
For a primitive additive numerator $t\bmod d$ the complete
sum in $u,v$ is
$$
 d\,e_4((m u_0+n v_0)\bar d)
       e_d(-\overline{16a t}\,mn)
$$
by CRT and linear orthogonality. The $j$ sum contributes
$\epsilon_d\sqrt d\,(\frac td)e_d(-\overline{16t}\,b^2)$
by quadratic completion, with $|\epsilon_d|=1$.
Thus put
$$
 C_d(h)=\frac1{\sqrt d}\sum_{t\bmod d}^*
          \left(\frac td\right)e_d(-\overline{16a t}\,h),
 \qquad h=mn+ab^2 .
$$
Writing $d=d_1d_2^2$ with $d_1$ squarefree, one has
$$
 |C_d(h)|\le
 \sum_{\substack{e\mid\operatorname{rad}(d_2)\\(e,d_1)=1}}
 \frac{d_2}e\,\mathbf1_{d_2^2/e\mid h}.
                                                               \tag{3}
$$
Indeed after inverting $t$, exclude multiples of the primes
of $d_2$ outside $d_1$ by inclusion-exclusion. The term for $e$
is, up to a constant of modulus one, the indicated summand
times $(\frac{h/(d_2^2/e)}{d_1})$, by a primitive Gauss sum
after summing lifts. This covers $d_1=1$ as well.
It follows from Cauchy over $e$ and counting multiples that
$\sum_{1\le h\le J}|C_d(h)|^2\lesssim J$ for any $J\ge1$.

Set $z=q/d$, $Z=z/\sqrt a$, $B=d/H$. Use coordinates
$x=au/U$, $s=(auv-3q^2)/(4qH)$, $w=j/H$. The Jacobian is
$4qH^2/(ax)$. The contribution divided by $H^2/a$ is precisely
$$
 \frac{\epsilon_d}{4d}\sum_{m,n,b}
   e_4((m u_0+n v_0)\bar d)\,C_d(mn+ab^2)\,\mathcal I(m,n,b),
                                                               \tag{4}
$$
where $\mathcal I$ integrates a smooth compactly supported amplitude
$$
 x^{-1}\Phi\left(x,\frac{3q^2+4qHs}{P x}\right)
       W_1(w)W_2(w-s)
$$
against the phase
$$
 -\frac{m Ux}{4ad}
 -\frac{n(3q^2+4qHs)}{4d U x}
 -\frac{b w}B .
$$
The $w,s$ transforms, followed by first derivatives in $x$,
restrict the frequencies to
$$
 |b|\lesssim B,\quad |n|\lesssim B U/q,\quad
 |m|\lesssim a B q/U .
$$
For the last bound before applying the $x$ derivative one should
allow $ad/U$, which is smaller than $aBq/U$.
As elsewhere, frequency ranges in terms of $\lesssim$ are
enlarged by small powers $R^{C\epsilon}$.

If $mn=0$, the $x$ derivative leaves at most
$\lesssim1+ad/U+dU/q^2$ pairs. By (3), nonzero $b$ contribute
$\lesssim B$ in absolute sum since $d_2^2/e\mid ab^2$
forces $d_2\mid b$ by $(a,q)=1$. At $b=0$ use $|C_d(0)|\le\sqrt d$.
Thus the cost in (4) is
$$
 \lesssim (1/d+a/U+U/q^2)(B+\sqrt d),
$$
which saves a fixed power since $d\ge R^\kappa$.

For $mn\ne0$ put $|m|\asymp M$, $|n|\asymp N$, $L=\sqrt{MN}$.
When $ZL\lesssim1$, we have $d\gtrsim q/\sqrt a$ and
$|mn|\lesssim a$. For each fixed $m,n$ use Cauchy in $b$
and (3) over $0<|h|\lesssim a B^2$ with at most two $b$ for
each $h$. The cost is $\lesssim\sqrt a B^{3/2}$, with
$O(\sqrt d)$ extra for $h=0$. Multiplying by $a/d$ still
saves a power.

In the remaining range, the first derivatives in $x$ require
$m,n$ of the same sign, with
$|m| U/(ad)\asymp |n|q^2/(dU)\asymp ZL$.
In particular $L\lesssim\sqrt a B$. When $B<1$ take
$B_+=\max(1,B)$ instead of $B$ as the support bound in (2).
For $B$ smaller than $R^{-C\epsilon}$ with $C$ sufficiently large,
only $b=0$ is needed, so a fixed cutoff at that integer suffices
and no derivatives of a narrow weight are needed.
The integral then has form
$$
 \mathcal I(m,n,b)
   =(ZL)^{-1/2}\,
       e\left(-\operatorname{sgn}(m)\frac{\sqrt3}2 Z\sqrt{mn}\right)
       F\left(\frac{|m|}M,\frac{|n|}N,\frac bB\right)
                                                               \tag{5}
$$
with the scaled derivative bounds of (2), using smooth dyadic
partitions. More precisely these bounds hold also after any fixed
number of derivatives in $q/R^4$ with $z=q/d$ held fixed.
For this assertion scale $b$ by a fixed length $\asymp R^4/(zH)$
independent of the row, enlarged by $R^{C\epsilon}$ for truncation.
Indeed put $x=(q/U)\sqrt{3a|n/m|}\exp(v)$. The first two
terms of the phase at $s=0$ become
$-\operatorname{sgn}(m)(\sqrt3/2) Z\sqrt{mn}\cosh(v)$
and the $s,w$ terms have bounded scaled derivatives up to allowed
losses. For $|v|\le R^{C\epsilon}/\sqrt{ZL}$, extracting the stated
exponential leaves phase derivatives in the parameters bounded by
$O_i(R^{O(i\epsilon)})$, since $\cosh(v)-1\ll v^2$. Outside
this interval repeated integration by parts in dyadic shells
absorbs any fixed number of derivatives. This proves (5) without
requiring an asymptotic expansion. The mod-four phase in (4) is
handled by splitting into classes for $d$ and inserting its twists
in the dual $m,n$ sum. In the proof of (2) these twists would
shift the dual Poisson indices by fixed fractions. Equivalently,
split $\alpha$ into the same arcs and complete modulo $4s$.
Then Poisson frequencies are $m'/(4s),n'/(4s)$ with
$m'\equiv m_0s,n'\equiv n_0s\bmod4$ for fixed twists
$e_4(-m m_0-n n_0)$, using negative signs in the transform
and positive signs in the complete sum. The orthogonality step uses
$((m'-m_0s)/4)((n'-n_0s)/4)\bmod s$. A fixed residue here
forces $m'n'$ into one class modulo $s$ by multiplication by
$16$. Therefore the same bound holds, including for even $s$.

Grouping by $h$ in (4), applying (2), and using Cauchy with
$\sum_{1\le h\lesssim a B_+^2}|C_d(h)|^2\lesssim a B_+^2$ gives
$$
       \lesssim\frac{a^{3/2}B_+^2}{d}
               \ll \frac{R^{.137}}z+\frac{R^{.135}}d .          \tag{6}
$$
Here $B_+=\max(1,B)$ throughout, and $d\gtrsim H/\sqrt a$
since $L\gg1$. This suffices for $z\ge R^{.14}$ by the divisor bound.
For smaller $z$ we keep this calculation but first average the
$C_d$ over the rows.

## 4. The average across rows

Fix $z<R^{.14}$ and retain rows with $z\mid q$ and $(a,q)=1$. Set
$J_0=C a(R^4/(zH))^2 R^{C'\epsilon}$ large enough for
the common range of $h$ in (5). For arbitrary complex coefficients
$\gamma_r$ of modulus at most one, we claim that
$$
 \sum_{1\le h\le J_0}
       \left|\sum_{r:z\mid q}\gamma_r C_{q/z}(h)\right|^2
     \lesssim R^{2-.28}J_0 .                                   \tag{7}
$$
Write $d=q/z,d'=q'/z$ and $G=(d,d')$. The number of pairs of rows with
$G\ge R^{.28}$ is $\lesssim R^{2-.28}$. Indeed, for fixed
$r$ choose a divisor $w\mid q$ above the threshold that also
divides $q'$. The polynomial $13x^4+2x^2-3$ has at most
$4^{\omega(w)}$ roots modulo $w$ by simple lifting, since all
prime factors exceed $R^\kappa$ and the polynomial has no repeated
root over $\mathbb Q$. Each root costs $O(R/w+1)$ choices.
Use Cauchy and (3) for these exceptional pairs.
The same divisor count with weight $w$ on each common divisor
$w<R^{.28}$ gives
$$
                \sum_{r,r':\,G<R^{.28}} G\lesssim R^2 .
$$

Suppose $G<R^{.28}$. Write $D=d_2d_2'$. For $D\ge R^{.28}$ use (3)
twice and count multiples of the lcm of $d_2^2/e,d_2'^2/e'$.
The absolute cross sum is
$\lesssim J_0G/D\ll J_0 G R^{-.28}$, sufficient after averaging.
For smaller $D$ first fix the two divisors $e,e'$ and
write $h=w j$ where $w$ is this lcm. The product of the two
quadratic characters in the exact expansion preceding (3)
is either zero or a constant times
$$
 \left(\frac{j}{M_*}\right)\mathbf1_{(j,g_*)=1},
 \qquad
 g_*=(d_1,d_1'),\qquad
 M_*=d_1d_1'/g_*^2 .
$$
Here $M_*$ is odd squarefree, coprime to $g_*$, and
$M_*\asymp R^8/(z^2D^2g_*^2)\gg R^{6.6}$.
Inclusion-exclusion over $g_*$ leaves initial intervals of length
$J\gg J_0/(D^2g_*)\gg R^{2.882}$ and $J\lesssim R^{4.092}$.

For clarity, the short-sum bound needed on these intervals follows
from the [shift argument](strip-character-order.md#small-cubefull-part).
Use $B_*=\lfloor M_*^{1/4}\rfloor$,
$A_*=\lfloor J R^{-.28}/B_*\rfloor$.
Average shifts by products $uv$ with $1\le u\le A_*$ coprime
to $M_*$ and $1\le v\le B_*$. The relative endpoint error is
$O(R^{-.28})$. If $m_t$ counts $j/u=t\bmod M_*$ then
$\sum m_t^2\lesssim J A_*$ by counting $j u'=j'u$, since
$JA_*\lesssim R^{8.184-.28-1.65}=o(M_*)$. For $\chi=(\frac{\cdot}{M_*})$, the fourth
moment of $\sum_{v\le B_*}\chi(t+v)$ over $t\bmod M_*$
is $\lesssim M_* B_*^2+\sqrt{M_*}B_*^4$. This is the
same singleton proof as the linked eighth moment, with four
shifts and no additive twists. A tuple without a singleton costs
$M_*$, and at a singleton the local Weil bound applies except
at primes dividing a difference. Summing the product of the
three gcd losses by divisor bounds costs $B_*^{3+o(1)}$
after fixing that singleton. Hölder now bounds the relative
fourth power, apart from the endpoints, by
$$
 \lesssim \frac{M_*/B_*^2+\sqrt{M_*}}{JA_*}
 \ll \frac{R^{.28} M_*^{3/4}}{J^2}
 \ll R^{-2.004+.28}z^{5/2}D^{5/2}g_*^{1/2}.
$$
This is at most $O(R^{-1.234}D^{5/2})$ by the bounds for
$z$ and $g_*$. After the fourth root and inclusion of the endpoint
error the relative bound is $\lesssim R^{-.28}D^{5/8}$.
The trivial interval bounds with all factors of (3) restored
sum to $\lesssim J_0G/D$ as above. Thus the remaining cross sums
are $\lesssim J_0 G R^{-.28}$. Averaging $G$ proves (7).

In (4)–(5) first choose unit scalars to sum absolute row errors,
and split by $d\bmod4$. The factor $1/d$ varies smoothly at
fixed $z$, and so do the coefficients of $A(h)$ as functions of
$q/R^4$ by (5). Separate that single real parameter by Fourier
series on a fixed larger compact interval with a smooth cutoff.
Only $R^{O(\epsilon)}$ modes are needed, and their $m,n,b$
weights still have the derivative bounds of (2). Thus each
mode uses *one common vector* $A(h)$, so (7) and Cauchy replace
(6) for the row average by
$$
 \lesssim R^{-.14}\frac{R^{.137}}z .
$$
Summing over the small positive integers $z$ costs at most a
logarithm. Combined with the earlier estimates, this proves (1).

## 5. A maximal Type I₂ consequence

For some $\delta'>0$ the following holds for the same unrounded
weights, with all intervals arbitrary and $a,u,v$ positive.
$$
 \frac1K\sum_r\sum_{a\le P^{.01125}}
  \max_{I,J,\mathcal L}
  \left|\sum_{\substack{u\in I,\,v\in J\\auv\in\mathcal L}}
                       w_r^0(auv)\right|
        \ll H^2 R^{-\delta'} .                                 \tag{8}
$$
In particular taking both factor intervals unrestricted tests
$\sum_{n\in\mathcal L,\,a\mid n}\tau(n/a)w_r^0(n)$, including
repeated prime factors. The outer sum allows arbitrary bounded
coefficients of $a$ by the triangle inequality.

For $au<P^{.27}$ use the [constant-mode divisor bound](strip-typei-zero.md)
at modulus $au$, since the remaining $v$ lie in an interval.
For $au>P^{.73}$ we have $v\le 2P^{.27}$, so use it at modulus
$av\le2P^{.28125}$ with $u$ in an interval. The multiplicity of
either modulus is bounded by its divisor count. The unrounded
comparison mass in that bound equals $H^2$ to arbitrary power
accuracy by smooth summation.

For $P^{.27}\le au\le P^{.73}$ split $au$ into dyadic intervals
starting at $P^{.27}$ and allow a truncated final interval.
Use (1) on each block, with an additional smooth factor in $s$.
In both the actual term and the comparison this just multiplies
the original weight at the value of $s$ for the current product.
In (4) it introduces a factor in the $s$ integral only. The
argument also allows derivatives of order $i$ of the added
weights in each of $au/U,v/V,s$ bounded by $O_i(R^{\rho i})$
for sufficiently small fixed $\rho>0$. This follows with the
same strict power margins by taking $\rho$ sufficiently small
relative to $\epsilon$ in the proof. The bound is uniform over
such weights with common derivative constants and compact supports.

In these three scaled coordinates use a smooth nonnegative
partition of unity of mesh $R^{-\rho}$ on the fixed box of
interest. There are $O(R^{3\rho})$ cells, independent of the
row in scaled coordinates. Sum the absolute errors of the full
cells. By (1) this still saves a power after averaging over rows,
summing over $a$ with weight $1/a$, and summing dyadic blocks,
on choosing $\rho$ sufficiently small. For boundary cells use
positivity separately on the two sequences. Their combined cost
is at most the same full-cell errors plus twice the comparison
mass in the boundary layers. This works even when the layers
are selected separately for each row and $a$.

The comparison mass in each layer is $O(H^2R^{-\rho}/a)$.
For a cut on $au/U$ or $v/V$, first count that variable in a
strip of relative width $O(R^{-\rho})$, then bound the number of
partners by $O(qH/U)$ or $O(qH/(aV))$, respectively, and use
the bound $O(H/q)$ for an individual weight. For a cut on $s$
one can count all $u$ and then only $O(R^{-\rho}qH/U)$ partners
per $u$. Rounding to integers is harmless since
$qH/U\gg R^{.159}$ and $qH/(aV)\gg R^{.069}$ throughout these
blocks. Summing these costs proves (8).

## 6. Scope of the estimate

The dual variable $h=mn+ab^2$ is shared over all rows because
the real phase in (5) depends on $z=q/d$, which we fix, and
because $|b|\lesssim d/H$. The proof even allows a linear twist
in $b$ independent of the row. For a nonzero **original**
rounding mode $e(2kj/r)$, however, the dual interval is
$|b-2kd/r|\lesssim d/H$. Already at $z=1$ the centre varies on
scale $R^3$ rather than $R^{2.001}$. The common interval for $h$
then costs a power in (7), larger than the saving proved here.
Moreover the two smooth factors in (1) do not select primes
or Möbius signs. Neither the full rounding test on these
divisor sums nor the large-conductor signed inequality follows.
