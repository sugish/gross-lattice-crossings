# A necessary and sufficient row moment for different determinants

The [mixed-moment proposal](mixed-v20.md#1-an-estimate-that-would-suffice)
takes the positive part of each individual block correlation. Here we
first sum over the second block, including its dual norms, then take a
positive part. The resulting one-sided moment is **equivalent** to
a power saving in [the signed estimate (9)](diagonal-v20.md#6-what-remains).
The equivalence also has a spatial version using congruence counts
and a local correction at small common divisors.

This is a criterion for a second-moment method over integers. The
required saving remains open. We do not assert necessity for a
density-one conclusion on primes.

## 1. Statement

Use the [primitive blocks and parity](diagonal-v20.md#1-parameters-and-coefficients)
with a fixed **nonnegative** smooth compactly supported test. Take
$0<\beta<6/7$, $h\asymp R^{-\beta}$, $H=Rh$, $U=R\sqrt h$,
$T=H^2U$, $N=RU^2$, and $Q=U^2H^\tau$ with
$0<\tau<\min(1/3,\beta/(6(1-\beta)))$. All sums in a row use the
same interval $I$, block family and test. The real inner product is
the [sinc-squared average](mixed-v20.md#1-an-estimate-that-would-suffice)
with total mass one and Fourier cutoff $\Delta=1/(8N)$.

Write $F_C(n)$ for the nonnegative weighted number of vectors for
the block $C$, with $D_C=\det C$. Split its reduced Fourier expansion
into three real sums

$$
 F_C=P_C+M_C+G_C,\qquad
 d\le L,\quad L<d\le Q,\quad d>Q,\qquad L=\lfloor H\rfloor .
$$

The constant belongs to $P_C$. Omit the subscript to sum over $C$.
The row of the actual different-minor correlations and its spatial
alternative are respectively

$$
 r_C=R^2\sum_{D_{C'}\ne D_C}\langle G_C,G_{C'}\rangle,\qquad
 b_C=R^2\langle F_C,F\rangle-\pi_C,\qquad
 \pi_C=R^2\langle P_C,P\rangle.
 \tag{1}
$$

In $b_C$ the full counts include all ordered partners, even $C$
itself. The local term is explicit in Section 2. Set

$$
 B=R^2(Th)^2=T^2H^2,\qquad
 \lambda_C=TH^2+|\pi_C|,\qquad
 f_\lambda(x)=\frac{(x_+)^2}{\lambda+x_+},\qquad
 J(x)=\sum_C f_{\lambda_C}(x_C),\qquad x_+=\max(x,0).
$$

Thus $J$ uses a square on the ordinary row scale and grows linearly
on exceptionally large positive rows. It has the units of $B$.
We have $\sum_C\lambda_C\ll B$ and
$TH^2\le\lambda_C\le TH^2R^{o(1)}$ uniformly.

**Theorem.** For some constant $\delta>0$, uniformly in $I$,
write $E=R^2\|G\|^2$. Then

$$
 \begin{aligned}
 J(r)&\ll E+B R^{-\delta},\\
 E&\ll J(r)+\sqrt{B J(r)}+B R^{-\delta}.
 \end{aligned}
 \tag{2}
$$

The same bounds hold with $b$ in place of $r$. Consequently the
following three conditions are equivalent, up to a change in the
positive exponent $\kappa$:

$$
 \begin{array}{rl}
 \mathrm{(i)}&
  \displaystyle\sum_I\frac{N_I}{(T_Ih_I)^2}\mathcal C_I
       \le O(P^{1-\kappa}),\\[3pt]
 \mathrm{(ii)}&
  \displaystyle\sum_I\frac{N_I}{B_I} J_I(r)
       \ll P^{1-\kappa},\\[3pt]
 \mathrm{(iii)}&
  \displaystyle\sum_I\frac{N_I}{B_I} J_I(b)
       \ll P^{1-\kappa}.
 \end{array}
 \tag{3}
$$

Here $P$ in $P^{1-\kappa}$ is the dyadic prime parameter. The
polynomial $P(n)$ is always local to $I$. The bound in (i) is
one-sided. In (ii) and (iii) one can use the common threshold $TH^2$
instead of $\lambda_C$ since the loss is subpolynomial. Equivalently,
with $y_C=x_C/(TH^2)$, the normalized moment for this common threshold
is exactly

$$
 \frac1T\sum_C \frac{(y_C)_+^2}{1+(y_C)_+}.
 \tag{4}
$$

In particular the criterion does not require a power saving on every
row or interval.

## 2. The small-divisor correction and the discarded ranges

All denominators of labels from any one block are at most
$D_C=(1+o(1))R^2$. Distinct fractions, one with denominator at most
$L$, have circular distance at least $1/(L\max_C D_C)>\Delta$,
since $N=R^2H$. Thus every low label is orthogonal to **every**
distinct label from any block. With $A_C(j/d)$ as in the
[denominator reduction](diagonal-v20.md#1-parameters-and-coefficients),
this gives the exact formula

$$
 \pi_C= R^2\Re\sum_{C'}
 \sum_{\substack{d\mid\gcd(D_C,D_{C'})\\ d\le L}}
 \sum_{j\bmod d}^{*}
 A_C(j/d)\overline{A_{C'}(j/d)} .
 \tag{5}
$$

At $d=1$ use a single zero numerator. Equivalently compute the inner
sum over $j$ by inserting the two weighted vector counts and the
Ramanujan sum at $\overline{2}(Q_C(v)-Q_{C'}(v'))$, with denominator
$D_C D_{C'}$ outside. In particular the spatial alternative only
subtracts local corrections from common divisors. The full products
in (1) are ordinary products of congruence counts averaged over all
integers with the same sinc weight.

For $d\le L$ the leading normalized Gauss sum and the error in
[the parity calculation](return-haar-v19.md#3-the-high-frequencies-including-nonsquarefree-minors)
give $|A_C(j/d)|\ll h/\sqrt d$. Indeed Poisson summation in each
parity-residue class has relative error $O_A((d/U)^A)$ on the
$U^2/D_C$ scale, for every fixed $A$, and $L/U\le\sqrt h$.
The factor $U^2/D_C$ can be kept exact. If $T_d$ counts blocks with
$d\mid D_C$, then $T_d\ll T\,\tau_0(d)/d$, where $\tau_0$ counts
positive divisors. For each $a,u$ there are at most
$O(1+H\gcd(a,d)/d)$ choices of $b$, and
$\sum_a\gcd(a,d)\ll H\tau_0(d)$ by summing over divisors of
$d\le H$. Hence

$$
 |\pi_C|\ll H^2\sum_{d\mid D_C,\ d\le L} T_d
       \le TH^2 R^{o(1)},\qquad
 \sum_C |\pi_C|\ll H^2\sum_{d\le L}T_d^2\ll B .
 \tag{6}
$$

The last series uses $\sum_{d\ge1}\tau_0(d)^2/d^2<\infty$.
This proves the claims about the thresholds. It also gives
$R^2\|P\|^2=\sum_C\pi_C\ll B$.

Two power-saving estimates will be used. For some $\gamma>0$,

$$
 \sup_{|\sigma_C|\le1} R^2\left\|\sum_C\sigma_C M_C\right\|^2
 \ll B R^{-\gamma},\qquad
 R^2\sum_{D_C=D_{C'}} |\langle G_C,G_{C'}\rangle|
 \ll B R^{-\gamma}.
 \tag{7}
$$

For the first one, the argument of
[Section 5 of the denominator reduction](diagonal-v20.md#5-removing-every-repeated-fraction)
from $L$ to $U$ costs $O(R^{o(1)}/H)$ after division by $B$.
From $U$ to $Q$ the normalized cost is
$O(R^{o(1)}H^{3\tau-1}(1+H^2/U))$. Both arguments take norms or
absolute values before adding block bounds, so arbitrary real
multipliers $|\sigma_C|\le1$ preserve them. The second bound follows
from $\|G_C\|^2\le hR^{o(1)}$ by the
[one-block collision bound](diagonal-v20.md#2-square-collisions-without-a-squarefree-restriction)
and orthogonality at a single minor, followed by
$\sum_D m_D^2\le(T+H^4)R^{o(1)}$. Its cost relative to $B$ is
$O(R^{o(1)}((Th)^{-1}+H^{-2}))$, a power saving for $\beta<6/7$.
This bound uses absolute values even for coincident minors.

## 3. Why a positive-part estimate is necessary

Here is the basic finite inequality. If $\lambda>0$ and
$0\le t\le1$, then

$$
 f_\lambda(x)=\max_{0\le t\le1}
       \left((2t-t^2)x-\lambda t^2\right).
 \tag{8}
$$

For $x\le0$ take $t=0$. Otherwise complete the square, taking
$t=x/(\lambda+x)$. Consequently $f_\lambda$ is nondecreasing and
$1$-Lipschitz, since $0\le2t-t^2\le1$. A second scalar inequality is

$$
 x_+\le f_\lambda(x)+\sqrt{\lambda f_\lambda(x)} .
 \tag{9}
$$

Indeed $x_+-f_\lambda(x)=\lambda x_+/(\lambda+x_+)$, whose square
is at most $\lambda f_\lambda(x)$.

Put $Z=F-P=G+M$ and $E_Z=R^2\|Z\|^2$. Low-frequency orthogonality
gives $b_C=R^2\langle F_C,Z\rangle$ and $\sum_C b_C=E_Z$.
We claim

$$
 J(b)\le E_Z\le J(b)+\sqrt{J(b)\sum_C\lambda_C}.
 \tag{10}
$$

For the upper bound sum (9) and apply Cauchy–Schwarz. For the lower
bound take any $0\le t_C\le1$, and write $A=\sum_C t_C F_C$,
$A_2=\sum_C t_C^2 F_C$. Pointwise $A^2\le F A_2$ by Cauchy–Schwarz
with the nonnegative weights $F_C(n)$. Thus

$$
 \begin{aligned}
 \sum_C ((2t_C-t_C^2)b_C-\lambda_C t_C^2)
 &\le 2R^2\langle A,Z\rangle-R^2\langle A_2,F\rangle\\
 &\le R^2(2\langle A,Z\rangle-\|A\|^2)
 \le E_Z .
 \end{aligned}
$$

The first step uses
$b_C+\lambda_C\ge b_C+\pi_C=R^2\langle F_C,F\rangle$.
Now maximize each summand separately using (8).
No lower bound on individual $\pi_C$ and no independence of blocks
are needed. This is the step where positivity of the full counts
is essential.

## 4. Returning to the actual high frequencies

We must account for $M_C$ even though the required statistic is
one-sided. In general $M_C$ and $G_{C'}$ need not be orthogonal.
Instead the following comparison holds:

$$
 \sum_C |r_C-b_C|
 \ll B R^{-\gamma/2}+R^{-\gamma/2}\sqrt{BE}
 \tag{11}
$$

Indeed, restoring all equal-minor terms in $r$ costs $O(BR^{-\gamma})$
by (7). Now

$$
 b_C-R^2\langle G_C,G\rangle
   =R^2\langle M_C,G\rangle+R^2\langle F_C,M\rangle .
$$

For the first term take the sign of the inner product as the
multiplier in (7). For the second use
$\sum_C|\langle F_C,M\rangle|\le\langle F,|M|\rangle
\le\|F\|\|M\|$ and $R\|F\|\ll\sqrt B+\sqrt E$ by (6)–(7).
This proves (11).

By (7), $E_Z\le2E+O(BR^{-\gamma})$. Since $J$ is $1$-Lipschitz
in the sum of absolute row differences, (10), (11) and Young's
inequality give the first inequality in (2). For the other direction,
$\sum_C r_C$ differs from $E$ by $O(BR^{-\gamma})$, so apply (9)
directly to $r$ and use (6). For $b$, use (10) and
$E\le 2E_Z+O(BR^{-\gamma})$. This proves (2).

Finally $\sum_C r_C=R^2\mathcal C_I$ by construction, and
$\sum_I N_I\ll P$. Multiply (2) by $N_I/B_I$ and sum, using
Cauchy–Schwarz on the square-root term. For example, a saving
$P^{-\kappa}$ for (ii) gives a saving $P^{-\kappa/2}$ for the
square-root term after normalization. The local error terms also
save powers since $R\asymp P^{1/3}$. This proves (3).
The same reasoning gives another equivalent condition with
$\sum_C (r_C)_+$, or even $\sum_C |r_C|$, in place of $J_I(r)$.
For the latter, use
$\sum_C |r_C|=2\sum_C(r_C)_+-\sum_C r_C$
and $\sum_C r_C\ge-O(BR^{-\gamma})$.

## 5. The required order of averaging

The actual row admits a formula involving both dual norms, even
when the leading minors have square factors. For a retained label
$j/d$ of $C$, put $k=D_C/d$ and choose an integral vector $e_0$
with $A_0=Q_C(e_0)$ a unit modulo $D_C$. Write
$s_C(w)=e_0^t(\operatorname{adj} C)w$ and
$r_w=\overline{2A_0}s_C(w)\bmod D_C$.
The [parity Poisson expansion](return-haar-v19.md#3-the-high-frequencies-including-nonsquarefree-minors)
has the form

$$
 A_C(j/d)=\frac{\zeta_{C,j,d}}{\sqrt d}
        \sum_{m\bmod d} B_{C,d}(m)e_d(-\overline{2j}m),\qquad
 B_{C,d}(m)=\sum_{\substack{k\mid r_w\\
                   A_0(r_w/k)^2\equiv m\bmod d}} W_C(w).
 \tag{12}
$$

Here $\zeta$ is the unit phase of the normalized quadratic Gauss
sum and $W_C(w)$ is the parity-signed Poisson weight in the cited
expansion. In particular the weight is independent of $j$ and
absolutely summable in $w$. Division by $k$ in (12) takes place in
the integers before reduction, with no inverse of $k$ required
modulo $d$. The identity
$Q_C(w)\equiv4A_0 r_w^2\bmod D_C$ explains the dual norm index.

For $\theta=j/d$ and $\theta'=j'/d'$ put

$$
 K(\theta,\theta')=
 e(n_0(\theta-\theta'))(1-\|\theta-\theta'\|/\Delta)_+,
 \quad
 V_C(j,d;m)=\zeta_{C,j,d} B_{C,d}(m)e_d(-\overline{2j}m)/\sqrt d .
$$

Then the quantity tested in (4) is exactly

$$
 y_C=\frac{1}{T h^2}\Re
 \sum_{D_{C'}\ne D_C}
 \sum_{\substack{d\mid D_C,\ d'\mid D_{C'}\\d,d'>Q}}
 \sum_{j\bmod d,\,j'\bmod d'}^{*}
 \sum_{m\bmod d,\,m'\bmod d'}
 K(\theta,\theta') V_C(j,d;m)\overline{V_{C'}(j',d';m')}.
 \tag{13}
$$

Here the star imposes both unit conditions. In particular, the
real positive part is taken **after** both norm sums, all lifts of
each gap, and all partner determinants. At that stage it costs no
power-saving equivalence. Moving it inside any of these sums would
require a new argument. Equations (3) and (13) allow a test by
one multiplier per first block via (8), with no independent choice
of a multiplier for each pair.

For comparison, the [pairwise bound](mixed-v20.md#1-an-estimate-that-would-suffice)
would imply $\sum_C(r_C)_+\lesssim T^2\sqrt U=B/\sqrt{Th}$.
The shared-entry obstruction from
[three distinct diagonal entries](three-diagonals-v20.md#1-statement-and-normalization)
has total signed mass at least a constant times $R^2Th=B/(Th)$
on its selected pairs. This alone cannot contradict (3) for fixed
$\beta<6/7$. It gives no lower bound for a row after its other
partners have been included.

## 6. Sharp growth for a positivity argument

Here is a finite example delimiting what can follow from positivity,
one-block sizes and orthogonal projection alone. **It is not a family
of determinant congruences.** In this abstract setting the linear
growth of (4) on large rows cannot be replaced by any fixed power
strictly larger than one.

Use the scales $\beta=5/6$, $R=n^{12}$, $h=n^{-10}$, $H=n^2$,
$U=n^7$, $T=n^{11}$, so $Th=n$. Give $T$ labels different formal
minors and let $F_i$ be Bernoulli variables of probability $h$ on
a finite product space. Make the first $s=\lfloor n^{6-\varepsilon}\rfloor$
variables identical, with the others independent of that cluster and
one another. Project onto constants, so $P_i=h$, $M_i=0$,
$G_i=F_i-h$. This gives $\|G_i\|^2=h(1-h)$, the natural one-block
bound. For $0<\varepsilon<1$,

$$
 \frac{R^2\|\sum_i G_i\|^2}{B}
   =\frac{(T+s(s-1))h(1-h)}{(Th)^2}
   \ll n^{-1}+n^{-2\varepsilon}.
$$

But $y_i=r_i/(TH^2)$ is $(s-1)(1-h)/(Th)$ on the cluster and zero
elsewhere. For every $\eta>0$,

$$
 \frac1T\sum_i(y_i)_+^{1+\eta}
   \asymp n^{5\eta-(2+\eta)\varepsilon},
$$

which diverges for a sufficiently small fixed $\varepsilon>0$.
In contrast (4) is of order $n^{-2\varepsilon}$. Even a weight
of $1+H$ on every pair would leave the proposed pairwise second
moment, relative to $T^2U$, of order
$s^2 U^3/(H T^2)\asymp n^{9-2\varepsilon}$. Thus any proof
of the stronger pairwise estimate must exploit arithmetic information
beyond these size and positivity properties. Its validity for the
actual determinant blocks is unresolved.

## 7. Comparisons

- The scalar profile resembles triangular discrimination
  ([Sason and Verdú, equations (59)–(62)](https://arxiv.org/pdf/1508.00335#page=10)),
  which uses $(t-1)^2/(t+1)$ for probability densities. Here the
  row can be signed, the local correction need not be positive, and
  no normalization to a pair of probability distributions is needed.
  Inequalities (8)–(10) use only elementary squares.
- [Baier, Hypothesis 1.1](https://arxiv.org/pdf/2609.21195#page=2)
  concerns short Salié sums. The
  [fixed-norm estimate in the return calculation](cross-v20.md#5-conditional-estimate-for-separated-frequencies)
  would still leave an absolute sum over norms and blocks if used
  term by term. Formula (13) instead specifies a simultaneous
  average. No short Salié sum hypothesis is used in (2).
- The [equal-minor calculation](equal-minors-v20.md)
  identifies a leading diagonal in a more restricted parameter
  range. The equivalence here uses the upper bound in (7) only
  and includes every primitive block. It makes no assertion of
  literature priority.

## 8. Formal scope

[JointMoment.lean](../../lean/GrossCrossings/Directional/JointMoment.lean)
checks the optimizing parameter in (8), its variational bound, the
one-sided Lipschitz estimate and (9). For a **finite** sample with
nonnegative weights, the theorem `contraction` proves the left side
of (10) given the row identities and the threshold inequalities.
Apply it with sample weights including the factor $R^2$.
The theorem `row_reverse` proves the upper bound for the sum of
arbitrary real rows. Identifying that sum with $E_Z$ uses the
orthogonality in Section 2.

The infinite sinc average in this note is absolutely convergent
for each fixed scale. Its summands involve bounded periodic functions
and a summable weight. The passage to this average, the decomposition
and analytic estimates, the comparison of power savings, and the
example in Section 6 are paper arguments.

## 9. Evaluating the spatial correction, uniformly in the first block

For the **full family of primitive blocks in the box**, the local
baseline in (1) simplifies further. Let $c_\phi=\tfrac14\int\phi$
and $c_{\Omega}=|\Omega|/(7\zeta(3))$. For odd $d$ define

$$
 \rho(d)=\frac1d\prod_{\ell\mid d,\ \ell\ {\rm prime}}
             \frac{1-\ell^{-2}}{1-\ell^{-3}},\qquad
 \mathcal A(D)=\sum_{s^2\mid D}
           \frac{\varphi(s^2)}{s^2}\rho(s^2),
$$

where $\varphi$ is Euler's totient. The multiplier $\mathcal A(D)$
is multiplicative, equals one at squarefree $D$, and lies between
$1$ and $\zeta(2)$ for all odd $D$. Write $\sigma_{C,C'}$ for the
[common-divisor density](positions-v21.md#1-the-count-and-its-local-density),
defined by the same formula also for $D_C=D_{C'}$.

**Proposition.** For some $\delta_0>0$, uniformly in $C$,

$$
 \frac{\pi_C}{TH^2}
 =\frac{c_\phi^2}{T}\sum_{C'}\sigma_{C,C'}
    +O(R^{-\delta_0})
 =c_\phi^2 c_{\Omega}\,\mathcal A(D_C)
    +O(R^{-\delta_0}).
 \tag{14}
$$

Thus the thresholds in (2) are comparable to $TH^2$ with fixed
constants. The square factors of the **first** determinant affect a
row even after averaging over all partners.

**Proof.** For odd $d\mid D_C$ set
$g_C(j,d)=d^{-2}\sum_{v\bmod d} e_d(jQ_C(v)/2)$, where
$Q_C(v)/2$ is integral. It is the normalized one-variable quadratic
Gauss sum with coefficient $j\overline{2A_0}$ as in (12). In
particular $g_C(0,1)=1$ and $|g_C(j,d)|=d^{-1/2}$ for units.
Define

$$
 a_d(C,C')=\sum_{j\bmod d}^{*}g_C(j,d)\overline{g_{C'}(j,d)}
 \qquad(d\mid D_C,\ d\mid D_{C'}).
$$

Then $|a_d|\le1$ and orthogonality gives
$\sigma_{C,C'}=\sum_{d\mid\gcd(D_C,D_{C'})}a_d(C,C')$.
The Poisson estimate used in (6) gives
$A_C(j/d)=(U^2/D_C)c_\phi g_C(j,d)+O_J(h R^{-J})$
for $d\le L$ and any fixed $J$, uniformly. Since
$U^2/D_C=h(1+O(h))$, substituting in (5) gives the first equality
of (14) with the common divisors truncated at $L$, with error
$O(hR^{o(1)})$ after normalization.

For every $d$ the block bound
$T_d\ll(T/d+T/H)\tau_0(d)$ follows by the same progression count as
in Section 2, now using $\sum_a\gcd(a,d)\ll(H+d)\tau_0(d)$.
Consequently for any $1\le z\le H$ the total absolute cost of
$d>z$ in the local density sum, after division by $T$, is at most

$$
 T^{-1}\sum_{d\mid D_C,\ d>z}T_d
 \le (z^{-1}+H^{-1})R^{o(1)} .
 \tag{15}
$$

This proves the first equality without truncation. Take
$z=Y=R^\epsilon$ with $0<\epsilon<(1-\beta)/10$.

For a fixed $d\le z$ dividing $D_C$, average
$\mathbf1_{d\mid D_{C'}}a_d(C,C')$ over primitive partners,
interpreting the term as zero when its divisor condition fails.
If $d$ is not square, multiplication of the partner's three entries
by a unit of Jacobi symbol $-1$ modulo $d$ negates the Gauss sum
and permutes the locally primitive singular residues. Its complete
average vanishes. If $d$ is square, quadratic Gauss summation at
even prime-power exponents gives $g_{C'}(j,d)=d^{-1/2}$, independent
of the unit coefficient, and likewise for $C$. Thus
$a_d(C,C')=\varphi(d)/d$ in this case.

The conditional fraction of locally primitive triples with
$\ell^k\mid D_{C'}$ at an odd prime $\ell$ is
$(\ell^2-1)(\ell^3-1)^{-1}\ell^{-(k-1)}$. In fact, a nonzero
singular symmetric binary matrix over $\mathbb F_\ell$ has rank
one, giving $(\ell+1)(\ell-1)$ choices. At such a triple the
gradient $(b',a',-2u')$ does not vanish modulo $\ell$, so at each
further digit exactly one linear condition is imposed on the
three lifts. Multiplication over prime powers gives $\rho(d)$.

For precision, for the remaining primitivity condition use the
odd content divisors $r\le Y$ coprime to $d$ in Möbius inversion.
On the subgrid divisible by $r$, full cells have period $2d$ in
the divided coordinates. Their boundary cost summed over $r$ is
$O(Td/H)$ since $2Yz=o(H)$. The tail bound
$O(T/Y^2+HU/Y+U\log R)$ is the
[content estimate (H4)](return-haar-v19.md#1-a-box-count).
The complete density at the parity prime is $1/8$, at primes
dividing $d$ it includes the local primitive factors
$1-\ell^{-3}$, and at other odd primes these factors come from
extending the Möbius series, with tail $O(Y^{-2})$.
Together these give $c_{\Omega}$ after multiplying by the box
volume. Thus the contribution per divisor, divided by $T$, is

$$
 c_{\Omega}\mathbf1_{d\ {\rm square}}\,\rho(d)\frac{\varphi(d)}d
       +O(R^{-\delta_1})
$$

for some $\delta_1>0$ independent of $C,d$. Sum over the
$R^{o(1)}$ divisors of $D_C$, use (15), and restore $s^2>z$
in $\mathcal A$ at cost $O(z^{-1/2})$. This proves (14).

**A spatial test for the missing estimate.** In (4) one may now
replace $y_C$ by

$$
 \frac1{T h^2}
 \sum_{D_{C'}\ne D_C}\langle F_C,F_{C'}\rangle
     -c_\phi^2 c_{\Omega}\,\mathcal A(D_C).
 \tag{16}
$$

Indeed (14) and the Lipschitz bound handle the baseline. Omitting
the equal minors from the full product costs a power in the average
by the same proof as (7), using the single-grid estimate including
the constant. For different minors the full product in (16) can
be summed directly over $v,v',r$ satisfying
[the difference congruence](positions-v21.md#1-the-count-and-its-local-density).
With $q_C=Q_C/2$ and $\delta'=D_C-D_{C'}$, set

$$
 s'=\frac{q_C(v)-q_{C'}(v')-D_C r}{\delta'},\qquad
 n=D_{C'}s'-q_{C'}(v').
$$

Keep integral $s'$ and use the original vector weights and the
sinc weight at $n$, including $1/(8N)$. The correspondence is
bijective because $s=s'+r$ and each common integer $n$ determines
$s,s'$ given $v,v'$. No position window can be discarded in making
this replacement. Averaged estimates for wider windows do not prove
the saving in (16).
