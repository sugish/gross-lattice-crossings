# A mean square over the rational witnesses

Use [the moving-row estimate](cross-lower.md), including the signed
nonzero residual $p=db-aq$ and the choice of one witness per selected
frequency. Keep the unshifted rounded input. Put $\rho=P^{-0.000125}$
so that $J_0=\rho H=P^{0.24975}$. All estimates are uniform over the
selected subsets. The short additive character sum over the rounding
interval is essential in the first step.

**Proposition.** Suppose $1\le L\le P^{0.00475}$,
$D\ge P^{0.24}$ and for some fixed $\delta>0$
$$
                 DL^2\le P^{0.249875-\delta},\qquad
                 DL\le P^{0.2498125-\delta}.
$$
Define
$$
  B_* = P^{-0.009625}L^2+\frac{DL^2}{H}
                              +\frac{D^2L^2}{HJ_0}.
$$
Then
$$
  E(S)\ll P^{o(1)}B_*,\qquad
  |C(Z)-C(Z-S)|\ll P^{o(1)}\sqrt{B_*}\,(1+E(Z)).                 \tag{1}
$$
For example at $L=1$, $D=P^{0.2498}$ the saving in $E(S)$ is
$P^{-0.000025+o(1)}$. Section 3 gives a further extension of the
bound on $E(S)$ alone when $U\le P^{0.49}$.

## 1. Averaging the input without losing the rounding density

Fix a row and a signed residual $1\le |p|\le P^{0.00475}$.
For a dyadic denominator scale $P^{0.24}\le D_1\le P^{0.2515}$
and every fixed nonnegative integer $i$,
$$
  \sum_{b:\ d\asymp D_1,\ db-aq=p}\|D_{r,b}^{(i)}\|_\infty^2
             \ll P^{o(1)}H^2(\rho^2+\rho D_1/H).                   \tag{2}
$$
In the sum we use only selected witnesses. It suffices to prove this
at each fixed argument $s$ for every derivative, since one can then
integrate the derivative of the squared absolute value from outside
the common compact support and use Cauchy.

Write the rounding indicator as
$\sum_{|n|\le(r-1)/2}\lambda_n e(2nj/r)$, with
$\lambda_n\ll\min(\rho,1/(1+|n|))$ by the geometric sum.
In particular $\sum|\lambda_n|\ll\log P$ and
$\sum|\lambda_n|^2\ll\rho$. Set
$$
 G_d(h)=d^{-1}\sum_{z\bmod d} e_d(4az^2+hz),\qquad
 w_d(z)=W_1(z)W_2^{(i)}(z-s-Hz^2/q)e(4pH^2z^2/(dq)).
$$
All the $z$ and $d\partial_d$ derivatives of fixed order are bounded
on the support since $|p|H^2/(dq)\ll1$. With the Fourier transform
using the negative sign, Poisson summation gives
$$
 D_{r,b}^{(i)}(s)=(-1)^i H\sum_n\lambda_n
       \sum_{h\in\mathbb Z}G_d(h)\,
       \widehat w_d\big(H(h/d-2n/r)\big).                        \tag{3}
$$

Put $g=(d,p)=(d,q)$, $f=d/g$, $q_0=q/g$, $p_0=p/g$.
Because $(a,d)=1$, its inverse $A\bmod d$ satisfies
$p_0A\equiv-q_0\bmod f$. Thus
$$
          A=(k f-q_0)/p_0,\qquad kf\equiv q_0\bmod |p_0|,
$$
with $g$ possible $k\bmod |p|$, since $(f,p_0)=1$.
For any one of these $k$ there is at most one centred frequency,
as $A\bmod d$ determines $a\bmod d$ when invertible.
For $h\equiv c\bmod 8$, shifting the variable in $G_d$ by
$A(h-c)/8$ gives
$$
 G_d(h)=G_d(c)\,e\left(-\frac{A(h^2-c^2)}{16d}\right)
       =G_d(c)\,e\left(\frac{q(h^2-c^2)}{16pd}
                          -\frac{k(h^2-c^2)}{16p}\right).
$$
Here $16\mid h^2-c^2$, and the shift formula is valid for even
$d$ too. Split (3) into the eight classes using Cauchy and
$|G_d(c)|\ll d^{-1/2}$ by differencing.

For each $g\mid(p,q)$ sum the resulting nonnegative squares
over all $d\asymp D_1$ with $(d,p)=g$, and over the indicated
$g$ values of $k$. This extension after removing $G_d(c)$ does
not require invertibility of $A$ at the new points. On each class
of $d\bmod 16|p|r$ both $g$ and the admissible list of $k$ are
fixed. For fixed $n$ put $m=hr-2nd$. We need only
$$
          |m|\le P^\epsilon r D_1/H,\qquad
          m\equiv cr-2nd\bmod 8r ,
$$
for arbitrarily small fixed $\epsilon>0$, by rapid decay. There
are $O(P^\epsilon(1+D_1/H))$ choices per class. Each has $h$
fixed modulo $16|p|$. The smooth amplitudes, evaluated at
$Hm/(dr)$, have bounded total variation along a class by the
derivative bounds and rapid decay.

After squaring, for the two pairs $(n,m),(n',m')$ the phase
depending on $d$ is, up to a constant,
$$
 \frac{q}{16p r^2}
       \left(4(n^2-n'^2)d+\frac{m^2-m'^2}{d}\right).              \tag{4}
$$
We can discard the classes $r\mid d$ by trivial bounds since
$r\nmid p$ and they account for $O(D_1/(gr))$ integers for a
given $g$. For the others treat the following cases.

* If $m^2=m'^2$, one has $(n',m')=\pm(n,m)$ by reduction modulo
  $r$. For $n\ne0$, on averaging over $d$ divisible by $g$,
  the number of eligible $m$ has mean
  $O(P^\epsilon D_1/H+1/r)$, since $g$ is a unit modulo $r$
  and $D_1/g\gg r$. For $n=0$ it is
  $O(1+P^\epsilon D_1/H)$, with weight $|\lambda_0|^2\ll\rho^2$.
  Using the squared coefficient sum for the other $n$ gives
  $O(P^\epsilon(\rho^2+\rho D_1/H))$ on average.
* If $0<|m^2-m'^2|\le P^{0.05}$, the congruence
  $m^2-m'^2\equiv4(n^2-n'^2)d^2\bmod r$ allows at most
  $O(P^{0.05})$ classes of $d\bmod r$ for each $n,n'$.
  Indeed when $n'=\pm n$ there is no solution. The proportion
  among multiples of $g$ is $O(P^{-0.075})$. The cost of the
  two lists of $m$ is at most $P^{0.00325+2\epsilon}$ up to
  constants and the absolute sum of the $\lambda_n$ costs
  only logarithms.
* Otherwise the third derivative in the progression index has
  absolute value comparable throughout to
  $\Lambda=q p^2 r |m^2-m'^2|/D_1^4$.
  For $N=D_1/(16|p|r)$ we have
  $\Lambda\ll P^{-0.075+2\epsilon}$ and
  $N^3\Lambda\gg P^{0.04375}$.
  For the first bound use
  $|m^2-m'^2|\ll P^{2\epsilon}r^2
   \max(1,D_1/H)^2\le P^{2\epsilon}r^2(D_1/P^{0.24})^2$
  up to a fixed constant. The sum divided by $N$ is
  $O(\Lambda^{1/6}+(N^3\Lambda)^{-1/6})$.
  To see this, difference once over shifts
  $j\le B\asymp\Lambda^{-1/3}\ll N$. Cauchy applied to the shifted
  sums with zero extension bounds the squared normalized sum by
  $O(1/B)$ plus the average of the absolute normalized correlations.
  The second derivative bound from
  [Section 3](cross-lower.md#3-the-few-fractions-with-small-reduced-denominator)
  bounds each by $O(\sqrt{j\Lambda}+1/(N\sqrt{j\Lambda}))$,
  also on subintervals. This gives the assertion including smooth
  weights by partial summation. The saving is at least $P^{-0.007}$
  for small $\epsilon$, more than the cost of the two lists and
  the required $P^{-0.00025}$.

The classes $r\mid d$ are cheaper still. For each $g$ the sum
over $k$ costs at most $g$, cancelled by the count $O(D_1/g)$
of denominators instead of $D_1$. The prefactor in the squared
sum is $O(H^2/D_1)$ and the number of $g$ is $P^{o(1)}$.
Letting $\epsilon$ be arbitrarily small proves (2).

## 2. The signed estimate

Use [the original bound](cross-lower.md) unchanged for
$d\le P^{0.24}$, giving the first term in $B_*$, up to subpower
factors. For each remaining dyadic block the multiplicity bound
(5) there is still available at $D=D_1$.
Indeed its proof uses $D_1 L\le H$, $D_1\le H$,
$L\le P^{0.0048125}$ and $D_1\ge P^{0.24}$. The curvature in
its (7) is still at most $P^{3\cdot0.249875-2\cdot0.3754}$ up to
constants, a negative exponent. The widths there tend to zero
since $D_1/T=o(1)$.

By (2) the coefficient norm squared and the same-row diagonal
estimate in [Section 4](cross-lower.md#4-signed-mixed-terms)
now have the extra factor
$$
                   A_1=\rho^2+\rho D_1/H .
$$
Thus this block costs at most
$$
  P^{o(1)}\rho^{-2} A_1\frac{L^2}{K}(L^2+D_1R/H)
      \ll P^{o(1)}
                \left(\frac{D_1 L^2}H+\frac{D_1^2 L^2}{HJ_0}\right)
$$
in $E$ and in $D_0$. For the mixed same-row term use Cauchy
with (2) and the bound $O(D_1 L P^{o(1)})$ on the number of
selected coefficients in the block in each row. This improves
the original bound on the sum of their absolute values by
$\sqrt{A_1}$, so the mixed cost is
$O(P^{o(1)}\rho^{-1}\sqrt{A_1} L\sqrt{D_1}/K)$, at most
$P^{o(1)}\sqrt{B_*}$ since $H\le P^{o(1)}K^2$.
Summing in norm over dyadic blocks proves (1).

## 3. Denominators larger than the input length

**Proposition.** Suppose $P^{0.3754}\le U\le P^{0.49}$,
$1\le L\le P^{0.0008}$ and $D L\le P^{0.2515}$. Then
$$
                     E(S)\ll P^{-0.0002+o(1)}.                     \tag{5}
$$
Consequently these frequencies can be removed in the original
bilinear test by Cauchy in $v$, at relative cost
$P^{-0.0001+o(1)}$. This argument does not estimate the mixed
same-row term with $Z$ beyond the range of (1).

We may enlarge $D$ to $P^{0.2515}/L$. Treat $d\le P^{0.247}$
by (1) with this smaller denominator cutoff, which costs
$O(P^{-0.001275+o(1)})$ or less. For the remaining dyadic
blocks $d\asymp D_1$ we have $D_1\gg P^{0.247}$, so that
$LX/D_1\ll P^{-0.006325}$. Group the triples separately
according to
$$
                        G\le (d,u)<2G
$$
with dyadic $G$. We claim the following multiplicity bound per
$v$ block in place of (5) of the earlier note:
$$
 \Delta_G\ll P^{-0.0052+o(1)}R L^2 G
          \left(1+\frac{D_1^2}{G^2}W\right),\qquad
                  W=\frac1Y+\frac{LU}{D_1Q}.                        \tag{6}
$$

Indeed suppose $\|bu/q-\theta\|\le1/Y$ on a block starting at $v_0$,
and reduce $au/d\bmod1$ to $c/e$, with the convention $0/1$.
Then $e=d/(d,u)\asymp D_1/G$ and $\|c/e-\theta\|\ll W$.
By spacing there are $O(1+D_1^2 W/G^2)$ possible fractions.
For each there are $O(G)$ choices of $d$, since $e\mid d$.
Write $g_1=d/e$. Fixing these data and the signed $p$, the identity
$aq+p=db$ gives
$$
                 g_1 c q+p u\equiv0\pmod d .
$$
As $|u-3q^2/v_0|\ll X$, a necessary condition on $r$ is
$$
              \left\|\frac{3p q(r)^2}{d v_0}
                           +\frac{g_1 c q(r)}d\right\|
                  \ll LX/D_1.                                      \tag{7}
$$
For each $r$ there are at most $(p,d)\le L$ choices of $a\bmod d$,
each determining $b$ and one $u\bmod d$. For each such class we
have $O(1)$ possible $u$ since $D_1\gg X$. Thus it remains to
save $P^{0.0052}$ in counting rows for (7).

Count all integers $r\asymp R$ in the ambient interval. Majorize
the indicator of (7) by a constant times
$|B^{-1}\sum_{j=1}^B e(j F(r))|^2$, where $F$ is the expression
inside the norm and $B=\lfloor P^{0.0052}\rfloor$.
This is valid since $B LX/D_1=o(1)$. Its constant term costs
$O(R/B)$, and the sum of the absolute Fourier coefficients is one.

For any $1\le j\le B$, put $T_1=j|p|U/d$. Then
$$
           P^{0.1239}\ll T_1\ll P^{0.249}.
$$
The fifth derivative of $jF$ is monotone and has constant sign
and magnitude comparable to $T_1/R^5$. Indeed the term linear
in $q$ is quartic, and the degree-eight and degree-six terms
of $q^2$ have positive coefficients. Difference four times,
using the same shift cutoff
$$
               B_1=\left\lfloor R(P^{0.085}/T_1)^{1/4}\right\rfloor,
               \qquad P^{0.084}\ll B_1=o(R).
$$
For shifts $1\le j_i\le B_1$ the first derivative of the iterated
difference is an integral of the fifth derivative. It is monotone,
of constant sign and has magnitude
$\asymp T_1 j_1j_2j_3j_4/R^5\ll P^{0.085}/R=o(1)$.
The geometric first derivative estimate therefore bounds the
differenced sum divided by $R$ by
$O(R^4/(T_1 j_1j_2j_3j_4))$. Applying the shifted Cauchy inequality
of Section 1 four times, with Cauchy over previous shifts at each
step, gives
$$
 \left|R^{-1}\sum_{r\asymp R} e(j F(r))\right|^{16}
 \ll B_1^{-1}+\frac{R^4\log^4(2B_1)}{T_1 B_1^4}
 \ll P^{-0.084+o(1)} .
$$
The sum can run over the original interval, since intersections
with its translates are intervals. This saves $P^{0.00525-o(1)}$,
enough for (6).

**The coefficient count.** Use the same smooth coefficients as in
[the original proof](cross-lower.md#4-signed-mixed-terms).
For fixed $r,b$ the total number of eligible $u$ over all the
$v$ blocks is
$$
                   \ll P^{o(1)} U/G.
$$
In fact $u$ is a multiple of a divisor of $d$ in $[G,2G)$ and
each $u$ is used only $O(1)$ times, since its $v$ interval has
length $O(Y)$. Counting across blocks is important for $G>X$.
The squared coefficient norm summed over all blocks, for each
smooth Fourier mode $k$, is therefore at most
$$
  P^{o(1)}\frac{K U L}{G Q^2}H^2(\rho^2+\rho D_1/H)
                                (1+|k|)^{-4}
$$
by (2). The factor $H^2(\rho^2+\rho D_1/H)$ is at most
$O(J_0 D)$ since the enlarged $D$ is larger than $J_0$.

Combine this estimate with the Gram bound $P^{o(1)}Y\Delta_G$
and the factor $V/\mathcal M^2$. Using $UY=QH$, $VX=QH$,
$K=RP^{o(1)}$ and $XY=H^2$ gives, after summation in norm,
$$
\begin{aligned}
 E(S) &\ll P^{-0.0052+o(1)}\frac{L^3 D}{X J_0}
                   \left(1+\frac{D^2}Y+\frac{L D U}Q\right)
                    +P^{-0.001275+o(1)} \\
      &\ll P^{-0.0052+o(1)}\frac{(LD)^3}{J_0 H^2}
                    +P^{-0.001275+o(1)} .
\end{aligned}
$$
Here $D\ge LH$ since $L^2\le P^{0.0016}$, and
$3\cdot0.2515-0.24975-2\cdot0.249875=0.005$. This proves (5).

## 4. Verification scope

[CrossFrequencyExtra.lean](../../../lean/GrossCrossings/Directional/CrossFrequencyExtra.lean)
checks the integer shift and phase identities for the eight classes,
the row congruence used in (7), and the scale exponents in both
propositions. In particular, `third_derivative` accounts for the
two lists of frequencies, `fourth_differences` checks the cutoff
and first derivative scales, and `unbalanced` checks the full
normalization with the factor $G$ from (6). The analytic estimates
for the transforms, the differencing arguments and the large sieve
remain paper proofs.
