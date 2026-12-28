# The height distribution at the transition exponent

This supplies the case $\beta=3/4$ left between the two estimates
in [the quadratic height law](height-law-v23.md#1-statements).
We keep its notation, hypotheses and both coefficient conventions.
For any fixed $0<y<1/\sqrt2$, put $Y=yQ_*$ and $p(y)=2y^2/\zeta(2)$.
Then for some $\sigma>0$,
$$
 \frac{\mathcal E(Y)}{\mathcal E(\infty)}=p(y)+O(R^{-\sigma}),
 \qquad
 \frac{\mathcal P(Y)}{\mathcal P(\infty)}=p(y)+O(R^{-\sigma}).
 \tag{HT1}
$$
These estimates concern one square at the source. They do not
bound cancellation between two different coefficients.
The key estimate below averages a signed count of products over
the moving minor and over a short interval of residues.

## 1. Reduction to a product discrepancy

Write $P=R^{1/4}$. Our scales are
$$
 H\asymp P,\quad h\asymp P^{-3},\quad B=U^2\asymp P^5,\quad
 T\asymp P^{9/2},\quad Q_*\asymp P^3,\quad D=P^8+O(P^5).
$$
We will bound the energy discrepancy, allowing each minor an
arbitrary scalar multiplier of modulus at most one, by
$O(TB P^{-\sigma_1})$ for some $\sigma_1>0$. This suffices for
both claims by [the partner calculation (HL6)](height-law-v23.md#3-the-triangular-kernel-with-retained-partners),
since $V=V_0=T$. All estimates are uniform in the local interval.
Write $\lesssim$ for bounds up to arbitrarily small powers of $P$.
We fix a sufficiently small constant $\epsilon>0$ below.
In powers $O(\epsilon)$ the implied constants are independent
of $\epsilon$.

For a minor $D=ab-u^2$ group its blocks by their diagonal
product $ab$. Each group has at most eight elements. Indeed
$ab=a'b'$ implies $R|(a+b)-(a'+b')|\ll H^2=o(R)$, so the trace
and hence the unordered pair are fixed, and $u^2$ is fixed.
There are $\lesssim H^4$ ordered pairs with the same minor and
different diagonal products by factoring $u^2-u'^2=ab-a'b'$.
Discard any minor with at least two groups. For these minors
the sum of the squared block multiplicities is $\lesssim H^4$,
since at a discarded minor each group has size at most eight
and there is at least one block outside the largest group.
By the [single-block denominator estimate](equal-minors-v20.md#4-consequence-for-the-high-frequency-diagonal),
the full energy per block, including the factor $R^2$, is
$\lesssim B$, and at any one reduced denominator $d=D/k$ it
is $\lesssim B(1/k+U/R)$. Thus Cauchy bounds the discarded
cost by $\lesssim BH^4$, saving a power since $H^4/T\asymp P^{-1/2}$.
We further discard $k>P^\epsilon$ at cost
$\lesssim TB(P^{-\epsilon}+U/R)$ by the divisor bound.
For the remaining $k$ we have $d>BH^\tau$. At fixed $k$ there
are now $O(T)$ labels before choosing the numerator, with
bounded multiplicity at any $d$.

Use the [inverse polynomial](height-law-v23.md#2-primitive-approximation-and-the-full-inverse-polynomial)
and write
$$
 |A_l(j/d)|=d^{-1/2}|V_d(\bar j)|,\qquad
 V_d(v)=\sum_i b_i e_d(-\overline2 M_i v),
 \qquad e_d(x)=\exp(2\pi i x/d),\qquad (j,d)=1,
$$
up to negligible tails. For a group we may first rotate or
reflect each block to the same form, carrying along the test
and the parity. The Gauss factor is then common. Truncate at
$|w_i|\le P^{3/2+\epsilon^2}$ in the dual variables.
By the [all-residue step in the fourth-moment proof](dual-energy-v21.md#2-the-fourth-moment-at-every-high-denominator),
$$
 \sum_{v\bmod d}|V_d(v)|^4\lesssim d h^2 P^{O(\epsilon^2)},\qquad
 4k^2 M_i\equiv Q_C(w_i)\pmod D,\qquad
 |Q_C(w_i)|\ll P^{7+2\epsilon^2}.                                 \tag{HT2}
$$
The displayed fourth-moment bound also follows for a sum of
boundedly many tests by the triangle inequality. In that argument
the equality of two sums of dual norms is exact since each norm
is $o(D)$. No inverse of $k$ modulo $d$ is needed.

Put $S=Yd/Q_*^2\asymp P^5/k$. As in (HL4), the height indicator
is the count of primitive $(q,c)$ with $1\le q\le Y$ and
$0<|qj-cd|\le S$. The determinant bound $2YS/d=2y^2<1$
ensures uniqueness. Replace the rectangular weight by
$f(q/Y)w((qj-cd)/S)$, using smooth functions between zero and one,
supported on $[P^{-\epsilon},1]$ and
$\{x:P^{-\epsilon}\le|x|\le1\}$ respectively, equal to one except
within $O(P^{-\epsilon})$ of the original ends and zero.
Their derivatives of order $j$ are $O_j(P^{j\epsilon})$.
For each $q$, there are at most $2S$ numerators modulo $d$ in
the original condition, since each allowed nonzero multiple of
$(q,d)$ has $(q,d)$ preimages. For a boundary layer in the error
variable the corresponding count is $O(P^{-\epsilon}S+(q,d))$.
Thus the number of numerators affected is
$O(P^{-\epsilon}d+S+Y^2)\ll P^{-\epsilon}d$.
By Cauchy and (HT2) the change after multiplying by $R^2/d$ is
$\lesssim BP^{-\epsilon/2+O(\epsilon^2)}$ at each $d$.

Apply Möbius inversion first to $(q,c)$, with divisor $\ell$,
then to the unit condition on $\bar j$, with divisor $b\mid d$.
Writing the inverse residue as $bv$ gives $m=d/b$ and forces
the divided denominator to have the form $ba$. For fixed
$\ell\le Y$ and $b$ the sum, before multiplying by
$\mu(\ell)\mu(b)R^2/d$, becomes
$$
 \sum_{v\bmod m}|V_d(bv)|^2
 \sum_{sv\equiv a\ (m)} f(a/L)w(s/A),
 \qquad L=\frac{Y}{b\ell},\qquad A=\frac S\ell .                    \tag{HT3}
$$
Here $a,s$ run through the integers. Primitivity concerns the
original denominator and numerator, even when $s$ has factors
in common with the modulus.

**Large divisors of the inverse residue.** Let $N(v)$ count
$1\le a\le L$, $0<|s|\le A$ in the same congruence. Then
$$
 \sum_{v\bmod m}N(v)^2\lesssim LA=\frac{y^2d}{b\ell^2}.             \tag{HT4}
$$
Indeed, $2LA<m$ makes any two such pairs for a given $v$
collinear. Write them as positive multiples $l_1,l_2$ of the
same primitive pair $(a_0,s_0)$. With $g=(m,l_1,l_2)$ their
common solutions require $s_0v\equiv a_0\bmod m/g$ and there
are at most $g$ residues $v$ by primitivity. For multiples
up to $J$ the sum of these gcds is at most
$\sum_{e\mid m,e\le J} e(J/e)^2\lesssim J^2$.
The number of primitive directions allowing a multiple at least
$J$ is $O(LA/J^2)$. Sum dyadically over their largest multiple.

By (HT2) and (HT4), (HT3) costs at most
$\lesssim dhP^{O(\epsilon^2)}/(\sqrt b\,\ell)$.
Consequently we may restrict to $b\le P^\epsilon$ at a total
normalized cost $\lesssim TB P^{-\epsilon/2+O(\epsilon^2)}$,
using $R^2h=B$, the divisor bound and the harmonic sum.

**Poisson summation.** Write
$$
 |V_d(bv)|^2=\sum_{c\bmod m} r_m(c)e_m(-cv).
$$
Parseval and (HT2) give
$$
 \sum_{c\bmod m}|r_m(c)|^2\lesssim b h^2 P^{O(\epsilon^2)}.         \tag{HT5}
$$
The support lies in at most $8k^2+1$ strips
$$
 |c-\alpha m|\ll P^{7+2\epsilon^2},\qquad
 \alpha\in\{0,1/(8k^2),\ldots,1\},\qquad 0\le c<m .
$$
Indeed multiplying each frequency difference by $8k^2$ gives
a difference of dual norms modulo $m$.

Take $\widehat f(t)=\int f(x)e^{-2\pi i tx}\,dx$.
Finite orthogonality in (HT3), followed by Poisson summation
in $a$, gives
$$
 L\sum_{c\bmod m}r_m(c)
     \sum_{st\equiv c\ (m)} w(s/A)\widehat f(t/C_1),
 \qquad C_1=m/L=d\ell/Y .                                        \tag{HT6}
$$
Indeed the finite dual variable $t_0$ satisfies $s t_0\equiv c$
and the transform of the sum against $e_m(-t_0 a)$ runs over
$t\equiv t_0\bmod m$. In particular $\int\widehat f=f(0)=0$.

The term $t=0$ in (HT6) equals
$$
 \frac{y^2}{\ell^2}\left(\int f\right)\left(\int w\right)
       \sum_{v\bmod m}|V_d(bv)|^2
$$
up to a relative $O(P^\epsilon/A)$ by summing $w$, with
$A\gg P^{2-\epsilon}$. In this main term we may restore all
$b\mid d$ because $\sum_{v\bmod m}|V_d(bv)|^2
\lesssim dhP^{O(\epsilon^2)}/\sqrt b$ by (HT2).
Summation with $\mu(b)$ recovers exactly the units. The sum of
$\mu(\ell)/\ell^2$ differs from $1/\zeta(2)$ by $O(1/Y)$, and
$(\int f)(\int w)=2+O(P^{-\epsilon})$. This gives the claimed
multiple $p(y)$ of the energy, up to power-saving errors.

## 2. A variance over moduli and a short strip

Fix $k,b\le P^\epsilon$, $1\le\ell\le Y$, and $0\le\alpha\le1$.
In the following estimate $d=bm$ varies with the integer $m$.
Put $m_0=P^8/(kb)$ and $X=P^{7+3\epsilon}$. With $A,C_1$
as in (HT6), we claim
$$
 \sum_{|m-m_0|\ll P^5}\ \sum_{|c-\alpha m|\le X}
 \left|\sum_{\substack{st\equiv c\ (m)\\t\ne0}}
          w(s/A)\widehat f(t/C_1)\right|^2
 \ll P^{14+O(\epsilon)}.                                         \tag{HT7}
$$
Here $c$ ranges over integers and the implicit constant in the
modulus interval is fixed. This is an average over all moduli in
that interval. It requires no equidistribution of the actual minors.

We may evaluate $A,C_1$ at $m_0$ throughout. Indeed their relative
change is $O(P^{-3+2\epsilon})$. We have
$$
 A\asymp P^5/(k\ell),\qquad C_1\asymp P^5\ell/k,\qquad
 AC_1\asymp P^{10}/k^2,\qquad A\gg P^{2-\epsilon}.
$$
Write $v=\widehat f$ in this section. Every fixed derivative of
$v$ is $O_{j,N}((1+|x|P^{-\epsilon})^{-N})$ for any $N$ by
integration by parts. Thus $|t|>C_1 P^{2\epsilon}$ is negligible
to any prescribed power, allowing a fixed enlargement.
The remaining nonzero products have size $\ll P^{10+2\epsilon}$
and take $O(P^{2+4\epsilon})$ possible integer values in the
residue class. Each has divisor multiplicity. By the mean value
theorem the error inside the square from freezing is
$O(P^{-1+O(\epsilon)})$, which suffices.

Majorize the two outer intervals by fixed nonnegative smooth
compactly supported weights $\psi((m-m_0)/P^5)$ and
$\rho((c-\alpha m)/X)$. Write $st=c+nm$, $s't'=c+n'm$
in the expanded square. We may restrict $|n|,|n'|\le K$
with $K=\lceil P^{2+8\epsilon}\rceil$ and still use untruncated
$v$, by the same decay. For $n=n'$ the nonzero product has
divisor multiplicity, giving $O(P^{14+O(\epsilon)})$ in total.
For $n\ne n'$ restore $t=0$ or $t'=0$. At most one product
can vanish. At fixed $m$ the strip allows $O(1)$ multiples
$c$ of $m$. The zero product then fixes its $n$ and allows
$O(A)$ choices for its $s$. The other product contributes at most
$K P^{o(1)}$ by divisors. This costs $O(P^{12+O(\epsilon)})$.

**Nonzero dual frequencies.** Fix $n,n'$ with $g=n'-n\ne0$.
The integer $m$ is $(s't'-st)/g$. Impose
$g\mid s't'-st$ by the finite average of $e_{|g|}(r(st-s't'))$
over $r\bmod |g|$. Poisson summation in $t,t'$ leaves pairs
$i,j$ with
$$
 i\equiv-rs,\qquad j\equiv rs'\pmod {|g|}.
$$
To compute the transform change real variables to $m,x$ by
$$
 t=\frac{x+(n+\alpha)m}{s},\qquad
 t'=\frac{x+(n'+\alpha)m}{s'},\qquad x=c-\alpha m .
$$
The absolute Jacobian $|g|/|ss'|$ cancels the denominator
of the finite average up to $1/|ss'|$.
The integral is bounded by $O(P^5X/|ss'|)$ including this factor.
Its smooth amplitude consists of $\psi,\rho$ and the two
$v$ factors, with the second conjugated. In the normalized
variables $(m-m_0)/P^5,x/X$ their derivatives of order $j_0$
are $O_{j_0}(P^{O(j_0\epsilon)})$, since $|s|,|s'|\ge AP^{-\epsilon}$
and $(K P^5+X)/(AC_1)\ll P^{-3+O(\epsilon)}$.
Repeated integration by parts restricts the sum, up to negligible
tails, to
$$
 \frac X{|g|}|i/s+j/s'|\le P^{O(\epsilon)},\qquad
 \frac{P^5}{|g|}|(n+\alpha)i/s+(n'+\alpha)j/s'|\le P^{O(\epsilon)} .
$$
Subtracting $n+\alpha$ or $n'+\alpha$ times the first linear
form from the second shows $|i|,|j|\le P^{O(\epsilon)}$, using
$|s|,|s'|\ll P^5$ and $K/X\ll P^{-5+O(\epsilon)}$.
More explicitly the maximum of the two scaled frequencies
is at least $P^{-O(\epsilon)}\max(|i|,|j|)$, so the tails
are summable with arbitrary decay beyond a sufficiently large
fixed power of $P^\epsilon$.

If $(i,j)\ne(0,0)$ then $(r,|g|)$ divides both and is
$\le P^{O(\epsilon)}$. At fixed $r,i,j$ the congruences leave
$O(P^{O(\epsilon)}A^2/g^2)$ choices for $s,s'$ because
$|g|\le2K\le A P^{O(\epsilon)}$. Sum the integral bound over
the $|g|$ choices of $r$ and the short dual range. This costs
$O(P^{12+O(\epsilon)}/|g|)$ per $n,g$, hence
$O(P^{14+O(\epsilon)})$ in total.

**Zero dual frequency.** Now the number of $r$ is
$(s,s',|g|)=\sum_{a\mid s,s',g}\varphi(a)$. At fixed real $m,x$
in the support put
$$
 F_n(s)=\frac{w(s/A)}{|s|}\,
        v\left(\frac{x+(n+\alpha)m}{s C_1}\right),\qquad
 I(n)=\int_{\mathbb R} F_n(s)\,ds ,
$$
with $F_n(0)=0$. For $a\mid g$ we have
$$
 \sum_{s\in a\mathbb Z}F_n(s)
   =\frac{I(n)}a+O(P^{O(\epsilon)}/A).
$$
Indeed $|I(n)|\ll P^{O(\epsilon)}$ and the total variation in
$s$ is $O(P^{O(\epsilon)}/A)$ by the support and the bounds on
$v$ and $v'$. Apply this to both factors. The error of the product
is $O(P^{O(\epsilon)}/(aA))$ since $a\le2K\le A P^{O(\epsilon)}$.
Multiplying by $\varphi(a)$ and summing over $a\mid g$,
then integrating and summing over $n,n'$, costs at most
$O(P^{12+O(\epsilon)}K^2/A)=O(P^{14+O(\epsilon)})$.

For the integral terms we must bound at each $m,x$
$$
 \sum_{a\le2K}\frac{\varphi(a)}{a^2}
 \sum_{\substack{|n|,|n'|\le K\\n\ne n'\\n\equiv n'\ (a)}}
             I(n)\overline{I(n')} .
$$
Viewed as a function of the real variable $n$, $I$ has integral
zero by $\int v=0$. Its total variation is at most
$\int |w(s/A)|\,ds/|s|$ times $\int |v'|$, which is
$O(P^{O(\epsilon)})$. The tail for $|n|>K$ is negligible to any
power by the bounds on $AC_1/m$ and the decay of $v$.
Consequently each sum of $I(n)$ on a residue class modulo $a$
is $O(P^{O(\epsilon)})$ by comparison with its integral.
Restoring the diagonal, summing squared moduli over the $a$
residue classes, then subtracting the diagonal gives a bound
$O((a+K)P^{O(\epsilon)})$ for the absolute value of the inner
sum. Thus the displayed expression is $O(K P^{O(\epsilon)})$.
The remaining $m,x$ integrals cost $O(P^5X)$, proving (HT7).
The vanishing integral is essential at this last step.

## 3. Returning to the actual minors

For fixed $k,b,\ell$ apply Cauchy to the $t\ne0$ part of (HT6)
over minor and residue together. On the coefficient side use (HT5)
at $O(T)$ actual labels before the numerator choice. On the product
side the map $D\mapsto m=D/(kb)$ has bounded multiplicity for
these labels. Enlarge to the moduli and strips of (HT7), allowing
$O(k^2)$ strips. Including $R^2/d\asymp k$, the cost is
$$
 \ll P^{O(\epsilon)}\frac{P^3}{\ell}\,h\sqrt T\,P^7
 \ll P^{37/4+O(\epsilon)}/\ell .
$$
The sum over $\ell$ is harmonic and $k,b\le P^\epsilon$.
Since $TB\asymp P^{38/4}$, this saves a power for sufficiently
small $\epsilon$. Together with the earlier errors, including
$P^{-\epsilon/2+O(\epsilon^2)}$ relative to $TB$, this proves (HT1).
