# Nearby fractions from different binary determinants

This note concerns [the return argument](return-v19.md), especially
(8)–(11). It uses the **rough squarefree** family from its Section 2.
We write $\lambda$ for the shrinking parameter called $h$ there and
reserve $h$ for a signed integer gap.

* Unconditionally, the common part $g$ of the two reduced denominators
  gives a square-root saving after summing the compatible lifts. The
  cross terms from distinct determinants with $g\ge G$ cost at most
  $R^{o(1)}/(R\lambda^3G^{3/2})$ relative to the squared main term
  in the range specified below. This leaves the small common parts.
* Under the **short Salié sum hypothesis** stated in Section 5, the
  existence theorem of the return note holds for $0<\alpha<1/5$.
  This is conditional. It does not give an unconditional improvement
  over $4/21$ or establish the conjectural $2/7$.

## 1. Phases and the signed gap

Use $R=P^{1/3}$, $\lambda=cP^{-\alpha}=cR^{-\beta}$, $\beta=3\alpha$,
$H=R\lambda$, $U=R\sqrt\lambda$, $N=R^3\lambda$,
$B=R^2\lambda$, $T=H^2U$. We use $\lesssim$ for a bound up to
$R^{o(1)}$. In Sections 1–4 take $0<\beta<2/3$. The construction of
the blocks $C$, the congruence and bounds (3) in the return note still
apply: $H\gg R^{1/3}$, $T/B=R\lambda^{3/2}\gg1$, and $R/B=o(1)$.
Thus $D=\det C=ab-u^2\asymp R^2$ lies in one interval of length $O(B)$,
$D$ is odd and squarefree, $a,b$ are even, $(a,u)=1$, and the block
multiplicities $m_D$ satisfy
$$
 \sum_D m_D\gg T/\log R,\qquad \sum_D m_D^2\lesssim T^2/B .
$$

For a divisor $q>1$ of $D$ put $k=D/q$. For a dual vector $w$ in
(7)–(8) put
$$
 m=Q_C(w)/2\in\mathbb Z,\quad M\equiv m\,\overline{k^2}\pmod q,
 \qquad W_C(w)=\frac{U^2}{D}\widehat\phi(U(\operatorname{adj}C)w/D).
$$
The lift $M$ can be any integer in that residue class. The vector
contributes only when $k\mid s_C(w)$, in particular $k\mid m$.
For $(j,q)=1$ its coefficient is
$$
 \frac{W_C(w)}{\sqrt q}\chi_q(2a)\,T_q(j;M),\qquad
 T_q(j;M)=\epsilon_q\chi_q(j)e_q(-M\bar j).
 \tag{C1}
$$
Here $\chi_q(x)=(x/q)$ is Jacobi and
$\epsilon_q=q^{-1/2}\sum_{x\bmod q}e_q(x^2)$.
All inverses are taken in the modulus of their character or exponential.
In particular for full denominators $q=D$ one has $\chi_D(2a)=1$.
Indeed write $a=2A,b=2A'$, so $D=4AA'-u^2\equiv3\bmod4$. For
each odd prime $\ell\mid A$ quadratic reciprocity gives
$(\ell/D)=(-1/\ell)(D/\ell)=1$. If $2\mid A$ then $D\equiv7\bmod8$.
These arguments use $(a,u)=1$.

Take a second reduced denominator $q'$ with analogous data, and write
$$
 g=(q,q'),\qquad q=g r,\qquad q'=g s,\qquad c_1=rs.
$$
The three numbers $g,r,s$ are pairwise coprime. The difference of
the two points on the circle is $h/(qq')$ with
$$
 h\equiv jq'-j'q\pmod{qq'},\quad -qq'/2<h<qq'/2 .
$$
Thus $g\mid h$ and we write $h=gt$. The equality $h=jq'-j'q$ holds
after an integer lift, **not** necessarily with both numerators in
their standard ranges. The case $h=0$ means $q=q'$ and $j=j'$,
by reducedness. Its treatment in Section 7 includes repeats of this
fraction at different $D$.

## 2. An identity including the common factor

For $h\ne0$ the gap is possible only if $(t,rs)=1$. Set
$$
 A_g=M s\bar r\bmod g,\qquad B_g=M' r\bar s\bmod g,\qquad
 L=M s^2+M'r^2 .
$$
Define the periodic function
$$
 S_g(t)=
 \sum_{\substack{v\bmod g\\(v(v-t),g)=1}}
   \chi_g(v(v-t))\,e_g(-A_g\bar v+B_g\overline{v-t}).
$$
At modulus one the single summand is one. The following identity sums
over all pairs of reduced residues with the specified signed gap:
$$
 \boxed{\displaystyle
 \sum_{j,j':\,h}T_q(j;M)\overline{T_{q'}(j';M')}
   =\epsilon_{rs}\chi_{rs}(h)
       e_{rs}(-L\bar h)\,S_g(t).}
 \tag{C2}
$$
If $rs=1$ there are no such nonzero small gaps $|h|<g$.

Indeed $js-j'r\equiv t\bmod grs$. Modulo $r$ and $s$ this fixes
$j=t/s$ and $j'=-t/r$, respectively. Modulo $g$, take
$v=js$, so $j'r=v-t$. These prescriptions give exactly the pairs
being summed by CRT. Splitting the two additive phases modulo $r,s$
gives
$$
 e_r(-Ms\,\overline{gt})\,e_s(-M'r\,\overline{gt})
   =e_{rs}(-L\bar h).
$$
The two numerator characters contribute
$\chi_{rs}(t)\chi_r(s)\chi_s(-r)\chi_g(rs)\chi_g(v(v-t))$.
Using
$\epsilon_{xy}=\epsilon_x\epsilon_y\chi_x(y)\chi_y(x)$
for coprime odd $x,y$, and
$\overline{\epsilon_y}=\chi_y(-1)\epsilon_y$,
the factor independent of $v$ after including the Gauss phases is
exactly $\epsilon_{rs}\chi_{rs}(h)$. The first Gauss identity follows
by CRT and the second by conjugation. The two phases modulo $g$ produce
the displayed $S_g(t)$.

To pass to a **small modulus**, set $e_h(x)=e(x/h)$ even for negative
$h$, with modular inverses computed modulo $|h|$. Reciprocity gives
$$
 e_{rs}(-L\bar h)
   =e_h(L\,\overline{rs})\,e\!\left(-\frac{L}{hrs}\right).
 \tag{C3}
$$
This follows from $h\bar h+rs\overline{rs}\equiv1\bmod |h|rs$.
The two terms of $L$ have the **same** sign. Changing $M$ by $q$
changes $L$ by $g r s^2$, so the product on the right is unchanged,
though its two factors separately can change. If
$h=\sigma 2^v h_0$ with $\sigma=\pm1$ and $h_0$ positive odd, then
$$
 \chi_{rs}(h)=\chi_{rs}(\sigma)\chi_{rs}(2)^v
 (-1)^{((rs-1)/2)((h_0-1)/2)}\chi_{h_0}(rs).
 \tag{C4}
$$
For $q=D,\ q'=D'$ we have $rs\equiv1\bmod4$, since $D,D'$ are
both $3\bmod4$. For odd $h$ the character is then just
$\chi_{|h|}(rs)$. For even $h$ the supplementary factor at two may
remain. Equations (C2)–(C4) retain all signs, the common factor and
the real exponential.

## 3. What is saved unconditionally

At a prime $\ell\mid g$ scale $A_g,B_g$ by the CRT unit
$\overline{g/\ell}\bmod\ell$, giving $A,B'$ locally. If $\ell\nmid t$,
the substitution $z=(v-t)/v$ gives precisely
$$
 e_\ell(-(A+B')/t)
 \sum_{z\in\mathbb F_\ell^\times}
      \chi_\ell(z)e_\ell((Az+B'/z)/t)-1 .
$$
The subtraction removes $z=1$. The sum has absolute value at most
$2\sqrt\ell$. For clarity, for coefficients $a',b'$ with $b'\ne0$
it equals
$$
 \tau_\ell\chi_\ell(b')
 \sum_{y^2=4a'b'}e_\ell(y),\qquad
 \tau_\ell=\sum_z\chi_\ell(z)e_\ell(z).
$$
Taking the additive transform in $a'$ at $v\ne0$ gives
$\ell\chi_\ell(v)e_\ell(b'/v)$ on each side by completing the square
and using $\tau_\ell^2=\chi_\ell(-1)\ell$. At zero both transforms
vanish. For $b'=0$ the sum is a Gauss sum or zero.

If $\ell\mid t$, the local sum is the Ramanujan sum
$c_\ell(B'-A)$, equal to $\ell-1$ if $B'=A$ and $-1$ otherwise.
Consequently
$$
 |S_g(t)|\le3^{\omega(g)}\sqrt{g\,(g,t,Ms^2-M'r^2)} .
 \tag{C5}
$$
For any $X\ge1$ this gives
$\sum_{1\le |t|\le X}|S_g(t)|\lesssim X\sqrt g$ by summing
$\sum_{b\mid(g,t)}\sqrt b$. In particular when $0<|h|\le qq'/(4N)$
the total bound is $\lesssim qq'/(N\sqrt g)$, with zero cost if
$qq'/(4Ng)<1$. The number of compatible lifts before using cancellation
would only give $O(qq'/N)$.

Here and below the small-gap support suffices for an upper bound on
the mean square over an interval $I$ of length at most $2N$. Choose
an integer $n_0$ near its midpoint, majorize the interval indicator by
a constant times
$\operatorname{sinc}^2((n-n_0)/(4N))$,
where $\operatorname{sinc}(x)=\sin(\pi x)/(\pi x)$ with value one at
zero, and sum over all integers. After division by $N$ the kernel is
$$
 4e(n_0 h/(qq'))(1-4N|h|/(qq'))_+ .
 \tag{C6}
$$
This is the Fourier series of the periodized triangle, or follows by
integrating its two linear pieces. The majorization is of the **whole**
nonnegative square. No inequality between individual complex cross
terms on the original interval and on the smoothed interval is needed.

For distinct $D,D'$ one has $g\mid D-D'$, hence $g\ll B$. For
$1\le G\ll B$ the number of pairs of blocks with $(D,D')\ge G$
and $D\ne D'$ is
$$
 \le \sum_{G\le l\ll B}
          \left(\sum_{l\mid D}m_D\right)^2
 \lesssim (1+B/G)\sum_D m_D^2
 \lesssim T^2/G .
 \tag{C7}
$$
In the middle step use Cauchy on $O(1+B/l)$ candidate determinants
and count divisors. Each block has $\sum_w |W_C(w)|\ll1$. Combining
(C1), (C5)–(C7), and summing the divisor choices at subpower cost,
the absolute contribution **after summing the lifts**, for distinct
determinants, nonzero gap and $(q,q')\ge G$, divided by $(T\lambda)^2$,
is
$$
 \lesssim \frac{R^2}{N\lambda^2 G^{3/2}}
   =\frac{1}{R\lambda^3G^{3/2}}.
 \tag{C8}
$$
For instance at $\beta=4/7$ the part with $G=R^{10/21+\varepsilon}$
saves a fixed power for any fixed small $\varepsilon>0$. The bound
also absorbs a factor $(\log R)^2$ in normalizing with the actual
main term. It does not control the coprime part.

## 4. An average over dual norms

For the rest take $0<\beta<3/5$. Fix
$$
 0<\sigma<\frac1{100}\min(\beta,1-\beta,2-3\beta,3-5\beta),
 \qquad V=R^\sigma/\sqrt\lambda.
$$
The tail $|w|>V$ in (7) is smaller than any prescribed inverse power
of $R$ by rapid decay, even summed over all polynomially many
frequencies and blocks. Here take the sup norm on vectors. For
$0<|w|\le V$ one has $0<m\ll RV^2<D$. Put
$$
 X_C=\sum_{0<|w|\le V}|W_C(w)|\sqrt{(m,D)} .
$$
We claim
$$
 \sum_C X_C\lesssim T R^{2\sigma}.
 \tag{C9}
$$

Write $w=l(x,y)$ with $(x,y)=1$, $l>0$. Since $D$ is squarefree,
$$
 (m,D)\le l\,(Q_C(x,y)/2,D).
$$
Set $b_0=(Q_C(x,y)/2,D)$. By $a Q_C(x,y)=(ay-ux)^2+Dx^2$,
squarefreeness and $(a,D)=1$, both $ay-ux$ and $bx-uy$ vanish
modulo $b_0$. Consequently $b_0\mid ay^2-bx^2$. For fixed $a,b,x,y$
and a candidate $b_0$ the two congruences determine at most one
class of $u\bmod b_0$, because $(x,y)=1$.

If $ay^2\ne bx^2$, at least one congruence has a nonzero left side
as an integer, so $b_0\ll RV$. Summing $\sqrt{b_0}$ over $u$ costs
$$
 \ll \sum_{\substack{d\mid ay^2-bx^2\\d\ll RV}}
       \sqrt d\,(U/d+1)\lesssim U+\sqrt{RV}\ll U .
$$
Here $\sqrt{RV}\ll U$ uses $3\beta/4+\sigma/2<1/2$.
With $|W_C(w)|\ll\lambda$, summing over $a,b$ and the primitive
pairs costs $\lesssim\lambda H^2 U\sum_{l\ll V}\sqrt l(V/l)^2 \ll TR^{2\sigma}$.

If $ay^2=bx^2$, then $||x|-|y||\ll\lambda V=o(1)$ since $a,b$
are within $H$ of the common center and comparable to $R$. Thus
$|x|=|y|=1$ and $a=b$. Here $b_0\le a+|u|\ll R$. This part costs
$$
 \ll\lambda H U\sqrt R\,V^{3/2}
 =T R^{-1/2+3\beta/4+3\sigma/2}\,O(1)\ll T.
$$
This proves (C9). Discard blocks with $X_C>R^{3\sigma}$. They number
$\lesssim T R^{-\sigma}$. The remaining blocks still give the lower
bound $\gg T/\log R$ and the second moment of their multiplicities
can only decrease. We use the original, nonnegative counting weight
$\phi$ on this subset. Thus existence for this subset suffices for the
original problem. Below $m_D$ counts only the retained blocks.

## 5. Conditional estimate for separated frequencies

We assume the following part of [Baier, Hypothesis 1.1,
p. 2](https://arxiv.org/pdf/2609.21195#page=2). For every odd
squarefree $c_1>1$, all integers $A,B'$ and all real $x_1\le x_2$
with $x_2-x_1\le c_1$, assume, for each $\varepsilon>0$, the uniform
estimate
$$
 \left|\sum_{\substack{x_1<n\le x_2\\(n,c_1)=1}}
 \chi_{c_1}(n)e_{c_1}(A\bar n+B'n)\right|
 \ll_\varepsilon (x_2-x_1+1)^{1/2}
 c_1^\varepsilon (A,c_1)^{1/2}.
 \tag{S}
$$
This is a **hypothesis with a quadratic character**. An estimate for
the untwisted Kloosterman sum would not be this hypothesis.

Fix $C,C',q,q',w,w'$ with positive dual norms. For the nonzero gaps
in (C6) we need $1\le |t|\le X=c_1g/(4N)$. We have $g\ll R^2=o(N)$,
so $X<c_1$. If $X<1$ this part is empty, in particular for $c_1=1$.
Otherwise apply (C2) with the periodic factor written as
$$
 S_g(t)=\sum_{l\bmod g} b_l e_g(lt),\qquad \sum_l|b_l|\le g.
$$
Indeed $S_g(t)=\sum_{v\bmod g}f_{A_g}(v)\overline{f_{B_g}(v-t)}$
where $f_A(v)=\chi_g(v)e_g(-A\bar v)$ on units and zero elsewhere.
With the Fourier transform divided by $g$ the coefficients are
$g\widehat f_{A_g}(l)\overline{\widehat f_{B_g}(l)}$. Cauchy and
Parseval prove the stated bound.

For each $l$ the resulting $t$-sum has character $\chi_{c_1}(t)$,
reciprocal coefficient $-L\bar g\bmod c_1$, and real linear
frequency $l/g+n_0/(gc_1)$, up to constant unit factors.
Choose the nearest $B'/c_1$ and absorb the residual linear phase by
partial summation. Its total variation is $O(X/c_1)$, and the triangle
in (C6) has bounded variation. Use (S) separately on positive and
negative $t$ (or change $t$ to $-t$ on the latter). Every partial
interval has length at most $X<c_1$. Moreover
$$
 (L,c_1)=(M,r)(M',s)\le(m,D)(m',D')
$$
because $M$ is a unit multiple of $m$ modulo $q$ and similarly on the
other side. Therefore the sum over nonzero gaps for these fixed data,
including the factor $1/\sqrt{qq'}$ and before the two $W$ weights,
is bounded by
$$
 \lesssim\frac{g\sqrt X}{\sqrt{qq'}}
                \sqrt{(m,D)(m',D')}
 \ll \sqrt{g/N}\,\sqrt{(m,D)(m',D')}.
 \tag{C10}
$$

When $D=D'$ all nonzero gaps are at least $1/D$ in circular distance,
so none occur in (C6). For distinct $D,D'$ dyadic summation of (C7)
gives $\sum_{C,C':D\ne D'}\sqrt{(D,D')}\lesssim T^2$.
Since $g\le(D,D')$, summing (C10) over the divisor pairs and over
$w,w'$ using the retained $X_C$ bounds gives, relative to $(T\lambda)^2$,
$$
 \lesssim \frac{R^{6\sigma}}{\sqrt N\,\lambda^2}
   = R^{6\sigma-3/2}\lambda^{-5/2}.
 \tag{C11}
$$
This is the only use of (S).

## 6. Separating zero dual norms

The constant coefficient $M_0$ in (4) is unchanged in form and is
$\gg T\lambda/\log R$ for the retained family. In the remaining
frequencies $q>1$, split the coefficient into its $w=0$ part and
$0<|w|\le V$ part, plus the negligible tail. Bound the mean square
of their sum by three times the sum of the three mean squares.
This separates **all** mixed contributions involving $w=0$ before
using (S).

The $w=0$ coefficient for fixed $D,q,j$ has absolute value
$O(m_D\lambda/\sqrt q)$. In (9) for $q\le J$ use $q\ge z$ and
$K\ll1+B/z$, and for $q>J$ use (10). The sum over the reduced
numerators of the spacing error times the squared coefficient is
$\ll m_D^2\lambda^2\log R$. Thus the whole zero part costs
$$
 \lesssim \frac{\sum_D m_D^2\lambda^2}{(T\lambda)^2}
             (1+B/z+R)
 \lesssim z^{-1}+1/(R\lambda).
 \tag{C12}
$$
Here $z=R^\gamma$ is the original roughness threshold. The separation
can be made in the original interval mean. For the positive part
alone use the smoothed upper bound (C6).

## 7. Equal frequencies from positive norms

Write $A_D^+(j/q)$ for the part of the coefficient from $0<|w|\le V$.
The proof of (5), with the mass restriction of Section 4, gives
$$
 \sum_j^* |A_D^+(j/q)|^2
 \lesssim \lambda\, m_D R^{3\sigma}/\sqrt k .
 \tag{C13}
$$
Indeed the maximum absolute grouped coefficient at any positive norm
is $\lesssim\lambda$ by the marked binary form bound in the return
note. The sum of the absolute coefficients before grouping is at most
$\sum_{C:\det C=D} X_C/\sqrt k$ since $k\mid m$ and $k\mid D$.
The inverse-frequency Parseval argument applies since $m<D$ and
$k$ is coprime to $q$. Also $k\ll RV^2$ if this part is nonempty.

For $h=0$ one must sum over all $D$ divisible by the same $q$ before
squaring. Cauchy costs $O(1+B/q)=O(1+\lambda k)$, as all candidate
$D$ lie in an interval of length $O(B)$ and $D\asymp R^2$.
By (C13) and the divisor bound the normalized cost is
$$
 \lesssim \frac{R^{3\sigma}}{T\lambda}
      \left(1+\lambda\sqrt R\,V\right).
 \tag{C14}
$$
This also handles the full diagonal for positive norms.

Combining (C11), (C12), (C14) and the negligible tail gives a power
saving relative to $M_0^2$. The respective powers of $R$ to check are
$$
 6\sigma-3/2+5\beta/2,\quad -\gamma,\quad -1+\beta,\quad
 3\sigma-3+7\beta/2,\quad 4\sigma-5/2+3\beta .
$$
They are negative by Section 4. Thus **assuming (S)**, for every
$0<\alpha<1/5$ all but $O(P^{1-\delta})$ primes $P<p\le2P$ satisfy
$h_p\le p^{-\alpha}$, with $\gg p^{1-7\alpha/2}/\log p$ distinct
qualifying Gross shapes, by the same Chebyshev and basis argument as
in the return theorem. This proves an existence bound. The selection
of blocks by $X_C$ does not give a Haar main term.

## 8. Limits of this comparison

At $\beta=3/5$ the cost (C11) already ceases to save a power. Even
a square-root bound in the single signed-gap variable still leaves
the sums over the two blocks and over their dual norms estimated in
absolute value. Extending the argument to $\beta=6/7$ would also
require new block-multiplicity and spacing estimates. In particular
(S) alone in the calculation above does not give the heuristic
exponent $2/7$.

[Baier, Corrigan, Lynch and Zhao, Theorem 5](https://arxiv.org/pdf/2611.38704#page=2)
treat square denominators. Our denominators come from a multivariable
determinant and are squarefree in this argument.
[Shparlinski and Xiao, Theorem 2.2](https://arxiv.org/pdf/2601.10113#page=6)
work with shifted bilinear sums at one prime modulus. In (C10) the
moduli $rs$ vary and can be composite. [Dong, Robles and Zeindler,
Theorem 1.1](https://arxiv.org/pdf/2601.00292#page=2) treat Kloosterman
fractions in a range of small numerators. The reciprocal coefficient
$-L\bar g\bmod rs$ has no such size restriction here.
[Ebadi's preprint](https://arxiv.org/pdf/2612.16798#page=1) studies
linearly twisted Kloosterman sums, without the Jacobi factor of (S).
None of these statements supplies the uniform estimate used in (C10).

## 9. Reproduction and formal scope

Run `python -I -B paper/gross-minima/check_cross_v20.py` from the
repository root. The [integer check](check_cross_v20.py) uses the
classical normalized Gauss phase and compares the character and
additive factors in (C2)–(C4) separately, term by term. It tests 3,109
full-denominator signs, 120,408 products (30,048 wrapped gaps and
34,560 with $(g,t)>1$), and 8,936 local traces at six primes. The
latter comparison uses exact reduction modulo the prime cyclotomic
polynomial. These checks do not test a conjectural cancellation rate.

* [CrossSignedGap](../../lean/GrossCrossings/Directional/CrossSignedGap.lean)
  proves the additive numerator congruence in (C2), signed reciprocal
  identity in (C3) and invariance of the large-modulus phase under
  changing the lifts.
* [CrossSignedNorm](../../lean/GrossCrossings/Directional/CrossSignedNorm.lean)
  proves the two divisibilities in (C9), the fixed divisor and
  single-residue implications, the squarefree content reduction, and
  the real exponent inequalities in (C8) and Sections 4–7.
* [CrossSignedCorrelation](../../lean/GrossCrossings/Directional/CrossSignedCorrelation.lean)
  proves the Fourier expansion of the periodic correlation and the
  bound $\sum_l|b_l|\le\sqrt{MN}$ when the two counting-measure
  squared norms are at most $M,N$. The case of two functions bounded
  by one gives $\sum_l|b_l|\le g$.

The full character evaluations, estimates over the blocks and analytic
transfer still use the paper arguments above. Hypothesis (S) remains
an assumption in the conditional theorem.
