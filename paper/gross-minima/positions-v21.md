# A distribution theorem modulo the difference of two minors

We count the congruence obtained by eliminating the last diagonal
entry from an equality of ternary determinants. For the actual family
of binary blocks we prove a mean absolute discrepancy estimate for
this congruence throughout $0<\beta<6/7$. The estimate also locates
the last diagonal entry in windows of length $R^{1-\eta}$ for a range
of positive $\eta$. Averaged over all pairs of different minors, the
[position theorem](#6-a-sharper-estimate-by-keeping-the-real-shift)
reaches the required length $H\asymp R^{1-\beta}$ when $\beta<1/2$.
It gives wider windows for $1/2\le\beta<6/7$.

## 1. The count and its local density

Use [the primitive blocks and parameters](diagonal-v20.md#1-parameters-and-coefficients).
Thus $C=\left(\begin{smallmatrix}a&u\\u&b\end{smallmatrix}\right)$,
$a,b$ are even, $u$ is odd, $\gcd(a,b,u)=1$, $a,b=R+O(H)$,
$|u|\ll U$, and
$$
 h\asymp R^{-\beta},\qquad H=Rh,\qquad U=R\sqrt h,\qquad
 B=U^2=RH,\qquad V=R/U=U/H,\qquad T=H^2U .
$$
The family may be any subset of these blocks. Put
$D=\det C$, $F=\operatorname{adj}C$, $q_C(v)=v^tFv/2\in\mathbb Z$
and use primes for a second block. All sums over pairs are ordered
and require $D\ne D'$. Set
$$
 \delta=D-D',\qquad m=|\delta|\ll B,\qquad g=(D,D').
$$
In particular $g$ is odd, though $m$ is even. Take last diagonal
entries $2s,2s'$ and write $r=s-s'$. Equality of half-determinants is
equivalent to
$$
 D r+\delta s'=q_C(v)-q_{C'}(v').
 \tag{1}
$$
In the congruence below $s'$ is free over all integers. For a test
$W$ on $\mathbb R^5$ set
$$
 \mathcal P_{C,C'}(W)=
 \frac{16m}{U^4H}
 \sum_{\substack{v,v'\in\mathbb Z^2,\ r\in\mathbb Z\\
         v\equiv\epsilon,\ v'\equiv\epsilon'\ (2)\\
         q_C(v)-q_{C'}(v')\equiv Dr\ (m)}}
 W(v/U,v'/U,r/H).
$$
The two parity classes can be arbitrary. The factor 16 compensates
for the four fixed parities. The local multiplier is
$$
 \sigma_{C,C'}=
 \frac{\#\{v,v'\bmod g:q_C(v)\equiv q_{C'}(v')\pmod g\}}{g^3}.
 \tag{2}
$$
It equals 1 for coprime minors. It can depend on both forms for
general minors.

**Theorem.** Fix $0<\beta<6/7$ and put
$$
 E=(Th)^{-1/2}+H^{-1}+V^{-1},\qquad
 \mu=\min(3/2-7\beta/4,1-\beta,\beta/2)>0 .
$$
Then $E\asymp R^{-\mu}$. For every fixed smooth compactly supported
test,
$$
 \frac1{T^2}\sum_{C,C'}
 \left|\mathcal P_{C,C'}(W)-\sigma_{C,C'}\int_{\mathbb R^5}W\right|
 \lesssim E .
 \tag{3}
$$
Here $\lesssim$ allows a factor $R^{o(1)}$. Repeated blocks of the
same determinant contribute with their full multiplicities to pairs
of different determinants. More generally, let $1\le Z\le R^\eta$
with fixed $\eta<\mu$, and allow $W=W_{C,C'}$ to vary with the
pair. Assume a common compact support, uniform bounds
$\|\partial^\nu W\|_\infty\ll_\nu Z^{|\nu|}$ and
$\|W\|_2\ll A$ with $Z^{-1/2}\le A\le 1$. The right side of (3) may
then be replaced by $A Z^{7/2} E$ with the same convention.

The proof uses the elementary counts
$$
 \sum_D m_D\ll T,\qquad \sum_D m_D^2\lesssim T+H^4,\qquad
 \#\{D'\ne D:d\mid D-D'\}\ll B/d .
 \tag{4}
$$
Here $m_D$ counts blocks of minor $D$. The first two estimates are
[(1) of the denominator reduction](diagonal-v20.md#1-parameters-and-coefficients).
The third counts nonzero multiples. Consequently, for $G\ge1$,
$$
 \frac1{T^2}\#\{(C,C'):g\ge G\}
 \lesssim \frac{B(T+H^4)}{GT^2}
 =\frac{1+U/H^2}{G}.
 \tag{5}
$$
Indeed at a fixed $D$, sum the last bound of (4) over divisors
$d\mid D$ of size at least $G$ and use $2m_Dm_{D'}\le m_D^2+m_{D'}^2$.
All divisor estimates here concern integers of polynomial size in $R$.

## 2. Fourier reduction

Write $e(x)=\exp(2\pi i x)$ and $e_d(x)=e(x/d)$. Work first with a
product of three fixed smooth cutoffs in the variables $v/U,v'/U,r/H$,
each modulated by an arbitrary linear phase of frequency at most
$L/10$, where $L=Z R^\xi$ and $\xi>0$ is arbitrarily small with
$\eta+\xi<\mu$. Numerical constants in the cutoff for frequencies
may be enlarged. Expanding the congruence into reduced fractions
$a_0/d$ with $d\mid m$ gives terms
$$
 S_C(a_0,d)\overline{S_{C'}(a_0,d)}
 J(a_0D/d),\qquad
 S_C(a_0,d)=\frac4{U^2}\sum_{v\equiv\epsilon\ (2)}
       f(v/U)e_d(a_0 q_C(v)),\qquad
 J(\theta)=\frac1H\sum_r w(r/H)e(-r\theta).
 \tag{6}
$$
Use the conjugate second test in defining $S_{C'}$ and include the
linear phases in the tests. At $d=1$ take $a_0=0$. At $d>1$ the
numerator is a unit. Let $t$ be the centered representative of
$a_0 D\bmod d$, also that of $a_0D'\bmod d$. Poisson summation in
$r$ shows $J\ll1$ and, outside
$$
 |t|\le Ld/H,
 \tag{7}
$$
gives an error smaller than any power of $R^{-1}$ after summation,
by rapid decay with frequency separation $\gg L$. We prove a bound
$\lesssim L E$ for the mean absolute error of each product test.

**Terms with $t=0$.** These have $d\mid g$. Define
$G_C(a_0,d)=d^{-2}\sum_{v\bmod d} e_d(a_0 q_C(v))$. Orthogonality
gives $\sigma_{C,C'}=\sum_{d\mid g}\sum_{a_0\bmod d}^*
G_C(a_0,d)\overline{G_{C'}(a_0,d)}$. Moreover
$|G_C(a_0,d)|^2=1/d$. Indeed differencing the complete sum leaves
the kernel of $F$ modulo $d$, of cardinality $d$ since the Smith
factors are $1,D$. On this kernel $q_C$ vanishes modulo the odd $d$.
In particular $\sigma_{C,C'}\lesssim 1$.

For $d\le U/(8L)$ sum on each residue and parity class by Poisson
on the grid of step $2d$. The zero dual frequency gives
$G_C(a_0,d)\int f$. The remaining frequencies have size at least
$U/(2d)$ before modulation and contribute $O_M(R^{-M})$ for every
fixed $M$. Similarly $J(0)=\int w+O_M(R^{-M})$.
For larger $d\mid g$ the full energy estimate for a single block
in [(3) of the denominator reduction](diagonal-v20.md#2-square-collisions-without-a-squarefree-restriction)
gives $\sum_{a_0}^*|S_C(a_0,d)|^2\lesssim 1+d/U$ by orthogonality.
This uses only the absolute bound on the test. By Cauchy this also
bounds the product sum and absorbs the corresponding complete terms.
Use (5) in dyadic ranges $d\asymp M$ and the divisor bound per pair.
Their total mean cost is
$$
 \lesssim \max_{M\gg U/L}
     (1+M/U)(1+U/H^2)/M
 \ll L(U^{-1}+H^{-2}).
$$

## 3. The four-dimensional lattice

For $t\ne0$ bound a product in (6) by half the sum of the two squared
moduli. It suffices to consider $C$. Write
$$
 \Lambda=\{(x,k)\in\mathbb Z^2\times\mathbb Z^2:
                k\equiv a_0F x\pmod d\},\qquad
 \|(x,k)\|_*=\max(|x|/U,U|k|/d),
$$
where the lengths on the right are Euclidean. Let $N_*$ count the
points with $\|(x,k)\|_*\le1/10$. Then
$$
 |S_C(a_0,d)|^2\ll U^{-2} N_*.
 \tag{8}
$$
To see this, expand the parity cutoff into four linear phases and
use Cauchy. Upon differencing at $x$ the linear modulation is a
constant phase. The remaining smooth sum is bounded by
$O_J(U^2(1+U\|a_0Fx/d\|_{\mathbb R^2/\mathbb Z^2})^{-J})$ by
Poisson, uniformly for $|x|\ll U$. Sum over dyadic sizes of the
distance. The box $|x|\ll U, |k|\le 2^j d/U$ is covered by
$O(2^{2j})$ translates of boxes of radius $1/20$ in the scaled norm.
Subtract a point from each nonempty translate to bound its count
by $N_*$. This proves (8).

For $d\le U$ the small box forces $k=0$ and $x$ belongs to the
kernel of $F$. This case will be included in the estimate below.
For any $d$, two points in the small box satisfy
$$
 x\cdot k'-x'\cdot k\equiv0\pmod d,\qquad
 |x\cdot k'-x'\cdot k|\le d/50.
$$
The alternating form therefore vanishes on their real span. Its
nondegeneracy bounds the dimension by two. If $\lambda$ is the
shortest nonzero scaled length, packing in that span gives
$N_*\ll 1+\lambda^{-2}$. This is the symmetric linear-forms
argument behind Davenport's shrinking lemma. See
[Bernert, Lemma 4 and its proof](https://arxiv.org/pdf/2310.02036#page=9).
Our use of the varying divisor $d$ below starts after this step.

Put $b_0=(d,D)$ and $e_0=d/b_0$. There are at most $2Ld/H$
numerators in (7) with $t\ne0$, since $t$ is a multiple of $b_0$
and each value has at most $b_0$ lifts. Also $e_0\ge H/L$.
The term 1 in the packing bound costs $\lesssim L/H$ on average
by (8). When $\lambda\le1/10$ and a shortest point has $k=0$,
multiplication by $C$ gives $d\mid D x$ componentwise, hence
$\lambda\ge e_0/U$. For fixed $d$ the normalized cost is at most
$$
 \ll (Ld/H)e_0^{-2}\le L^2 b_0/H^2.
$$
Since $b_0\mid g$, (5) summed dyadically and the divisor bound give
a mean cost
$$
 \lesssim L^2(1+U/H^2)/H^2
 = L^2\big(H^{-2}+(Th)^{-1}\big)\ll LE .
 \tag{9}
$$
Here $U/H^4=1/(Th)$. The case $x=0$, $k\ne0$ is impossible in the
small box.

## 4. A short vector and two integer divisibilities

It remains to charge labels $(d,a_0)$ with a short point having
$x,k\ne0$. Fix $C$, group $d\asymp M$ and $\lambda\asymp 1/W_0$
dyadically, and choose one such shortest point per label. We have
$M\gg U$, $W_0\gg1$ and
$$
 Ck=t x+d\ell,\qquad
 |x|\ll X=U/W_0,\quad |k|\ll K=M/(UW_0),\quad
 |\ell|\ll Y=L V/W_0.
 \tag{10}
$$
The bound on $\ell$ follows from (7), $U/H=V$ and $\|C\|\ll R$.
In particular $Y\le X$. Although $t$ need not be a unit, for fixed
$x,k,d$ there are at most
$$
 \gcd(k_1,k_2,d)\le {\rm cont}(k)=\gcd(|k_1|,|k_2|)
 \tag{11}
$$
choices of $a_0$. Indeed $a_0F x\equiv k$ and $a_0$ is a unit, so
the gcd of the entries of $Fx$ with $d$ is the same. A linear
congruence in one multiplier has at most that many solutions.
We will use
$\sum_{0<|k|\ll K}{\rm cont}(k)\lesssim K^2$, obtained by summing
over common divisors of its entries.

### 4.1. Nonparallel vectors

If $\det(\ell,Ck)\ne0$ then $t\mid\det(\ell,Ck)$. For fixed
$k,\ell$ this leaves $\lesssim1$ choices of nonzero $t$. For each,
$d\ell\equiv Ck\bmod |t|$ puts $d$ in at most one class of period
$|t|/\gcd(t,\ell_1,\ell_2)$. Also $|Ck-d\ell|\ll |t| X$ limits $d$
to an interval of length $O(|t|X/|\ell|)$. After $d$ is chosen,
$x$ is determined. Thus (11) and the bound
$\sum_{0<|\ell|\ll Y}{\rm cont}(\ell)/|\ell|\lesssim Y$
give at most
$$
 \lesssim K^2(Y^2+XY)
 \ll \frac{L M^2 R}{U^2 W_0^4}
 \tag{12}
$$
labels. This counts the entire range of $d$ even before imposing
$d\mid\delta$.

Each label can occur at $\ll B/M$ distinct second minors by (4).
Hence there are $\lesssim L R B/W_0^4$ pairs of a label and a
second minor in this case. The sum of the squares of the attached
multiplicities $m_{D'}$ is $\lesssim L R(T+H^4)$, since each
$D'$ has $\lesssim1$ divisors of $|D-D'|$ and each divisor permits
$O(LB/H)=O(LR)$ numerators under (7). Cauchy, then (8) and the
packing bound, show that summing over $C$ and dividing by $T^2$
costs at most
$$
 \lesssim \frac{W_0^2}{TU^2}
    \sqrt{\frac{LRB}{W_0^4}\,LR(T+H^4)}
 \ll L\big((Th)^{-1/2}+H^{-1}\big).
 \tag{13}
$$
The dyadic losses are absorbed by $\lesssim$. The exact match of
the power $W_0^2$ with the square root of $W_0^{-4}$ uses symmetry
in (8).

### 4.2. Parallel vectors, including $\ell=0$

Here fix the actual pair $C,C'$ and one divisor $d$ of $m$.
Write $k=p k_0$ with $p>0$, $k_0$ primitive, and
$C k_0=g_0 x_0$ with $g_0>0$, $x_0$ primitive. Then $g_0\mid D$
by multiplication by $F$. Equation (10) forces
$$
 x=c_0 x_0,\qquad \ell=b_1 x_0,\qquad
 p g_0-d b_1=t c_0\ne0 .
$$
For each $p,b_1$ the last relation leaves $\lesssim1$ choices of
$c_0,t$. By (11) the lift multiplicity is at most $(p,d)$.
For $P\ge1$, $\sum_{1\le p\le P}(p,d)\lesssim P$ by summing over
divisors of $d$. Consequently the total label count at this $d$ is
$$
 \lesssim
 \sum_{k_0} \frac{K}{|k_0|}\left(1+\frac{Y}{|x_0|}\right)
 \ll K X \sum_{k_0}\frac1{|k_0||x_0|},
 \tag{14}
$$
where $|k_0|\ll K$ and $|x_0|\ll X$. The last inequality uses
$c_0\ne0$, and counts the choice $b_1=0$.

For each fixed $g_0\mid D$ and dyadic $|k_0|\asymp A_1$,
$|x_0|\asymp A_2$, one has $A_2\asymp R A_1/g_0$. The vectors
$k_0$ lie in the lattice $C k_0\equiv0\bmod g_0$ of index $g_0$
by the Smith factors of $C$. Its primitive points up to length
$O(A_1)$ number $O(1+A_1^2/g_0)$. If their span has dimension
at most one there are at most two. Otherwise take a shortest
lattice vector of length $\rho$ and slice along it. The transverse
step is $g_0/\rho$. Both steps are $O(A_1)$ in this case, giving
the asserted estimate.

Unless $k_0$ is an eigenvector of $C$, its integral determinant with
$x_0$ has magnitude at least one and is
$\ll |k_0||x_0|/V$ because $C=RI+O(U)$. Thus $A_1 A_2\gg V$.
After division by $A_1 A_2$ the primitive point bound becomes
$O(V^{-1}+R^{-1})$. The at most two eigenlines contribute $O(1)$,
and occur only for blocks admitting a rational eigenline. Such a
block has $(a-b)^2+4u^2$ a square. There are $O(HU)$ blocks with
$a=b$ and $\lesssim H^2$ others by factoring the difference between
this square and $4u^2$. In all,
$$
 \sum_{k_0}\frac1{|k_0||x_0|}
 \lesssim V^{-1}+\mathbf1_{\{C\text{ has a rational eigenline}\}}.
$$
Using $K X=M/W_0^2$ in (14), multiplying by $W_0^2/U^2$ from (8),
and averaging over blocks gives $\lesssim V^{-1}+H^{-1}+U^{-1}$.
Here $M\ll U^2$ and every pair has $\lesssim1$ divisors. Together
with (9) and (13) this proves the bound $\lesssim L E$ for each
modulated product.

## 5. A moving test and a position window

To allow the general tests in (3), expand each one on a fixed large
five-dimensional torus containing the common compact support in its
interior. Multiply by a fixed product cutoff supported in a single
period and equal to one on the support. Frequencies above $L/10$
in any coordinate have total absolute mass $O_M(R^{-M})$ for every
fixed $M$, by integration by parts and $L/Z=R^\xi$. The remaining
coefficients have sum of absolute values $O(L^{5/2} A)$ by
Parseval. The product-test proof used bounds uniform in all linear
modulations in this range, including when chosen separately for every
pair. More precisely, (7) is the same enlarged range for all such
modulations, (8) has a common bound, and the $t=0$ estimate uses
a common count of collisions. Hence these majorants may be multiplied
by the coefficient bound before averaging. This gives
$\lesssim A L^{7/2} E$, which proves (3) and its extension since
$\xi>0$ can be arbitrarily small.

For an application impose $|\delta|\asymp B$ and put
$$
 s'_*=\frac{q_C(v)-q_{C'}(v')-D r}{\delta},\qquad
 Z=R^\eta,\qquad 0<\eta<\mu/4.
$$
Choose a fixed smooth compactly supported $W_0^*$ on $\mathbb R^5$
and a smooth compactly supported one-variable test $\kappa$. Use
$$
 W_{C,C'}(v/U,v'/U,r/H)
   =W_0^*(v/U,v'/U,r/H)\,
       \kappa\big(Z(s'_*/R-1/2)\big).
 \tag{15}
$$
This expression defines a smooth real-variable test by the same
quadratic formula off the integer grid. All derivatives of $s'_*/R$
are bounded on this fixed support in scaled coordinates. Its derivative
with respect to $r/H$ is $-DH/(\delta R)$, bounded away from zero in
absolute value. Thus (15) has $L^2$ norm $\ll Z^{-1/2}$ and satisfies
the derivative bounds of (3). Set it equal to zero on the pairs
outside the chosen range. We obtain
$$
 \frac1{T^2}\sum_{|\delta|\asymp B}
  \left|\mathcal P_{C,C'}(W_{C,C'})
             -\sigma_{C,C'}\int W_{C,C'}\right|
 \lesssim Z^3 E=o(Z^{-1}).
 \tag{16}
$$
The integral is $O(Z^{-1})$ and is of that order on nondegenerate
positive slices. On every counted tuple $s'_*$ is an integer by
(1), and $s=s'_*+r$ is also determined. Thus (16) genuinely locates
the last diagonal on a scale $R/Z$ and equivalently the common
half-determinant $D's'_* - q_{C'}(v')$ on a scale $R^3/Z$.
The latter assertion can also be obtained by using this expression
divided by $R^3$ in the test, whose derivative in $r/H$ is again
bounded away from zero.

## 6. A sharper estimate by keeping the real shift

**Position theorem.** Use the formula (15) now on **all** pairs of
different minors, allowing also the replacement of $s'_*/R$ by
$(D's'_* - q_{C'}(v'))/R^3$. Take
$$
 E_*=(Th)^{-1/2}+H^{-1},\qquad
 1\le Z\ll h^{-1}.
$$
Then
$$
 \frac1{T^2}\sum_{C,C'}\frac Bm
  \left|\mathcal P_{C,C'}(W_{C,C'})
             -\sigma_{C,C'}\int W_{C,C'}\right|\lesssim E_*.
 \tag{17}
$$
The factor $B/m$ makes the normalization of the original integer
sum $16/(U^2H)$ for every pair. The weighted integral
$(B/m)\int W_{C,C'}$ is $O(Z^{-1})$ by integrating in $r/H$.
Thus one can take $Z\asymp R^\eta$ for every $0\le\eta\le\beta$ with
$\eta<\min(3/2-7\beta/4,1-\beta)$ and save a power against $Z^{-1}$.
In particular the actual length $R/Z\asymp H$ is allowed for
$\beta<1/2$ in this pair estimate.

### 6.1. A mean bound on rational directions

We first strengthen the average used in (14). Let $P_C$ denote
$\sum_{k_0}1/(|k_0||x_0|)$ with the primitive directions as there,
allowing both lengths up to any fixed power of $R$. Then
$$
 T^{-1}\sum_C P_C\lesssim H^{-1}.
 \tag{18}
$$
For dyadic lengths $A_1,A_2$ with $A_1 A_2>U$ the primitive lattice
count in §4.2 already gives $\lesssim 1/U+1/R$ per block. Otherwise
write $k_0=(i,j)$ and $x_0=(p,q)$. Parallelism of $Ck_0,x_0$ implies
$$
 a i q-b j p+u n=0,\qquad n=j q-i p .
$$
For $n\ne0$, the three coefficients $i q,j p,n$ have gcd one.
Indeed they are, up to signs, coefficients of the product of
the primitive linear polynomials $i+jX$ and $q-pX$.
Hence the possible $(a,b)$ lie in a lattice of index $|n|$ and
$u$ is determined. There are $O(H^2/|n|+H+1)$ choices, by counting
one coordinate in a progression of step $d_1=(j p,n)$ and the other
in one of step $|n|/d_1$.

For fixed $n\ne0$ there are $\lesssim A_1 A_2$ primitive pairs of
directions. If both products are nonzero, choose $i p$ and factor
that number and $j q=n+i p$. If one product is zero, the other
has a divisor bound and the entry paired with a zero has at most
$O(A_1+A_2)$ choices. Thus $\sum_{n\ne0}1/|n|$ over these direction
pairs is $\lesssim A_1 A_2$. The normalized contribution is
$$
 \lesssim \frac{H^2+H A_1 A_2}{T}\ll H^{-1}.
$$
If $n=0$, primitivity gives $(p,q)=\pm(j,i)$ and $a i^2=b j^2$.
This specifies at most four primitive choices of $(i,j)$ per block.
There are $\lesssim H$ pairs $a,b$ of the same squarefree part.
For unequal values write $a=f v^2,b=f w^2$ with $f$ squarefree.
Their separation is $\gg\sqrt{fR}$, so $f\ll H^2/R$ and the number
of pairs is $\ll\sum_{f\ll H^2/R}(1+H/\sqrt{fR})^2\lesssim H$.
The equal values contribute $O(H)$. Including the $O(U)$ choices
of $u$ proves (18).

### 6.2. A shifted lattice

Fix a dyadic range $m=|\delta|\asymp B_0$ with $1\le B_0\ll B$.
Put $Z_0=Z B/B_0$, so $Z_0\gg1$ and $Z_0\ll R^2$.
We bound the unweighted discrepancy in this range, divided by $T^2$,
by $\lesssim (B_0/B) E_*$. Use Fourier inversion for $\kappa$ at
variable $y$. For the last diagonal take $\rho=\rho'=yZ/(\delta R)$.
For the half-determinant use
$$
 \rho=\frac{yZD'}{\delta R^3},\qquad
 \rho'=\frac{yZD}{\delta R^3},
$$
by expanding $D's'_* - q_{C'}(v')$. In either case
$|\rho|,|\rho'|\asymp |y| Z_0/(DH)$.
Decompose only the **fixed** amplitude
$W_0^*$ as in §5. Its coefficient sum is bounded absolutely by a
constant. Throughout this proof $L=R^\xi$ for arbitrarily small
fixed $\xi>0$. Truncate $|y|$ and the linear modulation frequencies
at $L/10$, at a cost smaller than any power of $R^{-1}$.
Factors polynomial in $L$ can be absorbed in $\lesssim$ at the end.

The frequencies of the two quadratic sums are now $a_0/d+\rho$
and $a_0/d+\rho'$ respectively, with the second sum conjugated.
Poisson summation in $r$ gives terms indexed by $j\in\mathbb Z$ with
$$
 t=a_0D-jd,\qquad
 |t+\rho d D|\ll Ld/H,\qquad |t|\ll LZ_0 d/H.
 \tag{19}
$$
These are the support bounds after discarding rapidly decreasing tails.
Use $0\le a_0<d$. Each fixed label $(d,a_0,j)$ occupies $y$-length
$O(L/Z_0)$ since $H\rho D$ is linear in $y$ with slope of magnitude
$\asymp Z_0$. The same argument for $C'$
uses $j'=j-a_0\delta/d$, an integer giving the same $t$.
Also $|d(\rho D-\rho'D')|\ll Ld/H$ since $Z\ll h^{-1}$.
For the half-determinant this difference is zero.
All subsequent counts of labels bound the union over the allowed
$y$. Each estimate of their integral then includes the factor $O(L/Z_0)$.

For $t=0$ we have $d\mid g$ and $|y|Z_0\ll L$. The argument in §2
applies with the small-denominator cutoff $U/L^2$ since the smooth
amplitude including the real shift now has derivatives of order $i$
bounded by $O_i(L^i)$ in scaled variables. For larger divisors the
energy bound of §2 holds pointwise in $y$, uniformly because the
shifted weight is independent of $a_0$. Extending the continuous
integrals back over all $y$ costs a rapidly decreasing tail by the
$r$ integral. Thus $t=0$ gives exactly the required continuous
main term times (2), up to mean error
$\lesssim (U^{-1}+H^{-2})/Z_0$.

For $t\ne0$ use (8) with the same integer lattice but the norm
$$
 \max\big(|x|/U,\ (U/d)|k+\rho d F x|\big).
$$
Indeed the differenced linear frequency is $(a_0/d+\rho)F x$.
The alternating form in §3 is unchanged by this shear since $F$
is symmetric. Hence the same packing bound holds. At each fixed $d$
the number of labels in (19) is $O(LZ_0 d/H)$ by counting nonzero
multiples of $b_0=(d,D)$, each with at most $b_0$ lifts. The unit
term costs $\lesssim B_0/(BH)$ after integration because $d\le m\ll B_0$.

When $k=0$ for a shortest point, separate the labels with
$|t|H/d\ll L$. Here (9) applies directly, with the additional
integration factor $O(L/Z_0)$. For larger values take a dyadic range
$|t|H/d\asymp Y_1$ above a sufficiently large multiple of $L$.
Then (19) gives $|\rho|\gg Y_1/(DH)$. As $F$ has both eigenvalues
comparable to $R$, the scaled length is at least
$$
 U|\rho F x|\gg Y_1 |x|/U\ge Y_1 e_0/U,\qquad e_0=d/b_0.
$$
There are $O(Y_1 d/H)$ labels at fixed $d$ and
$e_0\gg H/Y_1$. Thus their total normalized packing cost before
integration is $\ll (Y_1 d/H)/(Y_1 e_0)^2\ll b_0/H^2$.
As in (9), after averaging and integration this gives
$\lesssim (H^{-2}+(Th)^{-1})/Z_0$. Both here and for $t=0$ use
$1/Z_0\le B_0/B$.

For other shortest points take dyadic scales $M,W_0$ as in §4.
The analogue of (10) for some $y$ in the support is
$$
 Ck=t x+d\ell,\qquad \ell\equiv j x\pmod{C\mathbb Z^2},\qquad
 |x|\ll X=\frac{U}{W_0},\quad
 |k|\ll K=\frac{LZ_0 M}{UW_0},\quad
 |\ell|\ll Y=\frac{LV}{W_0}.
 \tag{20}
$$
The congruence follows by writing $k=a_0 F x+d n$. Crucially,
$d\ell=C(k+\rho dF x)-(t+\rho dD)x$, so the bound for $Y$ has no
factor $Z_0$. For parallel points (14) therefore applies with the new
$K$. Since $K X=L Z_0 M/W_0^2$ and $M\ll B_0$, the cost after
integration and (18) is $\lesssim B_0/(BH)$.

### 6.3. Two counts for the nonparallel labels

Fix $C$ as in §4.1. We claim that the number of labels in (19)–(20)
with $\det(\ell,Ck)\ne0$, counting each possible distinct second
minor once, is
$$
 \lesssim \frac{Z_0 R B_0}{W_0^4}.
 \tag{21}
$$
When $M\le B/Z_0$, repeat (12) with (20). The integer divisibility
$t\mid\det(\ell,Ck)$ is preserved. Once $t,a_0,d$ are fixed, $j$ is
determined. Each denominator now admits $O(B_0/M)$ second minors by
counting nonzero multiples up to $O(B_0)$ in (4). Including that
factor gives $\lesssim Z_0^2 R M B_0/(B W_0^4)$, as required.

When $M>B/Z_0$, we count instead with $x,\ell$, which are independent
since $t\ne0$. The number of triples $(x,\ell,j)$ up to reduction
of $j$ modulo $D$ in (20) is
$$
 \lesssim X^2Y^2 .
 \tag{22}
$$
Indeed $\mathbb Z^2/C\mathbb Z^2$ is cyclic of order $D$.
If the class of $x$ has gcd $r_0$ with $D$ in a cyclic coordinate,
there are at most $r_0$ choices of $j\bmod D$. Both $x,\ell$ lie
in the inverse image of the multiples of $r_0$, a lattice of
index $r_0$. Since $Y\le X$ and the two vectors are independent,
this lattice has two independent vectors of length $O(X)$. Slicing
as in §4.2 gives $O(X^2/r_0)$ choices for $x$. Even the trivial
$O(Y^2)$ choices for nonzero $\ell$ suffice. Sum over $r_0\mid D$.

By (19) only $O(1)$ integer lifts of $j\bmod D$ need be considered,
since $|j-a_0D/d|\ll L Z_0/H=o(D)$ for $\xi<1-\beta$. Each lift satisfies
$$
 \left|\frac{a_0}{d}-\frac{j}{D}\right|\ll\frac{L Z_0}{D H}.
$$
Reduced fractions of denominators $\asymp M$ are separated by
$\gg M^{-2}$. Multiplying (22) by their count and by $B_0/M$ gives
$$
 \lesssim \frac{R^2}{W_0^4}
       \left(1+\frac{Z_0 M^2}{R^2 H}\right)\frac{B_0}{M}
 \ll \frac{Z_0 R B_0}{W_0^4},
$$
using $B/Z_0<M\ll B_0\ll B$ and $B=RH$. This proves (21).

The sum of the squared multiplicities of second minors over these
labels is $\lesssim (Z_0B_0/H)(T+H^4)$ by (19) and (4), since
$d\ll B_0$. Substituting into (13) and integrating gives
$$
 \lesssim \frac{W_0^2}{Z_0 T B}
 \sqrt{\frac{Z_0 R B_0}{W_0^4}\frac{Z_0B_0}{H}(T+H^4)}
 \ll \frac{B_0}{B}E_* .
$$
Multiplication by $B/m$ cancels $B_0/B$. Summing over dyadic ranges
and taking $\xi$ arbitrarily small proves (17).

## 7. What is still needed at the return scale

On $|\delta|\asymp B$, the unrestricted congruence has natural count
$U^4H/m\asymp U^2H$ per pair, up to parity and local factors.
The return test requires $s'=R/2+O(H)$, or equivalently
$$
 |q_C(v)-q_{C'}(v')-D r-\delta R/2|\ll |\delta|H .
$$
This selects a fraction of order $h$ on a nondegenerate real slice,
with natural count $h U^2H=H^3$. For $\beta\ge1/2$ the bound in
(17) does not give $o(h)$. Already the unit term in the packing
bound yields only $\lesssim 1/H$ in this calculation. The ratio
$(1/H)/h\asymp R^{2\beta-1}$ ceases to save a power. This identifies
a limitation of the absolute-value argument, without giving a lower
bound for the signed error.

For comparison, [Baier and Chattopadhyay, Theorem 1](https://arxiv.org/pdf/2408.15360#page=2)
treat almost all unit coefficients in a diagonal ternary congruence
modulo a fixed odd modulus. Here the modulus itself is the difference
of two determinants, the coefficients are prescribed by the blocks,
and the extra variable $r$ is short. The symmetric shrinking argument
cited in §3 is classical. The part requiring a separate estimate here
is summing its short witnesses over these dependent moduli and their
multiplicities. No priority claim is made.

This paper estimate concerns an average of integer counts. It leaves
open the [signed distinct-minor estimate](diagonal-v20.md#6-what-remains)
and the short-window asymptotic over primes.

## 8. Formal scope

[PositionShear.lean](../../lean/GrossCrossings/Directional/PositionShear.lean)
proves invariance of the alternating pairing under the shear, the
shifted residual identity, the integer witness and divisibility in
(20), and the primitive coefficient identity used in (18).
[PositionFarey.lean](../../lean/GrossCrossings/Directional/PositionFarey.lean)
proves the interval count used after (22). With integer $M>0$,
reduced denominators up to $2M$ and radius $X/(4M^2)$ about $j/D$,
there are at most $2X+1$ fractions for integral $X\ge0$.
The packing, average over blocks, Fourier estimates and asymptotic
conclusions (3) and (17) are paper proofs.
