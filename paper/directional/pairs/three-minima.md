# Two short directions in a three-dimensional Haar lattice

Choose a covolume-one lattice $L$ in $\mathbb R^3$ with Haar probability.
Write $\lambda_i$ for the least radius of a closed Euclidean ball about zero
containing $i$ linearly independent lattice vectors. These are **lengths**.
We compute the joint lower tail of the first two minima and a coordinate
of the plane they span. The third minimum is unrestricted.

For example, $\Pr(\lambda_2\le1)=1/(2\zeta(3))$. Among these lattices
the fraction with $\lambda_1\le1/2$ is $5/32$, whereas the fraction with
$\lambda_1\le\lambda_2/2$ is $1/16$.

## 1. The exact region

**Theorem 1.** For every $0<a\le b$,
$$
 \Pr(\lambda_1\le a,\ \lambda_2\le b)
 \ \le\ \frac{\frac32 a^4b^2-a^6}{\zeta(3)}.                    \tag{1}
$$
Equality holds **if and only if** $ab^2\le1$. In particular
$\Pr(\lambda_2\le b)=b^6/(2\zeta(3))$ for $0<b\le1$.

Choose a shortest nonzero vector $v$ and a shortest vector $w$
independent of $v$. Their lengths are $\lambda_1,\lambda_2$.
Define the sign-invariant coordinate
$$
 U=\frac{2|\langle v,w\rangle|}{|v|^2}.
$$
It lies in $[0,1]$ by comparison with $w\pm v$. If the choices of the
two unoriented lines are ambiguous, set $U=0$. The convention on ties
will have no effect in the conditional laws below.

**Theorem 2.** Put $E=\{\lambda_1\lambda_2^2\le1\}$. Then
$\Pr(E)=1/\zeta(3)$. Given $E$, the three variables
$$
 \left(\frac{\lambda_1}{\lambda_2}\right)^2,\qquad
 (\lambda_1\lambda_2^2)^2,\qquad U                                  \tag{2}
$$
are independent and uniform on $[0,1]$. Given instead $\lambda_2\le b$,
for any fixed $0<b\le1$, the variables
$$
 \left(\frac{\lambda_1}{\lambda_2}\right)^4,\qquad
 \left(\frac{\lambda_2}{b}\right)^6,\qquad U                        \tag{3}
$$
are independent and uniform on $[0,1]$.

These are statements about an ordinary Haar sample, with the same mass
for each sampled lattice. The proofs first count planes with multiplicity
and then identify the region where this count is an indicator.

## 2. Saturated planes and the four signs

A lattice plane is a two-dimensional real subspace $W$ spanned by lattice
vectors. Give it the **full** rank-two lattice $D=L\cap W$. An ordered
pair $(v,w)$ is a primitive frame if it is a basis of such a $D$.
Equivalently it extends to a basis of $L$, since $L/D$ is torsion-free
of rank one. Requiring each vector separately to be primitive would
allow pairs of index greater than one in $D$.

Call a basis of $D$ reduced if
$$
 r=|v|\le s=|w|,\qquad |t|\le1/2,\qquad
 t=\langle v,w\rangle/r^2 .
$$
A shortest vector of $D$ and a shortest independent companion satisfy
these inequalities. They generate $D$. Indeed, if their span over the
integers had larger index, a nonzero coset would have a representative
$c v+e w$ with $|c|,|e|\le1/2$ by rounding the two coefficients.
For $e=0$ this contradicts minimality of $r$. For $e\ne0$ the length is
strictly less than $s$ by the triangle inequality and independence
(the case $c=0$ is immediate).

Conversely, for a reduced basis write $w=tv+w_\perp$. For integers
$h,l$ with $|l|=1$, the shortest $hv+lw$ occurs at $h=0$ since
$|t|\le1/2$. If $|l|\ge2$, its squared perpendicular length is at least
$4(s^2-r^2/4)\ge3s^2$. Thus $r,s$ are exactly the plane minima.
If $r<s$ and $|t|<1/2$, the shortest vector is unique up to sign,
and so is the shortest independent companion. The ordered reduced
bases are precisely $(\pm v,\pm w)$ with independent signs.
The ordering by length already fixes which vector comes first.

We use the [primitive-frame mean formula of Strömbergsson and
Södergren, Theorem 2.5, (2.7)](https://arxiv.org/pdf/2211.05454v1#page=7),
which credits Macbeath and Rogers (1958), Theorem 1 and formula (13).
It applies to nonnegative Borel tests of ordered primitive $k$-frames
for $1\le k<n$. For $(n,k)=(3,2)$ it gives
$$
 \mathbb E\sum_{(v,w)\ {\rm primitive\ frame}} f(v,w)
 =\frac1{\zeta(3)\zeta(2)}
   \int_{\mathbb R^3\times\mathbb R^3} f(v,w)\,dv\,dw .          \tag{4}
$$
Frames with $r=s$ or $2|\langle v,w\rangle|=r^2$ lie in a finite
union of proper polynomial zero sets. Applying (4) to their indicator
shows that almost surely **no** plane has such an exceptional frame.
Hence the divisor four is justified in the mean. The same argument
applies to $rs^2=1$ and to a prescribed positive value of either length.
All counts are measurable by enumeration in a lattice basis.

## 3. Counting with multiplicity

For a reduced frame use $v$ in spherical coordinates and $w=tv+w_\perp$
in the direction of $v$ and its perpendicular plane. The spherical factor
is $4\pi r^2\,dr$. The longitudinal Jacobian is $r\,dt$, and polar
coordinates in the perpendicular plane give $2\pi s\,ds$ at fixed $r,t$,
since $|w_\perp|^2=s^2-r^2t^2$. The entire range
$0<r\le s$, $-1/2\le t\le1/2$ is available. Under $u=2|t|$,
Lebesgue measure $dt$ on this interval pushes forward to $du$ on $[0,1]$.

Apply (4), divide by four and use $\zeta(2)=\pi^2/6$. For every
nonnegative Borel function $\phi$ of the two plane minima and $u$,
$$
 \mathbb E\sum_W\phi(r_W,s_W,u_W)
   = \frac{12}{\zeta(3)}
      \int_{0<r\le s}\int_0^1 \phi(r,s,u)\,r^3 s\,du\,dr\,ds.    \tag{5}
$$
Here $u_W$ uses the reduced basis of the saturated plane and is
invariant under its four sign choices. Values on the exceptional set
may be assigned arbitrarily and measurably.

Let $N(a,b)$ count the planes with $r_W\le a$ and $s_W\le b$.
The event in (1) is precisely $N(a,b)\ge1$. One direction follows by
taking the span of a shortest vector and its shortest independent
companion in $L$, and the reverse follows by inclusion of $D$ in $L$.
Equation (5) gives
$$
 \mathbb E N(a,b)=\frac{12}{\zeta(3)}
   \int_0^a r^3\!\int_r^b s\,ds\,dr
 =\frac{\frac32 a^4 b^2-a^6}{\zeta(3)}.                           \tag{6}
$$

**Proof of Theorem 1.** If two distinct planes qualify, take a shortest
vector in the first plane, its companion and a vector from a reduced
basis of the second plane outside the first. They are independent and
have lengths at most $a,b,b$. Their absolute determinant is a positive
integer and is at most $ab^2$. Thus for $ab^2<1$ the count is at most
one. At $ab^2=1$ multiplicity would require a shortest vector in a
qualifying plane to have length exactly $a$, a null event by (4).
For instance $\operatorname{diag}(1/4,2,2)\mathbb Z^3$ has two qualifying
planes at $(a,b)=(1/4,2)$. The boundary assertion is almost sure.

If $ab^2>1$, then $b>1$. Take $\max(1,a^{-1/2})<t<b$.
In $\operatorname{diag}(t^{-2},t,t)\mathbb Z^3$ the first basis vector
has length strictly below $a$, and the two others have lengths strictly
below $b$. The same strict inequalities persist on an open neighborhood
of the matrix in $\mathrm{SL}_3(\mathbb R)$. Its image in lattice space
has positive Haar measure and two distinct qualifying planes throughout.
Thus $\Pr(N(a,b)\ge1)<\mathbb E N(a,b)$, proving the exact range.

## 4. Two ways to condition

**Proof of Theorem 2.** A plane with $rs^2<1$ contains every vector of
$L$ of length at most $s$, by the same determinant bound. Its two minima
are therefore the ambient minima. No other such plane exists, since it
too would have to realize the same ambient lengths and contain both
vectors. Conversely the plane of the ambient first two minima qualifies
whenever $\lambda_1\lambda_2^2<1$. Equality is null by (4).
Thus throughout $rs^2\le1$ formula (5) is the actual joint law on $E$.

The coordinates $X=r/s$ and $Y=rs^2$ map this region bijectively to
$(0,1]^2$, with $s=(Y/X)^{1/3}$ and absolute Jacobian
$|\partial(X,Y)/\partial(r,s)|=3r$. Since $r^2s=XY$, (5) becomes
$$
  \frac{4XY}{\zeta(3)}\,dX\,dY\,du .
$$
This proves (2) and the probability of $E$. In particular, under $E$,
$6\log\lambda_2=\log(Y^2/X^2)$ has density $e^{-|t|}/2$ on the real
line, as the difference of independent unit exponentials.
Exactly half this conditional mass lies above $\lambda_2=1$.

The region $s\le b\le1$ lies inside $E$. In coordinates $X=r/s$,
$V=s/b$ its measure is
$$
 \frac{12 b^6}{\zeta(3)} X^3 V^5\,dX\,dV\,du
       \qquad(0<X,V\le1).
$$
Dividing by $b^6/(2\zeta(3))$ proves (3). If one samples the four
sign choices uniformly, the signed $t$ itself is uniform on
$[-1/2,1/2]$ and independent of the two length coordinates in each law.
The absolute coordinate $U$ requires no auxiliary randomization.

## 5. Fixed thresholds for Gross lattices

Use [Pham, equations (1.1)–(1.5)](https://arxiv.org/pdf/2611.18167v1#page=2).
For primes $p\ge7$, sample a geometric isomorphism class $[E']$ of
supersingular elliptic curves over $\overline{\mathbb F}_p$ uniformly
or with probability proportional to $1/|\operatorname{Aut}(E')|$.
For $\mathcal O=\operatorname{End}(E')$, let $L^0$ be the trace-zero
sublattice and $\Lambda=(\mathbb Z+2\mathcal O)\cap L^0$ the Gross
lattice, both with the reduced norm. In (1)–(3) use the **normalized**
lengths of $\Lambda$ obtained by dividing by $(2p)^{1/3}$. For $L^0$
the corresponding divisor is $(p/2)^{1/3}$.
These follow from the determinants $4p^2$ and $p^2/4$, respectively,
in [Pham, (1.9)–(1.10)](https://arxiv.org/pdf/2611.18167v1#page=4).
The mark $U$ is unchanged by this rescaling. Inner products use
$\langle v,v\rangle=q(v)$.

**Corollary.** For either family and either sampling law, the joint CDF
at every fixed $0<a\le b$ tends to the Haar probability of (1).
Consequently the limit equals its displayed upper bound exactly when
$ab^2\le1$. The conditioning probabilities in Theorem 2 tend to the
positive constants stated there. For either triple in (2) or (3),
the conditional probability of any fixed box
$[0,x]\times[0,y]\times[0,z]\subseteq[0,1]^3$ tends to $xyz$.

For the two-length assertion use [Pham, Theorem B(1)](https://arxiv.org/pdf/2611.18167v1#page=4).
Each fixed sphere is Haar-null as a lattice-vector incidence event by
the one-vector case of the mean formula, taking the countable union
over multiples of primitive vectors. Thus the rectangles are continuity
sets. The boundary of $E$ has zero measure by §4.

For the marked assertion use the full weak convergence of shapes in
[Pham, Theorem A](https://arxiv.org/pdf/2611.18167v1#page=4).
On the interiors of the conditioning events, almost surely the two
minimizing unoriented lines are unique by §§2–4. Near such a lattice
a fixed bounded ball involves only finitely many candidate integer
vectors in nearby bases, by local boundedness of the inverse basis
matrix. Hence the minimizing lines vary continuously there and so
does the mark. This finite comparison also gives Borel measurability
with the tie convention above. The remaining box boundaries have
zero conditional mass by the product laws. Weak convergence applied
to the numerator and denominator now gives the assertion.
This application uses fixed thresholds as $p$ tends to infinity through
primes. It supplies no convergence rate for the indicators or conclusion
for moving thresholds or uniform sampling of maximal-order types.

## 6. Scope and checks

[Forrester, §4.4](https://arxiv.org/pdf/1604.07462#page=19) studies
three-dimensional shortest bases numerically.
[Xing, Theorem 2.13](https://arxiv.org/pdf/2212.14373#page=18)
gives small-radius bounds for a single successive minimum.
The calculation here evaluates a joint law on an explicit region
using the classical frame formula. No priority claim is made.

Run [the standard-library check](check_three_minima.py) from the repository root.

~~~sh
python -B -O paper/directional/pairs/check_three_minima.py
~~~

After cancelling the common zeta factor the script integrates polynomial
slices using exact rational arithmetic. It checks the rectangle intensity,
both conditional laws, and four rational lattice examples by exhaustive
short-vector enumeration.

In each example the integer coordinate triples of two independent
vectors have cross product $N$. Dividing $N$ by the gcd of its entries
and fixing the sign gives a unique key for their plane. The original
pair is a primitive frame precisely when that gcd is one, since completing
it to a determinant-one basis amounts to solving $N\cdot z=1$ over
$\mathbb Z^3$. Thus the script counts planes and reduced primitive
frames separately. The four examples give respectively $(1,4)$,
$(1,8)$ at a shear tie, $(2,8)$ at the determinant boundary and
$(2,8)$ beyond it. The Haar mean formula and Pham's theorems are
external inputs to the paper proof.
