# The spectrum of the largest first excess

Research note, 16 December 2026. This is a paper proof. It uses the
[directional theorem](../directional.tex),
the [limit notes](../limits/README.md)
and their conventions for primitive vectors, ordered pairs and $B(p)$.
See the [verification guide](CHECKS.md) for the exact Lean hypotheses and the finite computations.

## Result

Put $Z_p=B(p)/p$ and $a_0=1/6$. The empirical probability measures

$$
\frac1{\pi(X)}\sum_{p\le X}\delta_{Z_p}
$$

converge weakly to a purely atomic probability measure. The atoms are
exactly the cluster values strictly above $a_0$. Each is rational and has
positive rational mass determined by a finite test below. They form an
infinite set, finite above every fixed $t>a_0$, with $a_0$ as its only
accumulation point. The complete cluster set is the set of atoms together
with $a_0$. In particular $a_0$ is in the support but has zero mass.

For every real $t>a_0$ the finite cutoff is

$$
 R=R(t)=\max\left\{300,\left\lfloor\frac{6}{t-1/6}\right\rfloor\right\},
 \qquad L=\operatorname{lcm}(1,\ldots,R).
$$

For a unit residue $r$ modulo $L$, let $S_R(r)$ be the maximum of $a_0$
and the scores obtained below for $3\le d\le R$ using $r\bmod d$.
For $s\ge t$ the mass is exactly

$$
\mu(\{s\})=\frac{\#\{r\in(\mathbb Z/L)^\times:S_R(r)=s\}}{\varphi(L)}.
$$

Thus a proposed rational $s>1/6$ is a cluster value precisely when the
numerator is positive with $t=s$. Testing individual axes without also
testing their competitors would give only candidate values.

## 1. Fixed axes and the residue test

Fix $d\ge3$ and a unit $r$ modulo $d$. Throughout this step $p$ is a
sufficiently large prime congruent to $r$ modulo $d$. It suffices to take
$p\ge\max(4096,d^3)$. An ordered pair with left minimum $d$ has its first
excess by $d$ if the right lattice fails to represent $d$ primitively.
Otherwise $d^2<4p$ and the plane determinant bound forces the primitive
representative on the right to be shortest as well. A shorter independent
vector would violate the bound, and a shorter vector on the same line
would violate primitivity. Both shortest shells are a single sign pair.

Use all integer triples $0\le W\le k\le b$, $k>0$ with
$4kb-W^2=d$ and $\gcd(k,b,W)=1$. For each use all $u,v$ modulo $d$ with

$$
 r\equiv-ku^2+Wuv-bv^2\pmod d.
$$

Write $F=bx^2-Wxy+ky^2$ and
$\lambda(x,y)=(Wu-2bv)x+(Wv-2ku)y$.
The short-axis parametrization in the directional paper gives

$$
 M=\begin{pmatrix}2k&W&v\\W&2b&u\\v&u&2c\end{pmatrix},
 \qquad c=(p+ku^2-Wuv+bv^2)/d,\qquad
 dN=4pF+(dz+\lambda)^2.
$$

These are all the required models, with possible repetitions. The
principal minors are $2k,d,2p$. Every vector off the last axis has norm
at least $4p/d>d$. Conversely, reducing the block over a shortest axis
gives this list. Every common prime factor of $k,b,W$ would divide $p$
and $d$, which is impossible. Changing a representative of $u,v$ by a
multiple of $d$ changes $\lambda$ by a multiple of $d$ times an integral
linear form, absorbed by a unimodular change of $z$.

For an integer $1\le m<d/8$ let $j_m$ be the largest positive integer
whose square divides $m$. Associate to a model $X$ the subset
$P_X(m)$ of $\mathbb Z/(d j_m)$ given by the following rule. For every
integer solution $F(x,y)=m$ take $g=\gcd(|x|,|y|)$ and include all
residues of

$$
 T=\lambda(x,y)+dz,\qquad z\bmod j_m,\quad \gcd(z,g)=1.
$$

This is finite. Completing squares gives $dx^2\le4km$ and $dy^2\le4bm$.
Since $g^2\mid m$, we have $g\mid j_m$. Thus membership is precisely
the condition that an integer $T$ admit a primitive lift at layer $m$.
The set is invariant under $T\mapsto -T$. The axis is omitted since its
primitive contributions agree.

For two models take the first $m$ with $P_X(m)\setminus P_Y(m)$
nonempty. If there is none this ordered choice gives no score. Otherwise
record the score $4m/d$. More precisely, let $T_0$ have smallest absolute
value among all representatives of the difference at that $m$. Then

$$
 h^+(X,Y)=\frac{4pm+T_0^2}{d}.
$$

To prove this, first restrict to $n<p/2$. Then $m<d/8$ and $|T|<p$.
If two lifts on either side give the same $n$, their $T$-squares agree
modulo $4p$. By parity and the two half-factors argument in Section 1 of
the limit notes, the absolute $T$ and hence $m$ are equal. Conversely
equal $m,|T|$ give the same norm. Below $p$ each nonempty shell has
exactly one sign pair, so strict primitive excess is precisely a missing
primitive representation on the right.

Every nonempty residue difference has a representative with
$T_0^2\le d^2 j_m^2/4\le d^2m/4<d^3/32$. This gives $n<p/2$ because
$d-8m\ge1$ and $2T_0^2<p$. It also gives $T_0^2<4p$, so the first
differing layer beats every higher layer. A nonempty difference therefore
certifies distinct types. The directional bound
$\lfloor(8p+121)/23\rfloor<p/2$ ensures that all distinct ordered types
have a difference in the tested range. No identification of duplicate
models is needed for taking maxima.

In particular a fixed axis gives finitely many rational limiting slopes
depending only on $p\bmod d$. Each positive score $s$ gives an actual direction
with ratio $s+O_d(1/p)$, at least $s$. This statement holds throughout
the residue class once the stated size bound is met.

## 2. Uniform truncation

For $d\ge300$ use the two centered lifts and the alternatives of
Section 4 of the limit notes. Their proof uses no special progression
once $d/p$ is small. This is uniform because $27d^3\le256p^2$.
For example $p\ge4096$ gives $d/p<1/5$, which suffices for the norm
tests. In particular one must include the unsaturated alternative at
$k=4$. Its primitive witness has norm $d+g-2t'\le p/6+d$ where $t'$
denotes the absolute first pairing. For $k\ge7$ one has
$1/k+k/d\le1/6$ by separating $k=7$ and using $3k^2\le d$ otherwise.
The first two alternatives and the third basis norm for $k\ge7$ are
also bounded by $p/6+d$. At $k=6$, the centered third norm is at most
$p/6+pW^2/(6d)+d/4$ with $W^2\le36$. Consequently, uniformly,

$$
 \frac{h^+(X,Y)}p\le\frac16+\frac6d+\frac dp.
$$

For $d>R$ the right side is at most
$1/6+6/(R+1)+(256/27)^{1/3}p^{-1/3}$. Its limiting upper bound is
strictly below $t$, including when $6/(t-1/6)$ is an integer.
The finitely many fixed axes with $d\le R$ are handled by Section 1.

## 3. A shorter test for large fixed axes

For each fixed $d\ge300$ one can omit the residue profiles of Section 1
if only scores above $1/6$ are wanted. The full list of such directional
scores at $r$ consists of

$$
 \frac{4b}{d}=\frac16+\frac{W^2}{6d},\qquad
 d=24b-W^2,\quad 1\le W\le6,\quad 6\le b,\quad \gcd(6,b,W)=1,
 \qquad r\equiv -6u^2+Wuv-bv^2\pmod d
$$

for some integers $u,v$. To see necessity, the first two alternatives
and the unsaturated alternative have limiting slope at most $1/6$.
The same holds for $k\ge7$. Thus $k=6$. In this case $g/p\to24/d<1/6$,
so both norms $d,g$ have primitive representatives on the right. The
corresponding planes have determinant $24p$ by transfer. They are both
saturated since the square of the saturation index divides 6. The
primitive counts from the planes agree. Off the plane $x=0$ in $X$ the
least projected value of $F$ is $b$. Indeed $|x|\ge2$ costs at least
$4b-6>b$, and $|x|=1$ costs at least $b$, attained at $y=0$.
The first excess is therefore between $4pb/d$ and the third centered
norm $(4pb+s^2)/d$ with $|s|\le d/2$, by three-norm rigidity. This
forces the displayed score and $W\ne0$.

For sufficiency, the [explicit second completion](long-axis.md) gives the
exact first excess. When $W=6$ two directions tie in the projection and
the centered lifts break that tie. Here is a second argument using the
plane classification. Use the given model $X$ and its plane of norms $d,g$.
For large $p$ this is a reduced plane with $d<g<p/6$ and determinant
$24p$. We recall why it has a partner. Its binary polynomial is
primitive, since an odd common factor would have square dividing $24p$,
and even diagonal entries would force both glue coordinates even and
$4\mid\det M$ by the adjugate identity in Section 1 of the limit notes.
After a change of basis put a value $n$ coprime to 24 first. Then
$n\equiv-y^2\bmod24$ for one glue coordinate $y$, so $n\equiv23$.
As in [the completion argument](../limits/counting.md),
this plane has exactly two inequivalent completions. Its minimum is at
least 300, so reduction is strict and its only isometries are $\pm I$.
All vectors of norm below $p/6$ lie in the plane and generate it.
Equivalently, if the off-diagonal pairing in the new plane basis is $r'$,
then $y$ is one of $\pm1,\pm5$ modulo 12 and the other glue coordinate
is determined by the congruence $xy\equiv r'\bmod12$. Changing both
coordinates by an overall sign or by multiples of 12 gives equivalent
completions, and Sections 2–3 of the limit notes construct both.
Thus $X$ has a distinct partner $Y$ with the same saturated plane.
The two bounds just proved again give slope $4b/d$ in the direction
from $X$ to $Y$.

This gives a candidate list independent of any real cutoff. It consists
of the finite short-axis scores for $3\le d<300$, and the displayed
six families for $d\ge300$. The maximum test is still necessary.

## 4. Exact decision, weights and convergence

Fix $t>1/6$. For $r$ a unit modulo $L$, if $S_R(r)\ge t$, then
$Z_p=S_R(r)+O_R(1/p)$ and $Z_p\ge S_R(r)$ for all sufficiently large
primes $p\equiv r\bmod L$. Indeed each fixed-axis score is attained
to this accuracy and all omitted axes stay below $t$ by a fixed gap.
If $S_R(r)<t$ then $\limsup_{p\equiv r\bmod L} Z_p<t$ by the same
gap and finiteness of the remaining list. Hence a putative cluster value
$s\ge t$ must equal some $S_R(r)$ by passing to a fixed residue
subsequence. Conversely every such $S_R(r)$ occurs as a cluster value
by Dirichlet's theorem. This proves the finite decision rule and local
finiteness above $1/6$.

Frequencies are taken relative to all primes in increasing order. By the
[prime number theorem in arithmetic progressions for fixed modulus](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/fixed%20progressions.pdf#page=2)
each unit class has frequency $1/\varphi(L)$. For any rational
$s>1/6$ the proportion of primes carrying the limiting score $s$
is therefore the stated mass when $t\le s$. This count is independent
of the cutoff. Increasing $R$ only refines residue classes and the
added axes cannot reach $t$. In particular the mass is not a claim that
$Z_p$ equals $s$ at a positive proportion of primes.

To see that these masses exhaust probability, take any $m$ distinct
primes $D_i>300$ with $D_i\equiv23\bmod24$. For each $D_i$ and each
prime $p$ with $(p/D_i)=-1$, the congruence $6u^2\equiv-p\bmod D_i$
has a solution since $(6/D_i)=1$ and $(-1/D_i)=-1$. Take $W=5$,
$v=0$, $b=(D_i+25)/24$. Section 3 gives a score
$s_i=1/6+25/(6D_i)$ throughout these residues. This lower bound
requires no congruences at other primes. Put $t_m=\min_i s_i$.
Each $D_i$ is at most $R(t_m)$, so CRT gives

$$
 \sum_{s\ge t_m}\mu(\{s\})\ \ge\ 1-2^{-m}.
$$

Indeed the simultaneous square residues have proportion $2^{-m}$.
All finite-cutoff masses sum to at most one. Thus the countable
sum is one and $\mu(\{1/6\})=0$.

Finally let $f$ be bounded continuous. On the classes with
$S_R(r)\ge t_m$ the empirical average of $f(Z_p)$, normalized by all
primes, tends to $\sum_{s\ge t_m}\mu(\{s\}) f(s)$. The omitted classes
and omitted mass together cost at most $2^{1-m}\|f\|_\infty$ in the
limiting comparison. Letting $m$ grow proves weak convergence.
The limit notes give the uniform eventual lower bound $Z_p\ge1/6$
and infinitely many distinct cluster values $1/6+25/(6D)$ tending to
$1/6$. These finish the classification and show why the endpoint
belongs to the support even though it carries no mass.


## 5. Boundaries and the geometric inputs in Lean

For $t>1/6$, the prime frequency of **either** $Z_p<t$ or $Z_p\le t$
is $\mu([1/6,t))$. Indeed the fixed-axis correction at a positive
score is strictly positive. If $T_0=0$ then $d\mid4pm$ even though
$p$ is a unit modulo $d$ and $0<4m<d$. On all other residue classes
the finite cutoff argument eventually decides the strict inequality.
In particular the limiting mass at a score is the frequency of
approaching it in the associated residue classes. Equality to that
score has frequency zero. The distinction matters at $7/40$ in the
[exact formula](tail.md).

Here is the geometric justification for strengthening the input
of the [limit reduction](../limits/README.md) to
[RefinedExtremal](../../../lean/GrossCrossings/Directional/SlopeConnection.lean).
Choose a maximizing direction with first excess $H=B(p)$. Reduce the
block even when $d<300$. We have $H<p/2$ by the directional bound and
$d<p/2$ for large $p$ by the volume estimate. The four alternatives
of Section 4 of the limit notes still hold. Indeed, in the branch
$H>d,g$ one already has $d+g<p$. If also $H>l$, then $l<p$, so
three-norm rigidity applies. These are the only short-norm tests used
in that argument. If $H>d$, a primitive witness is off the shortest
axis and hence $dH\ge4pk$. If $H>d+g$ and $k=6$ or $7$, the common
plane is saturated on both sides since its saturation index squared
divides $k$. Its primitive contributions cancel. An excess requires
a vector with $x\ne0$, so $dH\ge4pb$ by reduction of $F$. These are
the two extra lower estimates. For $k\ge8$, Lean obtains the latter
estimate directly from $24b\le d$ and the global bound $6H\ge p$.
The local obstruction $(-d/p)\ne1$ for $d<p$ is unchanged from
Section 4 of the limit notes. This proves the additional input on paper.

[Next, the explicit weights and their five infinite families](tail.md)
