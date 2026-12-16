# Counting pairs with a common short plane

Choose an ordered pair of distinct maximal-order types uniformly at the
prime $p$. With the notation of [typical pairs](typical-pairs.md), put

$$
 y_-=\min(h_X,h_Y),\qquad y_+=\max(h_X,h_Y),\qquad D_p=(2p)^{2/3}.
$$

The same leading term governs both directions, even if we start with
a condition on only one of them. The key point is that a proper
enlargement of a transferred plane forces an early primitive excess.

## Results

Write $h(D)$ for the proper class number of primitive positive binary
forms of discriminant $D$, with value zero for invalid discriminants.
For $k\ge2$ set

$$
 r_k=\omega(k),\qquad m_k=2^{r_k-1},\qquad
 P_k(p)=\frac{h(-16kp)}{2^{r_k+1}}
       +[kp\equiv3\pmod4]\frac{h(-kp)}{2^{r_k}},
 \qquad B_k(p)=\binom{m_k}{2}P_k(p).
$$

**Fixed cutoffs.** For each fixed integer $K\ge2$, as $p$ tends to
infinity through the primes, for either choice of sign,

$$
 \#\{(X,Y): X\ne Y,\ y_\pm>p/K\}=\sum_{k=2}^{K} B_k(p)+O_K(1).
 \tag{1}
$$

Subtracting at consecutive cutoffs isolates the individual layer.
An index $k$ that is a prime power contributes zero. At $K=6$ this gives $h(-96p)/8+O(1)$
ordered pairs, consistent with the [exact correction](../spectrum/correction.md).
The second class number in $P_k(p)$ comes from planes whose norm
polynomial has content four.

**Moments.** Fix $s\ge9/2$ and take any of the functions

$$
 \Phi(x,y)=x^a y^b\quad(a,b\ge0,\ a+b=s),\qquad
 \min(x,y)^s,\qquad \max(x,y)^s.
$$

Omit zero exponents. Let $T_p$ be the number of types and write
$\mu_\Phi=\mathbb E[\Phi(U,V)]$ for the [Haar limit](typical-pairs.md).
For every $\epsilon>0$,

$$
 \mathbb E_p \Phi(h_X/D_p,h_Y/D_p)=\mu_\Phi+
 \frac{(p/D_p)^s}{T_p(T_p-1)}
       \sum_{k\ge2}\frac{B_k(p)}{k^s}
 +o(1)+O_{s,\epsilon}\left(p^{s/3-3/2-1/10+\epsilon}\right).
 \tag{2}
$$

For $s>9/2$ the term containing the series is asymptotic to the entire
moment, since its $k=6$ summand alone is $p^{s/3-3/2+o(1)}$ by the
class number bounds in [typical pairs, §4](typical-pairs.md).
At $s=9/2$ this gives

$$
 \mathbb E_p \Phi(h_X/D_p,h_Y/D_p)=\mu_\Phi
   +\sum_{k\ge2}\frac{72}{\pi\,2^{r_k} k^4}\binom{m_k}{2}
       \left(2L(1,\chi_{-16kp})+
                 [kp\equiv3\pmod4]L(1,\chi_{-kp})\right)+o(1).
 \tag{3}
$$

Both (2) and (3) also hold for independent geometric supersingular
$j$-invariants sampled uniformly or with inverse-automorphism weights,
conditioned on distinct Frobenius orbits. Section 7 checks the weights
on the rare pairs.

Omit any term with a false indicator before evaluating the character.
Here $\chi_D$ is the Kronecker character of the order discriminant $D$,
with Euler factors at primes dividing $D$ omitted. To obtain (3), use
$T_p=p/24+O_\epsilon(p^{1/2+\epsilon})$ and
$h(D)=\sqrt{|D|}L(1,\chi_D)/\pi$ for $D<-4$, by
[Dirichlet's formula, Theorem 16.1](https://people.reed.edu/~jerry/361/lectures/iqclassno.pdf#page=36)
and [the order formula, (2.17)](https://arxiv.org/pdf/2002.03232#page=13).
The prefactor in (2) is $(72/\sqrt p)(1+O_\epsilon(p^{-1/2+\epsilon}))$
at this degree. The series in (3) is $O(\log(2p))$ by periodicity,
partial summation and $2^{\omega(k)}\ll_\epsilon k^\epsilon$, so the
replacement error tends to zero.

## 1. Completion labels

Take an odd prime $p$, an integer $k\ge2$ with $p\nmid k$, and a
positive integral binary Gram matrix

$$
 J=\begin{pmatrix}d&u\\u&e\end{pmatrix},\qquad de-u^2=4kp.
$$

A saturated embedding allows us to take the plane basis first in a
Gross lattice basis. By [the matrix description](../limits/README.md)
the polar matrix and the norm in those coordinates have the form

$$
 M=\begin{pmatrix}C&q\\q^t&2k\end{pmatrix},
 \qquad C=\frac{\operatorname{adj}J+qq^t}{2k},\qquad
 G(v,z)=J\left(v-\frac{zq}{2k}\right)+\frac pk z^2 .
 \tag{4}
$$

We also write $J(v)=v^tJv$. In fact the two conditions $M$ even
integral and $\det M=2p$ reduce exactly to the following congruences
on $q=(x,y')^t$ modulo $2k$.

$$
 x^2\equiv-e\pmod{4k},\qquad (y')^2\equiv-d\pmod{4k},
 \qquad xy'\equiv u\pmod{2k}.
 \tag{5}
$$

The squares are well defined modulo $4k$. Given a solution, the
Schur complement is $\operatorname{adj}J/(2k)$, proving positivity
and the determinant assertion. Inverting $M$ gives (4) for its
adjugate, and the matrix description realizes a genuine type.
Changing $q$ by $2k$ times an integral column amounts to changing the
third lift. Negating $q$ reverses the quotient generator.

For each prime $\ell\mid k$ at least one coordinate of a solution is
a unit at $\ell$. Otherwise

$$
 p=k\det C-q^t(\operatorname{adj}C)q/2
$$

would be divisible by $\ell$, since $C$ has even diagonal.
Thus no such $\ell$ divides the content $g=\gcd(d,2u,e)$.
No other odd prime can divide $g$ either, as its square would divide
$4kp$. If $g$ is even then both coordinates are even by (5),
so $4\mid d,e$, $2\mid u$ and $k$ is odd. Now $de-u^2=4kp$ forces
$u/2$ odd, $g=4$ and $kp\equiv3\bmod4$. This leaves two cases.

**Content one.** Place a primitively represented unit modulo $4k$
first, so $d$ is a unit. Such a vector exists by primitivity of
$[d,2u,e]$. For each prime dividing the modulus one of $(1,0),(0,1)$
or $(1,1)$ gives a unit. Combine the choices by CRT and divide out
the coordinate gcd. In this basis a solution exists exactly when
$-d$ is a square modulo $4k$. Each root $y'$ determines $x$ modulo
$2k$ by the product congruence. Squaring that congruence modulo $4k$
and using $de-u^2=4kp$ gives the other square condition.

When solvable, the number of unit square roots is $2^{r_k+1}$ modulo $4k$. Indeed each
odd prime power contributes two, while the power of two contributes
two modulo $4$ or four modulo $2^j$ for $j\ge3$. The last count follows
by solving $b^2=1$ for odd $b$ modulo $2^j$, since one of $b\pm1$
has valuation one. Projecting these roots to classes modulo $2k$ identifies exactly
two lifts per class. The square congruence is still imposed modulo $4k$.

**Content four.** The primitive form $[A,B,C']=[d/4,u/2,e/4]$ has
discriminant $-kp$. Conversely any such primitive form yields the
matrix $J$ by multiplying its polynomial by four. Place a unit
modulo $k$ first as above. With $x=2a$, $y'=2b$, (5) becomes

$$
 b^2\equiv-A,\qquad 2ab\equiv B,\qquad a^2\equiv-C'\pmod{k}.
$$

The first two imply the third because $B^2-4AC'=-kp$.
Thus $-A$ must be a square modulo $k$, and this suffices.
There are again $2^{r_k}$ labels before taking signs.

In either case changing the plane basis by $U\in\mathrm{GL}_2(\mathbb Z)$
transports the labels by $q\mapsto U^{-1}q$ as seen from (4).
None of the labels equals its negative modulo $2k$, by the unit
condition at each divisor of $k$. This proves the count $m_k$ up to
sign. At $k=1$ the two parities in (5) alone fix the label, giving
at most one completion.

## 2. Counting proper classes

The criteria above depend only on the square class of a unit value.
For content one use modulus $n=4k$ and discriminant $D=-16kp$.
For content four use $n=k$ and $D=-kp$, in the case $kp\equiv3\bmod4$.
For a primitive reduced or unreduced form of the indicated discriminant
write $a$ for a unit leading value. If $b$ is any other unit value,
then $ab$ is a square modulo $n$. Indeed in the first case

$$
 d\,J(v_1,v_2)=(dv_1+uv_2)^2+4kp\,v_2^2,
$$

and in the second case

$$
 4A(Av_1^2+Bv_1v_2+C'v_2^2)=(2Av_1+Bv_2)^2+kp\,v_2^2
$$

with $2$ invertible modulo $k$. Thus unit values give a well-defined
map to $(\mathbb Z/n)^\times/((\mathbb Z/n)^\times)^2$, even under
improper equivalence. On the proper class group this is a homomorphism.
Choose concordant forms with coprime leading coefficients both prime
to $n$, and take the composite whose leading coefficient is their
product, as in [Charlton, Lemma 7.6 and Theorem 7.8](https://www.math.uni-hamburg.de/personen/charlton/teaching/primes_17/primes.pdf#page=57).

The map is onto. Prescribe any unit residue modulo $n$ and lift it to
a unit modulo $\operatorname{lcm}(n,8)$. For primes $\ell$ in this
lifted class the factor $(-k/\ell)$ and the reciprocity sign for
$(p/\ell)$ are fixed. Because $p\nmid 2k$, we can choose the residue
modulo $p$ to force $(D/\ell)=1$ and obtain such a prime
$\ell\nmid 2kp$ by Dirichlet's theorem. Choose $b$ of the parity of
$D$ with $b^2\equiv D\bmod\ell$. Then
$[\ell,b,(b^2-D)/(4\ell)]$ is integral and primitive, realizing the
prescribed unit class.

For a finite abelian group the index of the squares equals the number
of square roots of one. The indices here are therefore $2^{r_k+1}$
and $2^{r_k}$, respectively. Taking the fiber of the class of $-1$
gives exactly $P_k(p)$ proper classes of completable planes.

## 3. From labels to pairs

Take a reduced basis $2|u|\le d\le e$. These are the two successive
squared minima in the plane, since centering a vector of second
coordinate $\pm1$ gives minimum $e$ and larger second coordinates
give norm at least $4(e-u^2/d)\ge3e$. Suppose $e<p/k$ and $4e<p$.
Reduction is strict and $u\ne0$. Otherwise one of

$$
 de=4kp,\qquad d(4e-d)=16kp,\qquad(d-u)(d+u)=4kp
$$

would express a multiple of $p$ as a product of two positive integers
below $p$. A plane automorphism must preserve the shortest line.
The strict inequality $0<2|u|<d$ then forces it to be $\pm I$ by
comparing the second basis vector and its pairing with the first.

In each completion, the vectors below $p/k$ generate precisely the
plane, by (4). A lattice isometry therefore restricts to $\pm I$ on
the plane and induces a sign on the quotient. Comparing the cross
terms in (4) gives $q'\equiv\pm q\bmod 2k$. Consequently there are
exactly $m_k$ distinct types for this unoriented plane. It accounts
for $m_k(m_k-1)$ ordered pairs, or $\binom{m_k}{2}$ per proper class,
since it splits into two proper classes. A pair recovers the plane
as the span of the vectors up to its second squared minimum, so it cannot be counted a second
time at another determinant.

Every such pair satisfies

$$
 \frac pk\le h_X,h_Y\le\frac pk+\frac{d+e}{4}
 \tag{6}
$$

provided the upper bound is below $p$. The lower bound follows from
(4) and saturation, which preserves primitivity in the plane.
For the upper bound, center a lift of the quotient generator along
the projection of the second basis vector and then along the first.
Its squared norm is at most $p/k+(e-u^2/d)/4+d/4$. If the other type
also represented this third basis norm, all three basis norms below
$p$ would match, contrary to [three-norm rigidity](../limits/README.md).
Both directions admit this argument.

## 4. Why one late direction suffices

Suppose $h_X>H$ with $H<p$. Write $d,e$ for the first and second
squared minima in $X$, and suppose $e<H$. Pick a shortest vector
and a shortest independent vector, with signs and centering as above.
They are primitive and their span is saturated. Otherwise, modulo
the first primitive vector, a generator of the saturation would have
at most half the perpendicular length of the second vector. Centering
it gives an independent vector of norm at most $(e+d)/4<e$.

In $Y$ both norms occur primitively, since $h_X>H$. The
[transfer lemma](../limits/README.md) matches the pairings after sign
changes, as $de<p^2$. Write $4kp$ for this common plane determinant.
A third basis vector in $X$ can be chosen with norm at most
$p/k+(d+e)/4$, as in (6). Its norm must exceed $H$ by three-norm
rigidity. In particular $k<2p/H$.

**Saturation test.** If $ke\le H$, the transferred plane in $Y$
is also saturated. Indeed, if its saturation index is $r>1$, the
determinant of the saturation is still divisible by $4p$, so
$r^2\mid k$. For any prime $\ell\mid r$, the images of the two
transferred basis vectors in $Y/\ell Y$ are dependent. This follows
by taking an element of order $\ell$ in the quotient of the saturation
by the plane. Scale a nonzero relation so one coefficient is one
and lift the other to an integer of absolute value at most $\ell/2$.
The same integral combination in $X$ is primitive, because the plane
extends to a basis there. Its norm is

$$
 0<n\le (1+\ell/2)^2e\le\ell^2 e\le ke\le H<p .
$$

The vector in $Y$ with these coefficients is divisible by $\ell$.
Every vector of norm $n<p$ in $Y$ equals it up to sign, by
[uniqueness below $p$](../limits/README.md), including nonprimitive
vectors. Hence $Y$ has no primitive representation at $n$ and $X$
has one, contradicting $h_X>H$. This proves the test without assuming
that the two vectors were shortest in $Y$.

We will use the elementary bounds from
[typical pairs, §§1 and 3](typical-pairs.md),

$$
 d\le(9/4)p^{2/3},\qquad e\le\frac{4p}{\sqrt{3d}}+\frac d4,
 \qquad A_p(d)\le h(-d)\ll_\epsilon d^{1/2+\epsilon},
 \tag{7}
$$

where $A_p(d)$ counts types primitively representing $d<p$. The bound
for $e$ follows by using the projected lift in that argument as a
competitor.

## 5. Fixed cutoffs

Fix $K\ge2$, take $H=p/K$, and discard $d\le A=1000K^4$ on the late
side of a pair. This costs $O_K(1)$ ordered pairs, since $d$ is then
represented primitively on both sides and we can sum $2A_p(d)^2$.
For $d>A$, (7) gives $e<p/(10K^2)$ for large $p$. By Section 4,
$k<2K$, so $ke<H$ and the plane is saturated on both sides.
The case $k=1$ cannot yield different types. Also $k\le K$, since
for $k\ge K+1$ the upper bound $p/k+(d+e)/4$ is less than $p/K$.

Conversely every reduced completable plane of index $2\le k\le K$
with $d>A$ has

$$
 d\le\sqrt{16kp/3},\qquad e\le4kp/d+d/4<p/(10K^2)
$$

for large $p$. Thus Section 3 applies and both excesses exceed $p/K$,
using $p\nmid K$ and $K\ge2$ for the endpoint. In each layer the
discarded proper plane classes number $O_K(1)$, since for $d\le A$
there are at most $d+1$ centered values of $u$ and $e$ is determined.
All pairs obtained this way exceed the cutoff in both directions,
and all but $O_K(1)$ pairs exceeding it in either direction have been
accounted for. This proves (1).

## 6. A growing cutoff for the moment sum

Now put $K=p^{1/30}$, $H=p/K$, $A=p^{1/6}$. Retain all the pairs
from planes with $2\le k\le K$ and $d>A$. Reduction gives
$d\ll\sqrt{kp}$ and

$$
 e\le4kp/d+d/4\ll p^{13/15}=Hp^{-1/10}.
$$

Thus Section 3 applies uniformly and on the retained pairs

$$
 h_X,h_Y=\frac pk\left(1+O(p^{-1/10})\right).
 \tag{8}
$$

In the other direction suppose $y_+>2H$ and, after possibly exchanging
the types, $h_X>2H$. There are at most
$2\sum_{d\le A} A_p(d)^2\ll_\epsilon p^{1/3+\epsilon}$ such pairs
with $d\le A$ by (7). For $d>A$, (7) gives $e\ll p^{11/12}=o(H)$,
so Section 4 at threshold $2H$ gives $k<K$.
Then $ke\ll p^{19/20}=o(H)$ ensures saturation. Thus these pairs
are all retained. This is the step that permits positive mixed
moments and the maximum to use the same coefficients as the minimum.

Write $\alpha=s/3-3/2$. The retained contribution to (2) is obtained
by using (8), homogeneity of $\Phi$ and $\Phi(1,1)=1$.
The number of proper classes omitted per $k$ is $O(A^2)$ by the
centered count above. Before multiplication by
$(p/D_p)^s/(T_p(T_p-1))\ll_s p^{s/3-2}$ their total weighted cost
is $O_s(A^2\sum_{k\ge2} m_k^2 k^{-s})=O_s(p^{1/3})$.
The exceptional pairs with $d\le A$ and $y_+>2H$ cost
$O_{s,\epsilon}(p^{\alpha-1/6+\epsilon})$ after normalization,
using $h_X,h_Y<p$ for large $p$.

For every $k\ge2$ the class number bound gives
$B_k(p)\ll_\epsilon(kp)^{1/2+\epsilon}$, even for terms with $p\mid k$,
where the formula is used only as a numerical definition.
It follows that the error from (8) is
$O_{s,\epsilon}(p^{\alpha-1/10+\epsilon})$ after normalization.
Extending the sum past $K$ costs
$O_{s,\epsilon}(p^{\alpha+\epsilon}K^{3/2-s+\epsilon})$, within the
same bound since $s\ge9/2$ and $\epsilon$ can be reduced.

It remains to bound unretained pairs with $2<Z=y_+/D_p\le 2H/D_p$.
The tail estimate in [typical pairs, §4](typical-pairs.md) gives

$$
 \Pr(Z>t)\ll_\epsilon p^\epsilon
 \bigl(p^{-2/3}t^{-4}+p^{-1}t^{-3/2}\bigr)\qquad(t\ge2).
$$

Integrating against $st^{s-1}$ up to $T=2H/D_p\asymp p^{3/10}$
and including $2^s\Pr(Z>2)$ bounds this contribution by

$$
 O_{s,\epsilon}\left(p^\epsilon
  \left(p^{-2/3}T^{s-4}+p^{-1}T^{s-3/2}\right)\right)
 =O_{s,\epsilon}(p^{\alpha-1/10+\epsilon}).
$$

Finally $Z\le2$ is disjoint from all retained pairs for large $p$.
On this bounded range the contribution is $\mu_\Phi+o(1)$ by weak
convergence, since the limit is supported strictly below two in
both coordinates. This proves (2).

## 7. Sampling geometric invariants

A retained lattice has no integral automorphisms other than $\pm I$.
In fact any automorphism restricts to a sign on the plane and acts by
a sign on the quotient, by Section 3. Opposite signs would imply
$q\equiv-q\bmod 2k$ by comparing the cross terms in (4), excluded
in Section 1. Equal signs give a scalar isometry since the orthogonal
complement of the plane is invariant.

Consequently its order $\mathcal O$ cannot be normalized by any
noncentral quaternion $\alpha$. Conjugation would preserve the Gross
lattice and fix the nonzero pure quaternion
$2\alpha-\operatorname{trd}(\alpha)$ in its rational span. Hence it
would act by $+I$, making $\alpha$ central. In particular
$\mathcal O^\times=\{\pm1\}$, excluding any extra automorphisms of
the elliptic curve. Also the corresponding geometric $j$ cannot lie
in $\mathbb F_p$. Otherwise choose a model over $\mathbb F_p$.
Its Frobenius $\pi$ has reduced norm $p$ and is therefore noncentral.
For every geometric endomorphism $\beta$ one has
$\pi\beta=\beta^{(p)}\pi$ by taking the $p$-th powers of coordinates.
The coefficient twist permutes the geometric endomorphisms, so $\pi$
normalizes $\mathcal O$, a contradiction.

Thus every retained type has a full two-element orbit, both members
with automorphism group of order two. In either geometric sampling law
its probability before conditioning is
$T_p^{-1}(1+O_\epsilon(p^{-1/2+\epsilon}))$, by the single-type counts
in [typical pairs, §1](typical-pairs.md). Conditioning on distinct
orbits changes joint probabilities by a factor $1+O(1/p)$. Relative
to uniform ordered pairs the relative error on the retained terms
is $O_\epsilon(p^{-1/2+\epsilon})$, absorbed in (2). All other pairs
have probability $O(p^{-2})$, so the upper bounds in Section 6 still
apply. The bounded part has the same weak limit, completing the proof.

## 8. Verification

[PairTail](../../../lean/GrossCrossings/Directional/PairTail.lean),
[EarlySaturation](../../../lean/GrossCrossings/Directional/EarlySaturation.lean)
and [DeepPair](../../../lean/GrossCrossings/Directional/DeepPair.lean)
check the geometric tail split and the exclusion of a proper enlargement.
They use centered projection data and primitive count comparisons.
See the [verification guide](CHECKS.md) for the inputs, including
the thresholds used by the formal statements. The genus calculation,
the count of classes and the integration of the tails are on paper.
[Explicit examples](many-completions.md) exhibit the individual labels.
