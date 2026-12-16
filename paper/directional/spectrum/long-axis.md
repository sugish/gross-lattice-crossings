# Realizing a long-axis score by two different Gross lattices

This paper argument uses the adjugate correspondence and three-norm
rigidity in [Section 1 of the limit notes](../limits/README.md).
The construction below works in the original basis, even when neither
coordinate of the gluing vector is a unit modulo 12.

## A local condition and an exact first excess

Fix integers $1\le W\le6$ and $b$ with $d=24b-W^2\ge300$.
Let $r$ be a unit modulo $d$. Suppose that for some integers $u,v$,

$$
r\equiv -6u^2+Wuv-bv^2\pmod d.
$$

For **every** prime $p\ge d^2$ in this class there are distinct types
$X,Y$ of minimum $d$ with

$$
h^+(X,Y)=\frac{4pb+s^2}{d},
\qquad
s=\min_{y\in A_W}\|Wu-2bv+(Wv-12u)y\|_d,
$$

where $\|a\|_d=\min_{z\in\mathbb Z}|a+dz|$ and
$A_W=\{0\}$ for $W<6$, $A_6=\{0,1\}$. The primitive counts at this
norm are $2,0$, respectively. Consequently the directional ratio tends to

$$
\frac{4b}{d}=\frac16+\frac{W^2}{6d}
$$

along these primes. The offset $s$ depends only on the chosen solution
modulo $d$. Dirichlet's theorem supplies infinitely many such primes.
This is a statement about ordered pairs. Identifying a limit of the
maximum $B(p)/p$ also requires controlling the other pairs.

## A second completion without changing the marked basis

Set $c=(p+6u^2-Wuv+bv^2)/d$ and form

$$
M=\begin{pmatrix}12&W&v\\W&2b&u\\v&u&2c\end{pmatrix}
=\begin{pmatrix}12&q^t\\q&C\end{pmatrix},
\qquad
M'=\begin{pmatrix}12&5q^t\\5q&C+2qq^t\end{pmatrix}.
$$

The leading principal minors of $M$ are $12,d,2p$. Replacing $q$ by
$5q$ and $C$ by $C+2qq^t$ preserves the Schur complement
$C-qq^t/12$. Both matrices are positive definite, even integral and of
determinant $2p$. Their adjugates define Gross lattices $X,Y$.

In coordinates $(x,y,z)$ they have a common saturated plane $x=0$ with
Gram matrix

$$
H=\begin{pmatrix}24c-v^2&Wv-12u\\Wv-12u&d\end{pmatrix},
\qquad \det H=24p,\qquad \operatorname{adj}H=12C-qq^t .
$$

Writing $\xi=(y,z)^t$ and $H(\xi)=\xi^tH\xi$, the two norms are

$$
H(\xi-xq/12)+px^2/6,\qquad H(\xi-5xq/12)+px^2/6 .
$$

Hence every vector of norm below $p/6$ lies in this plane. Center the
second coordinate vector along the third and order the plane basis with
the third vector first. Its entries are $d,t,g$, where

$$
|t|=\|Wv-12u\|_d,\qquad g=(24p+t^2)/d .
$$

We have $d<g<p/6$, since $p\ge d^2$ and
$g/p\le 24/d+d/(4p)\le(24+1/4)/d$. Both basis vectors therefore
occur below $p/6$, so these short vectors recover the whole plane.
If $t=0$ then $dg=24p$, and if $2|t|=d$ then $d(4g-d)=96p$.
In either case primality is contradicted by two positive factors
strictly smaller than $p$. Thus $0<2|t|<d<g$.

In this centered basis the only shortest vectors are $\pm(1,0)$.
Indeed, with second coordinate of absolute value one the minimum is $g$,
and with absolute value at least two the cost is at least
$4(g-t^2/d)>g$. Thus both ternary minima are $d$. A plane isometry
fixing the first vector sends the second to $(a,\pm1)$.
Preservation of $t$ forces $a=0$ and the plus sign. The full plane
isometry group is $\{\pm I\}$.

The vector $q=(W,v)^t$ has order 12 modulo 12. A prime dividing
$W,v,12$ would divide $d$ and then $p$ by the defining congruence.
Any isometry between the two lattices would preserve the recovered plane,
act there by a sign and induce a sign on the quotient. Comparing the
cross terms in the two norms would give $5q\equiv\pm q\pmod{12}$.
The order of $q$ excludes this. The two types are distinct.

In fact these are the only two completions up to isometry with this
marked plane. For another gluing vector $q'$ the identity for
$\operatorname{adj}H$ gives $q'q'^t\equiv qq^t\bmod12$.
Modulo 4 one coordinate of $q$ is a unit, so the matching coordinate
of $q'$ is equal up to sign, and the product determines the other
coordinate with the same sign. The same argument works modulo 3, possibly
using a different coordinate. Combining the signs gives
$q'\equiv j q\bmod12$ with $j\in\{\pm1,\pm5\}$.
An overall sign or a translation by $12\mathbb Z^2$ changes the norm
by an integral basis change.

## The first missing vector and the symmetry at six

In $X$, expanding the adjugate gives

$$
dN(x,y,z)=4p(bx^2-Wxy+6y^2)
  +(dz+(Wu-2bv)x+(Wv-12u)y)^2.
$$

For $|x|\ge2$, completing the square in $y$ bounds the binary factor
below by $4b-6>b$. For $|x|=1$, negate the vector if necessary to put
$x=1$. The minimum is $b$, attained precisely for $y\in A_W$.
All larger binary values cost at least $4p(b+1)/d$, which exceeds
$(4pb+s^2)/d$ since $s^2\le d^2/4<4p$. The least off-plane norm is
therefore the displayed value $m=(4pb+s^2)/d$, and

$$
m/p\le 1/6+6/d+d/(4p)<1.
$$

Every minimizing vector extends the marked plane basis since $x=1$.
If $Y$ represented $m$, it would represent all three norms $d,g,m<p$
of a basis of $X$. Three-norm rigidity would then make the types equal.
Thus $Y$ misses $m$. Below $m$, every primitive vector of $X$ lies
in the common saturated plane, so none can give an excess. At $m<p$
the uniqueness of a sign pair on a nonempty shell gives exactly two
primitive vectors in $X$. In particular the two choices at $W=6$ cannot
tie after centering. The symmetry of the projected binary polynomial
does not give a symmetry of the recovered common plane.

## Reversing the direction

Choose $a$ with $|5W-12a|\le6$, put $W'=|5W-12a|$, and let
$\eta$ be the sign of $5W-12a$. In $M'$ replace the second polar basis
vector by $\eta(e_2-ae_1)$. This preserves the Gross plane $x=0$ and
yields parameters

$$
b'=(d+W'^2)/24,\quad v'=5v,\quad u'=\eta(u+(2W-5a)v),\quad c'=c+v^2 .
$$

The same formula for the first excess applies in the reverse direction
with these parameters. Thus $1$ and $5$ interchange, while $2,3,4,6$
are fixed. A score from $W=1$ is always beaten at the same $p,d$ by
its reverse with $W'=5$, because $b'=b+1$ and $4p>d^2/4$.
For a fixed $W$ in the latter four cases the two slopes are equal,
but the constant terms differ since the two opposite strict excesses
cannot occur at the same norm.

## A check where the second choice matters

Take $W=6,\ b=17,\ d=372,\ u=0,\ v=1,\ p=372m-17$.
The two choices of absolute pairing on the first side are $34,28$.
On reversing, take $a=2$ to obtain $u'=2,\ v'=5$, giving $158,152$.
Thus the first excesses are $68m-1$ and $68m+59$.

For $m=373$ the prime is $138739$. The two polar matrices, the second
after the basis change, are

$$
\begin{pmatrix}12&6&1\\6&34&0\\1&0&746\end{pmatrix},
\qquad
\begin{pmatrix}12&6&5\\6&34&2\\5&2&748\end{pmatrix}.
$$

An integer enumeration with each adjugate through $25424$
gives $25363$ and $25423$, in each case at $\pm(1,1,0)$ in the
corresponding basis. To repeat it, keep triples of coordinate gcd one
in $|x|,|y|\le1,\ |z|\le8$ and compare their norm sets in each direction.
These boxes follow from $x_i^2\le25424 M_{ii}/(2p)$ by Cauchy–Schwarz.
Checking only $y=0$ would give $25364$ on the first side.
