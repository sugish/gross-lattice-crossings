# Many Gross lattices with one common plane

Can a large family of distinct maximal-order types have identical
initial primitive counts, yet separate at a different norm for each
type? Yes, for infinitely many characteristics at every prescribed
family size. The first norm at which a member beats any other member
depends only on the first member.

For a Gross lattice $X$ in the rational quaternion algebra ramified at
$p$ and infinity, let $r_X^*(n)$ count primitive vectors of squared norm
$n$, including both signs. Write

$$
 h^+(X,Y)=\min\{n\ge1:r_X^*(n)>r_Y^*(n)\}.
$$

## The family

Let $k$ have at least two distinct prime divisors. Choose integers
$k<a<b$ for which $p=4kab-a-b$ is prime, and set

$$
 d=4ka-1,\qquad e=4kb-1,\qquad
 J=\begin{pmatrix}d&1\\1&e\end{pmatrix},\qquad
 T_k=\{1\le t<k:t^2\equiv1\bmod 4k\}.
$$

**Theorem.** The saturated completions of $J$ give exactly
$|T_k|=2^{\omega(k)-1}$ distinct maximal-order types $X_t$. Put

$$
 H_t=4ab+(a+b)\frac{t^2-1}{k}.
$$

For every $s\ne t$ in $T_k$,

$$
 \boxed{h^+(X_t,X_s)=H_t,\qquad h^+(X_s,X_t)=H_s.}
$$

At $H_t$ the primitive count in $X_t$ is two and in every other
member it is zero. All members agree below $H_1=4ab$, and the $H_t$
increase strictly with $t$. This determines both first differences for
every pair in the family. It makes no assertion of global extremality
over all pairs at $p$.

Since $p=db-a$ and $\gcd(a,d)=1$, Dirichlet's theorem gives infinitely
many such $b$ for fixed $k,a$. Along these primes

$$
 \frac{H_t}{p}\longrightarrow\frac1k\left(1+\frac{t^2}{d}\right).
$$

Choosing $k$ with sufficiently many distinct prime factors, then
taking a subset if desired, gives any prescribed finite family size.

## A first excess determined by the lattice alone

We first give a general observation. Suppose distinct types $X,Y$
have isometric saturated planes of determinant $4kp$ with reduced
basis norms $d\le e<p/k$, where $k\ge2$. A saturated plane has a
basis extending to a lattice basis. Denote by $N_X$ the least norm
outside this plane in $X$. Then

$$
 \frac pk\le N_X\le\frac pk+\frac{d+e}{4},
 \qquad h^+(X,Y)=N_X.
$$

Indeed the Gross determinant is $4p^2$, so a vector of height $z$ in
the quotient has squared perpendicular length $z^2p/k$. For a lift of
height one, first center along the projection of the second plane
basis vector perpendicular to the first, then center along the first.
The two costs are bounded by $e/4$ and $d/4$. Hence
$N_X<3p/(2k)<p$, and any minimizing lift has height $\pm1$.
It is primitive and completes the plane basis.

We use the [three-norm rigidity lemma](../limits/README.md#1-matrices-short-norms-and-a-common-plane):
if a basis of a Gross lattice has all three norms below $p$ and
another type represents them all, the types coincide. Here the three
norms are $d,e,N_X$. Thus $Y$ cannot represent $N_X$ at all. Below
$N_X$ the counts of $X$ come entirely from the plane and cannot exceed
those of $Y$, since saturation preserves primitivity on each side.
This proves the assertion. The short-shell uniqueness in the same
lemma list gives exactly one sign pair at $N_X$. In particular the
outside minima of distinct completions in this range are all different.

## Proof of the theorem

We have $de-1=4kp$ and
$p-ke=(4k(a-k)-1)b-(a-k)>0$. Thus $d<e<p/k$. The plane is strictly
reduced. The two coordinate vectors are its shortest and shortest
independent vectors, up to signs, and their nonzero pairing forces its
automorphisms to be $\pm I$.

We use the [even matrix description](../limits/README.md#1-matrices-short-norms-and-a-common-plane).
A positive definite even integral matrix $M$ of determinant $2p$
gives a Gross lattice with Gram matrix $\operatorname{adj}M$, and
every Gross lattice arises this way. In a basis starting with $J$
write the last column of $M$ as $(x,y,2k)^{\mathsf T}$. The last entry follows
from $\det J=4kp$ and $M=2pG^{-1}$ for the Gram matrix $G$.
The top block must be

$$
 C=\frac{1}{2k}\left(\operatorname{adj}J+
 \begin{pmatrix}x\\y\end{pmatrix}(x,y)\right).
$$

Indeed $\operatorname{adj}J=2kC-(x,y)^{\mathsf T}(x,y)$. Even integrality gives
$x^2\equiv y^2\equiv1\bmod 4k$ and $xy\equiv1\bmod2k$. Consequently
$x\equiv y\bmod2k$. Changing the third lift translates the column by
multiples of $2k$ in its first two entries, and reversing the quotient
generator changes the overall sign, as in
[the label computation](fixed-planes.md#1-completion-labels).
This leaves precisely the candidates $(t,t)$ for $t\in T_k$.

There are $2^{\omega(k)+1}$ roots of one modulo $4k$. Each odd prime
power contributes two, and the power of two contributes two modulo
4 or four modulo $2^j$ for $j\ge3$. Passing to residues modulo $2k$
halves this count, since adding $2k$ preserves the square modulo $4k$.
Quotienting by sign halves it again since a unit cannot be its own
negative modulo $2k$.

For $t\in T_k$ set $c=(t^2-1)/(4k)$. The actual matrices are

$$
 M_t=\begin{pmatrix}
  2b+2c&2c&t\\
  2c&2a+2c&t\\
  t&t&2k
 \end{pmatrix}.
$$

The Schur complement of $2k$ is $\operatorname{adj}J/(2k)$, proving
positive definiteness and $\det M_t=2p$. Write $J(v)=v^{\mathsf T}Jv$ and
$\mathbf{1}=(1,1)^{\mathsf T}$. The adjugate has norm

$$
 G_t(v,z)=J\left(v-\frac{tz}{2k}\mathbf{1}\right)+\frac pk z^2.
$$

To minimize at $z=1$ put $r=t/(2k)$. For integral $v=(v_1,v_2)^{\mathsf T}$,

$$
 \begin{aligned}
 J(v-r\mathbf{1})-J(r\mathbf{1})
 &\ge [d-1-2r(d+1)]|v_1|+[e-1-2r(e+1)]|v_2|\\
 &= [4a(k-t)-2]|v_1|+[4b(k-t)-2]|v_2|.
 \end{aligned}
$$

Here $2v_1v_2\ge-v_1^2-v_2^2$ and $v_i^2\ge |v_i|$.
Both coefficients are positive, so the unique minimum at height one
lies at $v=0$. Height minus one follows by negation. The general
centering argument excludes all greater absolute heights. Thus the
first outside norm is

$$
 \frac pk+\frac{(d+e+2)t^2}{4k^2}=H_t.
$$

The numbers $H_t$ are distinct. For two different labels, at the
smaller outside minimum the corresponding type has an extra primitive
sign pair while the other has only the common plane. Their counts
differ, proving that the two types are distinct without presupposing
the rigidity argument. The preceding observation now applies in both
directions and proves the theorem.

### A direct check of the missing norm

In this family one can also see directly why $X_t$ does not represent
$H_s$ for $s\ne t$. Suppose $G_t((x,y)^{\mathsf T},z)=H_s$. Since
$H_s<3p/(2k)$ we have $|z|\le1$. In $X_s$ the third basis vector
has pairings $-2as,-2bs$ with the first two. The
[absolute-pairing identity](../limits/README.md#1-matrices-short-norms-and-a-common-plane)
applies because $d,e,H_s<p$. Indeed the Gram determinants are
multiples of $4p$, so the squared pairings agree modulo $4p$.
Absolute values are below $p$ and have equal parity. If they differed,
their positive half-difference and half-sum would be less than $p$
with product divisible by $p$. Thus

$$
 |dx+y-2at z|=2as,\qquad |x+ey-2bt z|=2bs.
$$

In particular $|dx+y|\le2a(s+t)\le d-3$ and $|x+ey|\le e-3$.
If $|x|\ge|y|$ and $x\ne0$, then $|dx+y|\ge d-1$. If $|y|>|x|$,
then $|x+ey|\ge e-1$. Thus $x=y=0$, and positivity of $H_s$ forces
$|z|=1$. This gives $H_s=H_t$, a contradiction.

## Formal examples

[ManyCompletions](../../../lean/GrossCrossings/Directional/ManyCompletions.lean)
checks the formula and both primitive counts for the matrix model,
including infinitely many primes at fixed $6\le k<a$.
For $(k,a,b)=(6,7,10)$ the prime is 1663 and the two heights are
280 and 348. At $(30,31,36)$ the prime is 133853. The four labels
$1,11,19,29$ have heights $4464,4732,5268,6340$ respectively.
`Many.example_thirty` checks all twelve ordered comparisons.
See [the verification guide](CHECKS.md) for scope.

## An eight-type example and a finite check

Take $k=210$, $a=211$, $b=222$. Then $p=39\,346\,847$ is prime and
$(d,e)=(177239,186479)$. The eight columns determine all 56 ordered
first excesses.

| $t$ | 1 | 29 | 41 | 71 | 139 | 169 | 181 | 209 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $H_t$ | 187368 | 189100 | 190832 | 197760 | 227204 | 246256 | 254916 | 277432 |

For example $X_{29}$ first beats $X_{209}$ at 189100. The reverse
first excess is at 277432.

Run [check_completed_pairs.py](check_completed_pairs.py) with Python
3.10+ and the standard library. It uses
[the label checker](check_plane_layers.py) and
[the recognition program](../../recognition/verify.py).

~~~sh
python -B -O check_completed_pairs.py
python -B -O check_completed_pairs.py --details
~~~

The script checks primality, matrices, plane automorphisms and all
signed primitive shells through the upper bound. It verifies the formula
for each of the eight types, without a census of this large prime.
The other tests do reconstruct **all** types at two smaller primes,
by reaching the type number with different primitive supports. Each
completion is matched to a representative by a unimodular change of
basis. The script also recovers the groups from the first two occupied
shells in the census. The plane counts below are unoriented, with
$e<p/k$ and $4e<p$. Each listed pair is tested in both directions.

| $p$ | Types at $p$ | $k$ | Content 1 planes | Content 4 planes | Unordered pairs |
|---:|---:|---:|---:|---:|---:|
| 65537 | 2811 | 10 | 60 | 0 | 60 |
| 65537 | 2811 | 12 | 72 | 0 | 72 |
| 65537 | 2811 | 14 | 37 | 0 | 37 |
| 65537 | 2811 | 15 | 60 | 59 | 119 |
| 120011 | 5140 | 30 | 3 | 0 | 18 |

For a content-four example at $p=65537$, $k=15$, take plane entries
$(924,18,4256)$ in the order $(d,u,e)$. Labels $(2,24)$ and $(8,6)$
modulo 30 yield first excesses 4543 and 4607, respectively. This
example tests the general observation outside the displayed family.
