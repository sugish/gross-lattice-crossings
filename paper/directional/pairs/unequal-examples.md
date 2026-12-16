# Which vector causes the first excess after two shared norms?

At $p=883$, types 22 and 18 have distinct minima 71 and 67.
The left lattice first gains at 259. The shared plane would give a
gain at 268, but an independent third vector intervenes. This pair
maximizes $\max(h_X,h_Y)/p^{3/4}$ among unordered pairs with unequal
minima at all primes below 4096.

Section 1 gives an exact formula valid beyond the computation.
Sections 2 and 3 describe the finite check and its input.
We use [the notation for one-sided delays](unequal-delay.md).
All norms are squared norms, and both signs count.

## 1. An exact formula after two matches

Let $p>5$ be prime and $X,Y$ be Gross lattices of distinct
maximal-order types. Suppose the first two distinct primitive norms
$d<g$ of $X$ satisfy $g<p$ and both occur primitively in $Y$.
Below $p$ a nonempty shell, even without primitivity, consists
of one sign pair. The two vectors span a saturated plane $P$ in
$X$. By choosing signs, identify it isometrically with its image
in $Y$. Write

$$
 \det P=4kp,\qquad P'=(P\otimes\mathbb Q)\cap Y,\qquad
 r=[P':P],\qquad L=\min_{x\in X\setminus P} N(x).
$$

Here $k\ge4$ and $r^2\mid k$. These facts follow from
[transfer and the plane determinant bound](../directional.tex)
and [saturation of the first two vectors](fixed-planes.md#4-why-one-late-direction-suffices).
Indeed the only primitive vectors on the first line are its two
generators, so $g$ is the second squared minimum.

For each prime $\ell\mid r$ let

$$
 s_\ell=\min\{N(z):z\in P'\setminus P,\ \ell z\in P\}.
$$

The set is nonempty since $P'/P$ has an element of order $\ell$.
With an empty inner minimum interpreted as $+\infty$, we have

$$
 \boxed{\displaystyle h_X=\min\left(L,\min_{\ell\mid r,\ \ell\ {\rm prime}}
                         \ell^2 s_\ell\right).}
 \tag{1}
$$

**The first vector outside the plane.** The quotient generator
has squared perpendicular height $p/k$ by the determinant ratio.
Centering its lift along the two orthogonalized basis directions gives

$$
 L\le p/k+(d+g)/4<p,\qquad L\le p/k+L/2.
$$

Here $g\le L$ by the definition of the second minimum. Thus $L\le2p/k$.
A quotient coordinate of absolute value at least two would cost
at least $4p/k$. Every vector attaining $L$ therefore completes
the two vectors to a basis of $X$. If $Y$ represented $L$, the
[three basis norms](../limits/README.md#1-matrices-short-norms-and-a-common-plane)
would force the types to agree. Hence $X$ gains at $L$.

**The first loss of primitivity in the plane.** A vector primitive
in $P$ is primitive in $X$. If it becomes divisible by $\ell$ in
$Y$ for a prime $\ell$, its quotient lies in $P'\setminus P$ and
has order $\ell$ modulo $P$. This gives the lower bound
$\ell^2s_\ell$ for its norm.

Conversely take a minimizer $z$ for $s_\ell$. Then $\ell z$ is
primitive in $P$. If $\ell z=q w$ with $w\in P$ and $q$ prime,
we have $q\ne\ell$ since $z\notin P$. Choose integers $a,b$ with
$aq+b\ell=1$. Then $z/q=az+bw$ belongs to $P'$ and lies outside
$P$, and $\ell(z/q)=w$. Its smaller norm is a contradiction.
Thus the candidate is attained. Whenever it is below $p$, uniqueness
up to sign in $Y$ rules out another, primitive representation.
Below the right side of (1), every primitive vector of $X$ lies
in $P$ and transfers primitively. This proves (1). No tie between
$L$ and the inner minimum is possible, by uniqueness in $X$.

**Consequences.** Let $u,v$ denote the vectors of norms $d,g$ in
$Y$ after the identification, with $t=(u,v)$, so $2|t|\le d$
by reduction. Since $u$ is primitive we may choose a basis $u,w$
of $P'$ with $v=c u+r w$, where $\gcd(c,r)=1$ by primitivity of
$v$. Thus $P=\mathbb Zu+\mathbb Z r w$.

* If $r$ is prime and $s=d_Y<d$, then $s_r=s$. Indeed every
  vector outside $P'$ costs at least $r^2p/k\ge2L$. A shortest
  vector in $Y$ lies in $P'$ and outside $P$. In this case
  $h_X=\min(L,r^2d_Y)$.
* For every prime $\ell\mid r$, center $(r/\ell)w$ modulo $u$.
  It still has order $\ell$ modulo $P$. Its perpendicular component
  has squared norm $4kp/(\ell^2d)$. This yields
  $h_X\le4kp/d+\ell^2d/4\le g+\ell^2d/4$.
  For composite $r$ choose its smallest prime divisor to get
  $h_X\le g+rd/4$.

For the small prime indices, even with equal minima, the inner
term in (1) is particularly simple.

$$
 4s_2=d+g-2|t|\quad(r=2),\qquad
 9s_3=d+g-2c_0t\quad(r=3),
$$

where $c_0\in\{-1,1\}$ is determined by $v\equiv c_0u\bmod 3Y$.
In fact $r^2s_r$ minimizes $N(mu+nv)$ over $m+cn\equiv0\bmod r$
and $n\not\equiv0\bmod r$. These conditions say precisely that
$(mu+nv)/r$ belongs to $P'\setminus P$. For $|n|\ge2$ the norm
is at least $4(g-t^2/d)>3g$. For $n=1$, minimizing $|m+t/d|$
selects one of $\pm1$ at index two and permits $m=-c_0$ at index
three. Each candidate costs at most $g+2d<3g$.

## 2. The maximizing example at 883

In the [type certificate](../../recognition/independent-audit/enumeration.md#every-pair-in-characteristics-below-4096),
the even matrices for $X$ (ID 22) and $Y$ (ID 18) are

$$
 M_X=\begin{pmatrix}10&-1&-2\\-1&26&-23\\-2&-23&28\end{pmatrix},
 \qquad
 M_Y=\begin{pmatrix}2&0&-1\\0&34&-16\\-1&-16&34\end{pmatrix}.
$$

The Gram matrices are their adjugates. Here are all primitive
shells below 260, with one representative up to sign.

| $n$ | $X$ | $Y$ |
|---:|:---|:---|
| 67 | — | $(0,1,0)$ |
| 68 | — | $(0,0,1)$ |
| 71 | $(0,1,-1)$ | $(0,1,-1)$ |
| 199 | $(1,0,0)$ | $(0,1,1)$ |
| 208 | — | $(0,2,-1)$ |
| 211 | — | $(0,1,-2)$ |
| 259 | $(0,0,1)$ | — |

The two common vectors have pairing $-1$ and
$71\cdot199-1=16p$. Their span has index one in its saturation
in $X$ and index two in $Y$. The sum is primitive in $X$ and
maps to $(0,2,0)$ in $Y$. Its norm is $4\cdot67=268$.
The third vector at $L=259$ wins first. Hence $(h_X,h_Y)=(259,67)$
and the signed counts in $(X,Y)$ at 259 are $(2,0)$.

## 3. Reproduction and finite results

Run from the repository root with Python 3.9 or later.

~~~sh
python -B -O paper/directional/pairs/check_unequal.py
~~~

The [checker](check_unequal.py) pins the SHA-256 of the
[recognition audit input](../../recognition/independent-audit/results/type-signatures.csv.gz)
and takes its type coverage as an input. It uses the prime, type ID and
six matrix entries only. The [independent enumeration](../CHECKS.md#all-primes-below-4096)
explains why the list is complete. This computation regenerates the
shells and both first excesses of every pair from the matrices.

For an even matrix with successive diagonal entries $a,b,c$ and
off-diagonal entries $M_{12}=d,M_{13}=e,M_{23}=f$, put
$A=ab-d^2$, $B=df-be$, $C=de-af$. For $G=\operatorname{adj}M$,

$$
 A G[x,y,z]=(Az+Bx+Cy)^2+2p(bx^2-2dxy+ay^2).
$$

Completing the second square using
$a(bx^2-2dxy+ay^2)=(ay-dx)^2+Ax^2$
gives inclusive integer ranges for $x,y,z$ at cutoff $p-1$.
A gcd test enforces primitivity. The checker rejects duplicate
sign pairs at one norm, and requires both first excesses below $p$
for each pair of distinct types. For two shared norms it computes
the saturation index as the gcd of the three coordinates of the
cross product of the representatives. It finds $L$ independently
by testing scalar products against this normal.

**Regression totals.** The scan covers 564 primes, 50,682 types
and 6,228,362 ordered pairs. There are 49,241 directions in
$E=\{d_Y<d_X<h_X\}$ and 69,810 in $B=\{d_X=d_Y\}$. The reverse
of each direction in $E$ also has exactly one delayed excess.
The checker recovers both cardinalities a second way from the
[per-norm multiplicity sums](unequal-delay.md).
Among the directions in $E$, exactly 46,248, 2,948 and 45 have
respectively one, two and three distinct primitive norms of $X$
below $h_X$.

The following table includes all cases of (1) in this range,
2,993 from $E$ and 5,085 from $B$. The last two columns say
which term gives $h_X$. The observed indices only reach three.
The proof of (1) includes arbitrary indices.

| Event | $k$ | $r$ | Outside $P$ | Loss in $P$ |
|:---|---:|---:|---:|---:|
| $E$ | 4 | 2 | 68 | 1,319 |
| $E$ | 6 | 1 | 7 | 0 |
| $E$ | 8 | 2 | 588 | 177 |
| $E$ | 9 | 3 | 677 | 34 |
| $E$ | 10 | 1 | 92 | 0 |
| $E$ | 12 | 1 | 23 | 0 |
| $E$ | 12 | 2 | 8 | 0 |
| $B$ | 4 | 2 | 116 | 513 |
| $B$ | 6 | 1 | 4,110 | 0 |
| $B$ | 10 | 1 | 341 | 0 |
| $B$ | 12 | 1 | 5 | 0 |

The largest $h_X$ on $E$ is 671, at four pairs each at 4057
and 4079. For the scaled maximum the checker compares fourth
powers by integer cross multiplication. The unique maximizing
unordered pair with unequal minima is the one in Section 2.
Neither finite maximum establishes an asymptotic constant.
