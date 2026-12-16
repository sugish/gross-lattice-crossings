# The full quadrant from a periodic covering

Use the two maxima from [the joint cluster problem](joint-clusters.md).
For a prime $p$, the maximum first primitive excess $B(p)$ runs over
ordered pairs of distinct Gross lattice types. The maximum $U(p)$
restricts to pairs with unequal minima. Write

$$
 \begin{aligned}
 M&=4/\sqrt3,\qquad C=\sqrt{16M/13},\qquad \lambda=\sqrt{C/M},
 \qquad x_p=\lambda p^{1/8},\\
 A_p&=(B(p)/p-1/6)\log p,\qquad
 V_p=\frac{26}{7}\frac{Cp^{3/4}-U(p)}
                  {2M\lambda p^{5/8}\log x_p}.
 \end{aligned}
$$

**Theorem.** For every fixed $0\le a<b<\infty$ and $0\le u<v<\infty$,

$$
 \#\{P<p\le 2P:\ p\text{ prime},\ a<A_p<b,\ u<V_p<v\}
       =P^{1-o(1)}                                                \tag{1}
$$

as real $P\to\infty$. Consequently the set of finite cluster points
of $(A_p,V_p)$ is exactly $[0,\infty)^2$.

The proof is unconditional. It needs no positive lower proportion of
long gaps. The [periodic covering](long-gap-centres.md) supplies
sufficiently many separated prime centers, and the
[averaged prime estimate](simultaneous-all.md) imposes the horizontal
restriction at those centers. Formula (1) leaves the proportion within
$\{A_p<b\}$ open. The stronger relative result in
[the joint cluster note](joint-clusters.md) uses a separate input.

## 1. Putting a whole residue class of signs inside the horizontal interval

Put $L=\log P$, $R=P^{1/8}$ and $Z_p=B(p)/p$. Fix
$a<c_1<c_2<b$ and put $n_i=\lfloor L/(6c_i)\rfloor$,
$t_n=1/6+1/(6n)$. For large $P$ we have $n_2<n_1$ and
$P>(36n_1+1)^4$. For $P<p\le 2P$ it suffices to have

$$
 t_{n_1}\le Z_p<t_{n_2},
$$

since $\log p/(6n_i)=c_i+o(1)$ uniformly.

Impose the first branch, with $e_7=-1$, of the
[uniform residue criterion](../spectrum/windows.md#uniform-residue-criterion)
at $n_2$, where $e_\ell=(-6p/\ell)$ is the quadratic sign. Choose
one auxiliary prime

$$
 \ell\equiv23\bmod24,\qquad 25n_2<\ell<25n_1.
$$

It exists by the [prime number theorem for fixed progressions](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/fixed%20progressions.pdf#page=2)
since the endpoints have fixed distinct positive limiting ratios to $L$.
Require $e_\ell=+1$. This sign is free at $n_2$ and contradicts a
necessary negative sign in **both** branches at $n_1$. Thus every
prime in the resulting coset $E$ satisfies $a<A_p<b$ in the block.
The coset is nonempty by the Chinese remainder theorem.

By the [modulus calculation](joint-windows.md#1-holding-the-residue-conditions-fixed),
its modulus $Q$ is eight times an odd squarefree integer with largest
prime factor $O(L)$ and $Q=P^{17/(24c_2)+o(1)}$. The extra factor
$\ell$ changes $\log Q$ by $O(\log L)$. The subgroup has index
$h=P^{o(1)}$ and quotient of exponent two. We use only this one
coset, so no subtraction of counts with different possible exceptional
zeros is needed.

## 2. A comparison with a power saving in the exceptions

For consecutive primes $r<r^+$ and $r\le x\le r^+$ set
$D(x)=\min(x-r,(7/19)(r^+-x))$. For some fixed $\gamma>0$, outside
$O(P^{1-\gamma})$ primes in the whole block we have

$$
 V_p=(1+o(1))\,\frac{26}{7}\frac{D(x_p)}{\log x_p}+o(1),          \tag{2}
$$

with uniform errors. Indeed the
[comparison in the regular-block argument](regular-blocks.md#3-comparing-all-thresholds)
uses pieces of length at most $sP$ with $s=P^{-7/48}$ and
$O(1/s)$ pieces. For **each** neighbor the
[local second moment](delay-window.md#4-mean-square-on-the-window)
bounds the failure count per piece by
$O(sP(P^{-\sigma}+L^3 P^{-1/16}))$ for a fixed $\sigma>0$.
Summation, including all endpoints, allows any fixed
$0<\gamma<\min(\sigma,1/16)$. The profile comparison there and
$\log x_p\sim L/8$ give (2). This power saving lets us use samples
of size $P^{1-o(1)}$.

## 3. Windows to the right of the centers

We give the argument also for an optional scale $w=w(P)\ge1$ with
$w=P^{o(1)}$. Use $w=1$ for (1). For a center prime $r$ put
$X_r=(r/\lambda)^8$. Choose an interval $J$ of positive length with
closure in $(\lambda,2^{1/8}\lambda)$ and a nonnegative fixed smooth
function $f\le1$ of positive integral supported on a compact interval
inside $(0,\infty)$, such that

$$
 u<\frac{26}{7}z t<v
 \qquad (z\in\overline J,\quad t\in\operatorname{supp} f).
$$

To do this take any interior $z$ and first choose $t$ to give
$(u+v)/2$, then take small neighborhoods. In particular both strict
inequalities have a fixed margin. Use any set of $K$ prime centers with

$$
 r/R\in J,\qquad r^+-r\ge(v+1)w\log R.                           \tag{3}
$$

Set $\beta=8w\log R/R=P^{-1/8+o(1)}$ and take positive weights
$f((p-X_r)/(\beta X_r))$. If $t=(p-X_r)/(\beta X_r)$ is on the support,
then $P<p<2P$ eventually, and

$$
 x_p-r=r((1+\beta t)^{1/8}-1)
       =\frac{r}{R}t w\log R\,(1+o(1)).
$$

Thus $0<x_p-r<(7/26)(r^+-r)$ for large $P$. On this part of the
gap $D(x_p)=x_p-r$. The windows are disjoint because each is strictly
inside its own prime gap in the $x$ coordinate. Since
$\log x_p=\log R+O(1)$, formula (2) gives $u<V_p/w<v$ throughout the
windows except at the stated exceptional primes.

Use the [averaged estimate (2)](simultaneous-all.md#1-the-prime-estimate)
with all center coefficients one, width $\beta$ and the coset $E$.
Its width exponent tends to $1/8$, so it stays, for example, in
$[1/10,1/6]$. Write $\omega$ for the real-zero factor there.
We have $\omega=P^{-o(1)}$. If $K\ge R P^{-\epsilon_*}$, with
$\epsilon_*>0$ from that estimate, then

$$
 \sum_r\frac{h}{X_r}
       \sum_{p\bmod Q\in E}(\log p)
           f\left(\frac{p-X_r}{\beta X_r}\right)
 \gg \beta K\omega .
$$

The inner variables are primes. By disjointness each contributes
at most $O(hL/P)$. Consequently if
$K\ge R P^{-\epsilon}$ for some fixed
$0<\epsilon<\min(\epsilon_*,\gamma)$, the number of primes satisfying
both restrictions $a<A_p<b$ and $u<V_p/w<v$ is at least

$$
 \gg \frac{P w K\omega}{R h}.                                    \tag{4}
$$

Indeed this bound before removing the exceptions is at least
$P^{1-\epsilon-o(1)}$, so their removal does not change its order.

For $w=1$ the [periodic covering](long-gap-centres.md) gives
$K=R^{1-o(1)}$ in (3) for every sufficiently large $R$. Equation (4)
therefore proves (1). Shrink the open rectangles to any desired point
of the closed quadrant and take successively larger primes. The reverse
inclusion follows from the eventual bounds
[$B(p)/p\ge1/6$](../limits/) and [$\Delta(p)>0$](unequal-sharp.md).

### Another route for the full-size sample

When $K=R^{1-o(1)}$, one may instead use the
[estimate for real centers](spaced-centers.md#1-statement) in the
last step. On $RJ$ the derivative of $X_r$ is comparable to $P/R$.
An interval of length $\beta P$ therefore contains at most
$O_J(1+\beta R)=\beta K P^{o(1)}$ centers since $\beta R\to\infty$.
This works even for $w=P^{o(1)}$, $w\ge1$. At the fixed power loss
$K\ge R^{1-\kappa-o(1)}$ in the [growth corollary](long-gap-growth.md),
keep the sparse-center argument above.
