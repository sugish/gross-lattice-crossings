# Near the sharp coefficients with a prime index and an almost-prime discriminant

Keep the [first-excess formula](delay-cubic-order.md). For a prime index
$r\ge24$, $t=\pm1$ with $r\equiv-t\bmod4$ and an integer $j$ with
$1\le4j\le r^2$, write

$$
 d=(13r^4+2r^2-3)/3,\quad q=d/4,\quad m=r+t,\quad
 N=3q^2+(m-4j)q-(m/2)^2.
$$

For the two orders constructed there let $h_X$ be the first positive
primitive excess of the left lattice and put

$$
 x_N=(48N/169)^{1/8},\quad C=\sqrt{64/(13\sqrt3)},\quad
 D_0=4/(13\sqrt3),\quad E_N^*=CN^{3/4}-D_0\sqrt N-h_X.
$$

We retain both actual orders and the primality of $r$. The relaxed
condition is on $N$. We count prime factors with multiplicity.
The values are for **one pair**, without defining $U(N)$ for
composite $N$ or claiming maximality or squarefreeness there.

## 1. Moving down one progression

Fix $\eta_0=8/(10-\log 4/\log 3)<\eta<1$ and $A>0$. Take
$r\equiv7\bmod12$ if $t=1$ and $r\equiv5\bmod12$ if $t=-1$.
In any interval of $\lfloor r^\eta\rfloor$ consecutive indices
$j$ in $[1,Ar]$, for every sufficiently large such prime $r$ there
are $\gg_{\eta,A} r^\eta/\log r$ values with

$$
 \Omega(N)\le9,\qquad P^-(N)>r^{9/40},\qquad
 \frac{E_N^*}{x_N^3}=\frac{11}{6}+\frac{4j}{3r}+O_A(1/r),
$$

where $P^-$ is the least prime factor. In particular $\eta=0.99$
and the initial interval give $11/6+O(r^{-0.01})$. Moving the
interval to start at $1+\lfloor 3\theta r/4\rfloor$ gives
$11/6+\theta+O_\theta(r^{-0.01})$ for any fixed $\theta\ge0$,
taking $A>1+3\theta/4$.

**Proof.** The step in absolute value is $d$. All terms are odd.
For an odd prime $\ell\mid d$ to divide $N$ would require
$\ell\mid m$. Then $r^2\equiv1\bmod\ell$, so $3d\equiv12\bmod\ell$,
forcing $\ell=3$. Our choice of $r$ ensures $3\nmid m$.
The progression is therefore primitive. Its terms have size
$\sim169r^8/48$ uniformly. Apply the [weighted linear sieve for
a progression](unequal-parity-almost.md#2-a-weighted-linear-sieve-for-the-free-parameter)
with $H=\lfloor r^\eta\rfloor$, target nine factors and

$$
 8/\eta<\xi<10-\log 4/\log 3,\qquad
 9/(40\eta)<\sigma<1/4 .
$$

Then $\max N\le H^\xi$ and $H^\sigma>r^{9/40}$ eventually.
The [collision exclusion](delay-cubic-order.md#2-excluding-the-entire-shell-in-the-other-lattice)
works for every term since $4j\le r^2$. The displayed expansion
follows from [equation (3)](delay-cubic-order.md#3-uniform-expansion)
with $D=4j$ and $x_N=r+O(1/r)$.

These values are distinct even when pooled over large $r$.
Within one progression this is immediate. Across indices,
$N=(169/48)r^8+O_A(r^6)$ lies in disjoint intervals since the
spacing of consecutive leading terms is $\gg r^7$. In particular,
in each sufficiently large dyadic interval $(P,2P]$ there are
$\gg_{\eta,A}P^{(1+\eta)/8}/(\log P)^2$ such discriminants for
either choice of $t$. Take the leading terms in $[1.1P,1.9P]$
and use the prime number theorem in the fixed progression for $r$.

[A shorter window](delay-growing.md) is possible with a weaker
least-factor requirement. For instance $\eta=0.91$ gives
$11/6+O(r^{-0.09})$ with at most nine prime factors.
The proof also allows growing moduli and
[local quadratic conditions](delay-signs.md).

## 2. Fixing the fourth coefficient

For each fixed $t,D$ in the [two candidate lists](unequal-fourth.md)
take $j=D/4$. For all sufficiently large $R$ there are
$\gg_{t,D} R/(\log R)^2$ primes $R<r\le2R$ with the prescribed
residue $r\equiv-t\bmod4$ such that

$$
 \Omega(N)\le12,\qquad
 \frac{E_N^*-(11/6)x_N^3}{x_N^2}=
 \frac D3-\frac{5t}6-\frac{13}{12}-\frac{20}{39}+O_D(1/r).
$$

Indeed $N=P_{t,D}(r)$ is exactly the octic in that classification.
Use the [fixed-progression sieve calculation](delay-kao.md)
to obtain the count, and again apply the first-excess formula
at every surviving index. This also supplies $\gg_{t,D}P^{1/8}/(\log P)^2$ distinct
discriminants in every sufficiently large block $(P,2P]$, as the
sieve calculation allows every fixed ratio of index endpoints above one.
This includes $(t,D)=(1,8)$ and its
coefficient $37/156$.

The distinction between a pair of orders and the prime problem
is essential. Even $(t,D)=(1,4)$, excluded from the prime list,
gives the geometric formula. Here $48P_{1,4}(1)=0$, so
$(r-1)/\gcd(r-1,48)$ divides $N$ and lies strictly between $1$
and $N$ for all sufficiently large $r$. The formal coefficient on
that branch is **below** $37/156$.

To attain $11/6$ as a lower limit at prime discriminants, the
[single-progression criterion](unequal-prime-routes.md#1-one-progression-for-the-third-coefficient)
requires a prime among $j=o(r)$ for unbounded prime $r$.
At fixed $j$ the [fourth-term criterion](unequal-fourth.md)
requires simultaneous prime values of the index and the octic.
Neither infinitude follows from the bounds on $\Omega(N)$ above.
