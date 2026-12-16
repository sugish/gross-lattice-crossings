# Two neighboring primes govern the typical deficit

Use the [unequal-minimum maximum](unequal-sharp.md) $U(p)$ and put

$$
 M=4/\sqrt3,\quad C=\sqrt{16M/13},\quad z_*=C/M,\quad
 \lambda=\sqrt{z_*},\quad \rho=7/19,\quad
 \Delta(p)=Cp^{3/4}-U(p).
$$

For real $x\ge2$ let $q_-(x)$ be the largest prime at most $x$ and
$q_+(x)$ the smallest prime at least $x$. Write

$$
 D(x)=\min\{x-q_-(x),\,\rho(q_+(x)-x)\}.
$$

**Theorem.** On a set of relative density one among primes $p$,

$$
 \Delta(p)=(2M\lambda+o(1))\, p^{5/8}D(\lambda p^{1/8}).
 \tag{1}
$$

On $P<p\le2P$ the error after keeping the exact coefficient $2M\lambda$
is $O(P^{7/12}(\log P)^{3/2})$ outside a set of $O(P/(\log P)^{3/2})$ primes.
Thus a prime on the right can be farther away and still determine the
deficit. The factor $7/19$ comes from optimizing the shape again after
changing the index. Section 6 transfers this to a distributional formula
in terms of the actual consecutive prime gaps. We use no model of their
distribution. Section 7 gives the asymptotic frequency of small deficits, down
to just above the $P^{7/12}(\log P)^{3/2}$ scale. The [optimized profile and both slopes](../../../lean/GrossCrossings/Directional/DelayProfile.lean)
in Section 1 are checked in Lean. The prime distribution and counting
arguments are on paper. A [smoothing argument](delay-smoothing.md)
lowers the logarithmic exponent in the threshold of Section 7 to $1/3$.
A [sieve on the squared error](delay-prime-sieve.md) removes that logarithm
and gives the order of magnitude at a sufficiently large fixed multiple of
$P^{7/12}$.
[Inverting the distribution](gap-inversion.md) recovers the law of
consecutive prime gaps if a limiting law exists.

## 1. Fixing the index before optimizing the shape

Write $x=\lambda p^{1/8}$. For $z$ in a fixed small neighborhood of
$z_*$ define $A(z)>0$ by $A-1/A=z^{-2}$, and put
$a_0(z)=\min(M,A(z))$, $F(z)=za_0(z)$. Then $A(z_*)=M$.

From [the first three sections of the upper bound](unequal-sharp.md),
if $U(p)/p^{3/4}\to C$ along a sequence, a maximizing pair has a
transferred plane of prime index $r$ with $z=r^2/p^{1/4}\to z_*$.
Its normalized minima $a\le b$ satisfy $a\le M$, $b=O(1)$ and

$$
 \frac{U(p)}{p^{3/4}}
 \le \min\{za,1/z+z/b\}+O(p^{-1/4})
 \le F(z)+O(p^{-1/4}).
 \tag{2}
$$

Indeed replacing $b$ by $a$ only increases the second term. The first
term then increases in $a$ and the second decreases, meeting at $A(z)$.
The continuous optimum occurs at $a=b=a_0(z)$. This is feasible near
$z_*$ since $M>2$ and $3z_*^2<M$.

For $z<z_*$ the derivative of $F$ is $M$. For $z>z_*$ it is
$A(3-A^2)/(A^2+1)$ and its right limit at $z_*$ is $-7M/19$.
As $z-z_*=(r-x)(r+x)/p^{1/4}$, we have

$$
 p^{3/4}(C-F(z))=(2M\lambda+o(1))p^{5/8}
 \begin{cases}x-r & r\le x,\\ \rho(r-x)&r\ge x.\end{cases}
 \tag{3}
$$

In particular, for all sufficiently large primes,

$$
 \Delta(p)\ge(2M\lambda-o(1))p^{5/8}D(x)-O(\sqrt p).
 \tag{4}
$$

To see uniformity, take any sequence. Away from $U(p)/p^{3/4}=C$
on the lower side, the claim follows from $D(x)=o(x)$ by the prime
number theorem. The only possible limiting obstruction is the endpoint,
where (2) and (3) apply, with either choice of side.

## 2. A local construction

In the next three sections write $P$ for a large real parameter,
$L=\log P$, $B=\sqrt P$, $T=P^{1/8}$. Take any interval $I\subset[P,2P]$
of length at most $hP$, with midpoint $Q$, and any prime $r$ for which
$z_Q=r^2/Q^{1/4}$ is sufficiently close to $z_*$. Assume

$$
 T^{-4/3}L^{3/2}\le h\le h_0
$$

with $h_0$ a small fixed positive constant. We claim that all primes $p\in I$ except at most

$$
 O(hP/L^{3/2})
 \tag{5}
$$

satisfy

$$
 U(p)\ge p^{3/4}\left(F(r^2/p^{1/4})-O(h)\right).
 \tag{6}
$$

All constants are uniform. We count the failures first on integers.

Set $k=r^2$, $a_0=a_0(z_Q)$ and $v_0=\sqrt{1-4/a_0^2}$. Shrink
the neighborhood so $0.4<v_0\le1/2$. Take all odd $W$ prime to $r$
with $(1-h)k<W<k$. For each choose integers $d$ in

$$
 a_0\sqrt Q\le d\le(a_0+h)\sqrt Q,\qquad
 d\equiv-W^2\pmod{4k}.
 \tag{7}
$$

Restrict to those with all prime factors exceeding $P^\kappa$, for a
small absolute constant $\kappa>0$. The resulting set $\mathcal D$ has

$$
 N=|\mathcal D|\gg h^2 B/L,\qquad
 \max_{d\in\mathcal D}\tau(d)\ll1,
 \tag{8}
$$

as proved in Section 3. For $d\in\mathcal D$ set

$$
 V_d=\{v\in\mathbb Z:(v_0-6h)d<v<(v_0-5h)d\}.
$$

We have $|V_d|\asymp hB$ since $d\asymp B$. We allow every integer
in the interval. For prime $p>d$, a solution of $d\mid 4p+v^2$
necessarily has $(v,d)=1$.

Suppose $p\in I$ is prime and there are $d\in\mathcal D$, $v\in V_d$
with $4p+v^2\equiv0\bmod d$. Then $e=(4p+v^2)/d$ satisfies
$1-O(h)\le e/d<1$. Indeed $4p/d^2\le4/a_0^2+h$, while
$(v/d)^2\le v_0^2-3h$ for small enough $h_0$. The binary Gram
matrix with diagonal $d,e$ and pairing $v$ has minimum $e$.
For second coordinate $\pm1$ use $|v|<d/2$, and for absolute value
at least two the norm is at least $16p/d>d$.

Now apply [the two-lattice construction, Section 1](unequal-bdh.md).
Here $d\equiv3\bmod4$, $r\nmid pd$ and $W^2\equiv-d\bmod4k$.
Writing $z=r^2/p^{1/4}$, its explicit lower bound gives

$$
 U(p)/p^{3/4}\ \ge\
 \min\left\{ze/\sqrt p,\ 4/z,\
 1/z+\frac z{d/\sqrt p}(W/k)^2\right\}.
$$

Both $e/\sqrt p$ and $d/\sqrt p$ are $a_0+O(h)$, $W/k=1+O(h)$,
$4/z>C$ and $a_0(z)=a_0+O(h)$ by local Lipschitz continuity.
We obtain (6).

## 3. A supply of moduli and control of their divisors

There are $\asymp hk$ choices of $W$. Their classes in (7) are
distinct since two roots modulo the odd prime square $k$ agree up to
sign, and two elements of this interval cannot sum to a multiple of $k$.
Write $d=4k m-W^2$. The interval of $m$ has length $J\asymp hB/k$,
so $J\gg P^{1/12}$. For each $W$ at least $\gg J/L$ values have
all prime factors above $P^\kappa$. We give the short sieve argument
to specify the uniformity in the progression.

Take $y=P^\kappa<r$. Every odd prime $\ell\le y$ forbids exactly one
class of $m$ modulo $\ell$. Partition these primes into blocks
$(y^{2^{-i-1}},y^{2^{-i}}]$, $i\ge0$, stopping at 2. By Mertens'
theorem each block has $\sum 1/\ell\le K$ for an absolute $K$.
For a fixed integer $b$ use the even Bonferroni truncation $U_i$
through degree $2(b+i)$ for avoiding the forbidden events, and let
$E_i$ be the unsigned next term. Thus $U_i\ge I_i\ge0$ and
$U_i-I_i\le E_i$ for the true avoidance indicator $I_i$.
A lower bound for $\prod I_i$ is

$$
 \prod_i U_i-\sum_i E_i\prod_{j\ne i} U_j .
$$

Under independent events of probabilities $1/\ell$, each $\mathbb E U_i$
is bounded below by the product of $1-1/\ell$ in that block, hence by
a positive constant. Also $\mathbb E E_i\le K^{2(b+i)+1}/(2(b+i)+1)!$.
Choose $b$ so large that $\sum_i\mathbb E E_i/\mathbb E U_i<1/2$.
The independent expectation of the lower bound is then $\gg1/L$.
In the actual interval each monomial has count equal to $J$ times its
independent expectation plus $O(1)$ by the Chinese remainder theorem.
Every product of primes involved is at most
$y^{\sum_{i\ge0}(2(b+i)+1)2^{-i}}=y^{4b+6}$.
Each expansion has at most that many distinct terms by unique
factorization. Choose $\kappa(4b+6)<1/14$. The total rounding error
$O(y^{4b+6}\log L)$ is $o(J/L)$, as required.

This proves the first part of (8). Bounded divisor count follows
from $d\asymp B$ and the restriction on prime factors. For $f>1$
dividing some $d\in\mathcal D$, write $M_f$ for the number of
such $d$. Two bounds will be used.

* We have $M_f\ll NP^{-\sigma}$ for some fixed $\sigma>0$.
  Indeed $f>P^\kappa$ is prime to $4k$. Each $W$ contributes
  $O(J/f+1)$ choices, giving $M_f\ll NL(P^{-\kappa}+P^{-1/12})$.
* For $f\ge hB$ the interval of possible $d$ has length $O(hB)$,
  so $M_f\ll1$.

## 4. Mean square on the window

Write $\mathrm e(t)=\exp(2\pi i t)$ and define

$$
 f_d(n)=\#\{v\in V_d:4n+v^2\equiv0\bmod d\}
 =\sum_{j\bmod d} c_d(j)\,\mathrm e(jn/d).
$$

The average of $\sum_d f_d$ is $\mu=\sum_d |V_d|/d\asymp hN$.
Here average denotes the constant Fourier coefficient. For every $f\mid d$,
orthogonality on the frequencies $a/f$ gives

$$
 \sum_{a\bmod f}|c_d(ad/f)|^2
 =\frac{f}{d^2}\#\{v,w\in V_d:v^2\equiv w^2\bmod f\}.
$$

Factor the difference of the squares. For some $u\mid f$,
$u\mid v-w$ and $f/u\mid v+w$. The two integers $v-w,v+w$ each
vary in intervals of length $O(hB)$ and determine $(v,w)$. Thus
the collision count is at most

$$
 \ll\sum_{u\mid f}(1+hB/u)(1+hBu/f)
 \ll hB+(hB)^2/f
$$

by (8). The coefficient sum above is $O(h^2)$ for $f<hB$,
and the full sum at $f=d$ is $O(h)$.

Group all nonzero frequencies by their reduced fractions $a/f$.
For $1<f<hB$ Cauchy–Schwarz for each fraction costs at most
$\max M_f\ll NP^{-\sigma}$. Summing over the boundedly many divisors
per $d$, the squared coefficients sum to $O(N^2h^2P^{-\sigma})$.
The circular spacing is $\gg(hB)^{-2}$. Since $(hB)^2\le hP$,
the dual form of the [Montgomery–Vaughan large sieve, Theorem 1](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=1)
bounds the mean square summed over $I\cap\mathbb Z$ for this part
by $O(hP\cdot N^2h^2P^{-\sigma})$.

For $f\ge hB$ we have $M_f\ll1$, so the squared coefficients
sum to $O(Nh)$. We estimate the off-diagonal terms individually.
The coefficient $c_d(ad/f)$, for $(a,f)=1$, is a quadratic exponential
sum with unit leading coefficient modulo the odd number $f$, divided
by $d$. Since $|V_d|\ll f$, it has absolute value

$$
 \ll \sqrt f\,L/B .
$$

Indeed each complete sum, including a linear term, has absolute value
$\sqrt f$ by squaring and summing over differences. The normalized
Fourier coefficients of an interval of length $O(f)$ have absolute
sum $O(\log(2f))$ by the geometric series bound. Completion gives
the claim, also valid after adding the $O(1)$ contributions to
the same fraction.

For two denominators $f,g$, sum the absolute geometric series bound
over unequal reduced frequencies with these denominators. Write
$\|v\|$ for the distance to the nearest integer. Then

$$
 \sum_{a,b:\ a/f\ne b/g}\|a/f-b/g\|^{-1}\ll fg L,
$$

where fractions lie in $[0,1)$. Indeed on using all residues modulo
$f,g$, the differences modulo one have spacing
$1/\operatorname{lcm}(f,g)$ and multiplicity $\gcd(f,g)$.
Omit the zero difference. This also covers $f=g$. There are $O(N)$
denominators by (8) and all are $O(B)$. Thus the large-denominator
part has summed mean square at most

$$
 \ll hP\cdot Nh+\frac{L^3}{B^2}
 \left(\sum_{f\ge hB:\ M_f>0}f^{3/2}\right)^2
 \ll hP\cdot Nh+N^2 B L^3.
$$

A failure contributes $\mu^2$ to the summed squared deviation of the
total from $\mu$. Combining both groups and dividing by $hP\mu^2$,
the number of failures divided by $hP$ is at most

$$
 \ll P^{-\sigma}+\frac1{Nh}+\frac{L^3}{h^3B}
 \ll L^{-3/2}
$$

by $h^3B\ge L^{9/2}$. This proves (5).

## 5. Passing from windows to the two neighbors

Take $h=T^{-4/3}L^{3/2}$. Partition $[P,2P]$ into intervals of length
at most $hP$, also cutting at every point where $x=\lambda p^{1/8}$
passes a prime. Use open pieces and omit the endpoints. There are
$O(1/h+T)=O(1/h)$ pieces and both neighboring primes are fixed in
each piece. The prime number theorem ensures that for either
$r=q_\pm(x)$ we have $r/x\to1$ uniformly. Apply (5) to each piece
for both choices of $r$. The total exceptional count is
$O(P/L^{3/2})$, including endpoints. Using (3), every remaining prime
satisfies

$$
 \Delta(p)\le(2M\lambda+o(1))p^{5/8}D(x)+O(hP^{3/4}).
 \tag{9}
$$

The number of primes with $D(x)\le1$ is $O(P/L^2)$.
Indeed the $O(T/L)$ primes on the $x$ scale contribute intervals
of length $O(P^{7/8})$ on the $p$ scale. Enlarge these if necessary
and use [Guth–Maynard, Corollary 1.3, pp. 2–3](https://arxiv.org/pdf/2405.20552#page=2)
for the short-interval prime number theorem. Since $hT\to0$, (4)
and (9) give (1) off a set of relative density zero, by summing
over dyadic intervals.

**A uniform additive error outside the exceptional set.**
One can retain the continuous profile itself. For both neighbors put
$z_\pm=q_\pm(x)^2/p^{1/4}$. Outside the exceptional set of (9),

$$
 \frac{U(p)}{p^{3/4}}=\max\{F(z_-),F(z_+)\}+O(h).
$$

The lower bound is (6) on both sides. For the upper bound, this
lower estimate first forces $U(p)/p^{3/4}\to C$ since $z_\pm\to z_*$
and the [limsup bound](unequal-sharp.md) holds. The maximizing
index in (2) may be farther away than the immediate neighbor, but
$F$ increases on the left of $z_*$ and decreases on its right in a
neighborhood of the maximum. Hence its value is at most the larger of
the two neighbor values. Also $p^{-1/4}=o(h)$.

Put $m=\lfloor T^{1/4}\rfloor$.
[Guth–Maynard, Corollary 1.4](https://arxiv.org/pdf/2405.20552#page=3)
shows that $(n,n+m]$ contains a prime except for
$O_A(T/L^A)$ integers $n\asymp T$, for any fixed $A>0$.
Use finitely many dyadic intervals at scale $T$, with exponent
$1/4>2/15+1/20$. Apply this with $n=\lfloor x\rfloor$
and $n=\lfloor x\rfloor-m$. Each exceptional integer has $O(P^{7/8})$
preimages for $p$, so we may require that both neighbors are within
$2m$ of $x$, at the cost of $O_A(P/L^A)$ exceptions. On either side
of $z_*$ the corresponding branch has bounded second derivative.
The error in retaining just the linear term of (3) is
$O(P^{3/4}(m/T)^2)=O(T^{9/2})=o(hP^{3/4})$. This proves

$$
 \Delta(p)=2M\lambda p^{5/8}D(x)+O(P^{7/12}L^{3/2})
$$

except for $O(P/L^{3/2})$ primes.

## 6. The distribution in terms of actual prime gaps

For $y\ge0$ write $t=yL$. Let $\mathbb P_P$ denote the uniform
law on primes $P<p\le2P$. Set $J=[\lambda T,\lambda 2^{1/8}T]$.
Then

$$
 \mathbb P_P\left(\Delta(p)>2M\lambda p^{5/8} t\right)
 =\frac8{\lambda^8 P}\sum_{q<q'}\int_{J\cap(q+t,q'-t/\rho)} x^7\,dx+o(1),
 \tag{10}
$$

uniformly in $y$. The sum runs over consecutive primes and empty intervals
contribute zero.

For $D(x)>t$ the intervals in (10) are exact. Under
$p=(x/\lambda)^8$ each maps into a $p$ interval of length
$O(P^{7/8}T^{3/4})=O(P^{31/32})$, since the same short-interval
theorem gives $q'-q=O(T^{3/4})$ here. Intervals shorter than
$P^{3/4}$ after mapping have total length and integer count
$O(TP^{3/4})=o(P/L)$. Apply that theorem on all other mapped
intervals and use $\log p\sim L$. Its range includes every length
between $P^{3/4}$ and $O(P^{31/32})$. Dividing by the prime count
gives the integral. For $t>0$ a multiplicative change of $1+O(\epsilon)$ in $t$
changes the right side by $O(\epsilon)$ uniformly for small
$\epsilon>0$. Only gaps of length $\gg t$ can contribute, and the
total length of gaps meeting $J$ is $O(T)$, so there are $O(T/t)$ of
them. The endpoints move by $O(\epsilon t)$ and the weight is $O(1/T)$.
By (1) the transfer to the deficit costs $o(1)$ in probability
and a multiplicative $1+o(1)$ in the threshold. For $y=0$ use the positivity of the deficit for
large primes from [the second term of the upper bound](unequal-sharp.md).

## 7. Exact frequency of small deficits

Suppose that $V=V(P)>0$ satisfies

$$
 P^{7/12}L^{3/2}=o(V),\qquad V=o(P^{5/8}L).
$$

Then

$$
 \#\{P<p\le2P:\ p\ \mathrm{prime},\ \Delta(p)\le V\}
 \sim \frac{832\lambda}{21 C}(2^{3/8}-1)
         \frac{V P^{3/8}}{L^2}.
 \tag{11}
$$

The relative error here needs a local use of (5) since its global
exceptional set could swamp a shrinking target.

Write $w=V/P^{5/8}$, so $hT=o(w)$ for $h=T^{-4/3}L^{3/2}$.
Fix $0<\epsilon<1/2$. By (4), any success in (11) has

$$
 D(x)\le\frac{(1+\epsilon)V}{2M\lambda p^{5/8}} .
 \tag{12}
$$

Conversely, impose (12) with $1-\epsilon$ in place of $1+\epsilon$.
The allowed $x$ form a union of intervals centered asymmetrically at
the primes $q$ in or near $J$, each of length $O(w)$. On the $p$ scale
these have length $O(wP^{7/8})$. For each $q$, partition the interval
into $O(w/(hT))$ pieces of length at most $hP$ and apply (5)–(6) with
$r=q$. This is valid on the complete interval since $w=o(T)$.
By (3) and $hP^{3/4}=o(V)$, each covered prime outside the
exceptions satisfies $\Delta(p)\le V$. Summing the exceptions
over all $q$ gives at most

$$
 O\left(\frac T L\,\frac{w}{hT}\,
           \frac{hP}{L^{3/2}}\right)
 =o(wP/L^2).
$$

To see this even on overlaps, use the interval for $q$ defined by
$x-q$ on its right and $\rho(q-x)$ on its left. No nearest-neighbor
condition is needed for this lower count.

For either sign, near $q$ the widths in $x$ are
$(1\pm\epsilon+o(1))V\lambda^4/(2Mq^5)$ to the right and $1/\rho$
times this to the left, by $p=(x/\lambda)^8$ and $w=o(T)$.
The smooth change of variable is uniform there. We may omit all
intervals meeting the endpoints of $J$, since even counting the
$O(1+w)$ possible centers there gives an error
$O((1+w)wP^{7/8}/L)=o(wP/L^2)$ after the short-interval theorem.
Every full interval on the $p$ scale has length $\asymp wP^{7/8}$,
in the admissible range of that theorem since $w\gg T^{-1/3}$ and
$w=o(L)$. Subintervals can always be enlarged to this length for
an upper bound.

The number of pairs of centers with separation $O(w)$ is
$O(wT/L^2)$, hence overlaps have total prime count
$O(w^2 P/L^3)=o(wP/L^2)$. Here are details of the prime-pair estimate.
For a positive shift $m\ll w$ and primes $q,q+m\asymp T$,
each odd prime $\ell\le T^\nu$ forbids two residue classes unless
$\ell\mid m$, when it forbids one. Apply the upper truncations of
Section 3 with $y=T^\nu$ and small fixed $\nu>0$. The same bound
for the sum of local densities holds with $2K$ in place of $K$.
The product of expected upper truncations is at most a constant
times the independent product since the relative errors are summable.
A modulus $d$ in the expansion contributes at most $2^{\omega(d)}\le d$
rounding errors, so $\nu$ may be chosen to make their sum $O(T^{1/2})$.
By Mertens' theorem the resulting upper bound for fixed $m$ is

$$
 \ll\frac{T}{L^2}\prod_{\ell\mid m,\ \ell>2}
 \left(1+\frac1{\ell-2}\right).
$$

The product has bounded mean by expansion, using
$\prod_{\ell>2}(1+1/(\ell(\ell-2)))<\infty$ over primes. This proves
the estimate, also when $w$ is so small that no overlap can occur.

Finally each full interval gives

$$
 (1\pm\epsilon+o(1))\frac{4V}{M\lambda^4 L}
     (1+1/\rho)q^2
$$

primes. By partial summation and the prime number theorem,

$$
 \sum_{q\in J\cap\mathcal P} q^2
 \sim \frac{8\lambda^3}{3L}(2^{3/8}-1)P^{3/8},
$$

where $\mathcal P$ is the set of primes. Sum and let
$\epsilon\downarrow0$. This gives (11) since $1+1/\rho=26/7$
and $M\lambda^2=C$.
