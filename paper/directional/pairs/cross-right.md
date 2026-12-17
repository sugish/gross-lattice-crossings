# The cost of separately sieving the prime bands

Use the quadratic rows, the fixed signed sum and $\xi=1/20000$ from
[the signed comparison](high-lower.md). The Type I level is $P^\alpha$
with $\alpha=0.376$, while the divisor identity uses $\theta=0.3759$.

**Proposition.** For fixed sufficiently small $\epsilon$ and then
sufficiently small fixed mesh $h$ as in that comparison,
$$
                         F_{\rm high}\ge-12.8111 B_P
$$
for all sufficiently large $P$. There is a sharp optimization behind
this modest change to [the earlier bound](high-upper-credit.md).
In the limiting pointwise profile problem below, the entire family
of nonnegative additive prime charges with a free constant has
minimum cost $11.8853569\ldots$ under separate Selberg pricing.
Thus changing those charges alone has limited scope. This optimization
says nothing about the true distribution of the profiles or the
best possible bound from a sieve that uses correlations.

## 1. Using the extra Type I level

Write $t_m=\log_P m$ and
$$
 a=\alpha/2,\qquad b=1/5,\qquad c=1/4,\qquad
 d=(1-\theta)/3,\qquad z=(1-2d)/3.
$$
Thus $a<z<b<d<c$. Set
$$
 w(t)=\frac{2}{t(\alpha-t)},\qquad
 J(x,y)=\int_x^y w(t)\,dt
       =\frac{2}{\alpha}\log\frac{y(\alpha-x)}{x(\alpha-y)}.
$$
Define
$$
 C_*=\frac2a+\frac59J(a,z)+\frac23J(z,b)+\frac13J(d,c).
                                                               \tag{1}
$$

First fix $\theta/2<a'<a$. In
[the signed comparison (2)](high-lower.md#1-a-reverse-comparison-with-the-signed-sum)
replace the threshold $p>P^{\theta/2}$ in the definition of $D(n)$
by $p>P^{a'}$, obtaining $D'(n)$. This keeps the same error budget
if $h$ is chosen sufficiently small, now depending also on $a'$.
Indeed the extra boundary terms have $pq\mid n$,
$0\le t_q-t_p\le2h$, $t_{pq}\le2a'+2h$. Put $\rho=\alpha-2a'>0$
and take $h<\rho/8$. Apply the
[rough multiple proof](strip-least-boxes.md#2-an-upper-bound-for-rough-multiples)
to these $pq$ using level $P^{\rho/4}$ and prime cutoff
$P^{\epsilon'}$ for $0<\epsilon'\le\min(\epsilon,\rho/100)$.
The quotient of $n$ by $pq$ has all primes above this cutoff.
The combined moduli are below $P^\alpha$ and the reciprocal sum
over $pq$, including squares, is $O_{\epsilon'}(h)$ for large $P$.
Thus the extra cost is $O_{\epsilon'}(hB_P)+o(B_P)$, since the number
of terms for a given such $n$ is bounded. Choose the sum of **all**
boundary errors at most $\xi B_P/2$, leaving $\xi B_P/2$ for the
unchanged small-prime errors. No enlargement of the inner boxes is
required.

For any small fixed $\gamma>0$ replace the cutoffs
$(z,b,d,c)$ of the [prime charges](high-upper-credit.md#1-the-weights)
by $(z-\gamma,b+\gamma,d-\gamma,c+\gamma)$ and use $a'$ for their
left endpoint. The same proof applies to $D'$ when $h$ is sufficiently
small. In particular $3(d-\gamma)+4h<1-\theta$ and
$3(z-\gamma)+4h+2(d-\gamma)<1$. For large $P$ the first three
nearby factors in the two maximal cases lie below the required
upper endpoints since $t_n=1+o(1)$. The five-factor repetition
estimate is unchanged since $a'>\theta/2$.

In the [odd Selberg squares](high-lower.md#3-selberg-upper-bounds-using-odd-divisors)
take $Z_1=P^{a'}$ and $Z_\ell=P^{(\alpha-t_\ell)/2}$ for each
charged prime $\ell$. The latter are smaller than $P^{a'}$ since
$3a'>\alpha$. Every modulus is at most $P^\alpha$ and the divisor
multiplicities are unchanged. Thus the total cost of the comparison
triple on the $a_n$ side and the omissions $D'$, in units of $B_P$,
is at most
$$
 \frac2{a'}+\frac59J(a',z-\gamma)+\frac23J(z-\gamma,b+\gamma)
              +\frac13J(d-\gamma,c+\gamma)+o(1).
$$
The displayed constant tends to $C_*$ as $a'\uparrow a$ and
$\gamma\downarrow0$. Fix these parameters first so that the constant
is below $11.88536$, then choose $h$. By
[the signed comparison (6)](high-lower.md#4-returning-to-the-high-conductor-test)
with $D'$ as just proved, nonnegativity on primes and $2I>0.07432$,
the proposition follows from
$1+11.88536-0.07432+1/20000<12.8111$.

## 2. A continuous optimization problem

In the zero-mesh profile model, $s_i$ are ordered exponents in
$[a,1]$ summing to one, with one entry per prime, and distinct primes
may have the same limiting exponent. The following are the constraints
used for the charges above.

* Three entries in $(1-2\theta,\theta)$ can cost two.
* Four or five entries can cost up to two without further tests.
  For four entries the cost can be three if
  $s_1=s_2=s_3$ and $s_4\le\theta$.
* For five entries the cost can be three if $s_1=s_2$ and four
  if $s_1=s_2=s_3$.

These are relaxed pointwise tests. They incorporate the necessary
near-ties and largest-factor restriction used for costs above two
after discarding five-factor repetitions. We do not assert that
every profile occurs in the arithmetic sequence.

Choose $B\ge0$ and a nonnegative measurable function $g$ on
$[a,\theta]$, extended by zero elsewhere. Require
$B+\sum_i g(s_i)$ to cover every indicated cost. Price this majorant at
$$
                    {\cal C}=B/a+\int_a^\theta w(t)g(t)\,dt .    \tag{2}
$$
This is the limiting **separate** upper pricing of Section 1. In
particular overlaps count at their full additive price.

**Claim.** The minimum of (2) is (1). The unique optimal constant is
$B=2$. One optimal function is $5/9$ on $(a,z)$, $2/3$ on $(z,b)$,
$1/3$ on $(d,c)$ and zero elsewhere, assigning four to each of
$a,z,b,d,c$ to cover endpoints free of integral cost.

Indeed the constant covers all costs at most two. A four-entry cost
of three requires $d\le s_1=s_2=s_3\le c$. In five entries with cost
at least three, $s_1=s_2\le b$. At cost four either $s_1>z$ and
the first three supply two, or $s_1\le z$ and the largest exponent
is at least $(1-3z)/2=d$ and at most $1-4a<c$. This proves feasibility.

## 3. A matching lower bound by integrating three profiles

Write $g$ for any feasible function of finite cost. For $a<s<b$
apply the five-entry constraint
$$
                    3g(s)+g(x)+g(y)\ge4-B .
$$
If $a<s<z$ take $x=d-(z-s)$ and $y=d+4(z-s)$. Then $b<x<d<y<c$,
using $d-z+a>b$ and $d+4(z-a)<c$. If $z<s<b$ take
$x=y=(1-3s)/2\in(b,d)$. In both cases $3s+x+y=1$.
Integrate against $w(s)/3$. This uses the full density $w$ on
$(a,b)$. On $(b,d)$ the two choices use at most $w/3$ and $4w/9$
respectively, since $w$ increases on $[a,\theta]$ and the two
absolute derivatives are $1$ and $3/2$. On $(d,c)$ the remaining
density is
$$
 v(t)=w(t)-\mathbf1_{d<t<d+4(z-a)}w(z-(t-d)/4)/12 ,
$$
where the subtracted term is taken as zero off its interval.
It is nonnegative and its integral is $J(d,c)-J(a,z)/3$.

For $d<t<c$ use the four-entry constraint
$3g(t)+g(1-3t)\ge3-B$, integrated against $v(t)/3$.
The last argument uses density at most $w((1-u)/3)/9$ at
$c<u<\theta$. Thus the two integrations give
$$
 \int_a^\theta wg
 \ \ge\ \frac{4-B}{3}J(a,b)+\frac{3-B}{3}
        \left[J(d,c)-\frac{J(a,z)}3\right]
        +\int_c^\theta W(u)g(u)\,du,\qquad
 W(u)=w(u)-\frac19w((1-u)/3).                                   \tag{3}
$$
The positive function $W$ is increasing there.

Adding $B/a$ to the first two terms on the right gives exactly
$C_*+D(B-2)$ with
$$
 D=\frac1a-\frac13J(a,b)-\frac13J(d,c)+\frac19J(a,z)
   \in(4.29,4.30).
$$
This suffices for $B\ge2$. For $B<2$, use the three-entry profiles
$(u,(1-u)/2,(1-u)/2)$, $c<u<1/3$. Their last two entries are
less than $3/8<\theta$, and $c>1-2\theta$. Integrating their
constraints against the density
$$
 \min\{W(u),\, W((1-u)/2)/4\}
$$
uses at most $W$ on $(c,\theta)$, since the first entry lies below
$1/3$ and the other entries above it, each with absolute derivative
$1/2$. Consequently the last integral in (3) is at least
$$
 (2-B)\int_c^{1/3}\min\{W(u),\, W((1-u)/2)/4\}\,du > 4.4(2-B).
$$
Together these prove the claim, including strict loss when $B\ne2$.

Run **python -B -O cross-right.py** for rational upper and lower
bounds on the logarithms and a lower sum for the last integral.
The checker covers numerical inequalities only.
