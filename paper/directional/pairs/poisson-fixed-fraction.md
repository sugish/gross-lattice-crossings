# Fixed and decreasing fractions of signed sums in any fixed dimension

The [three-dimensional majority argument](poisson-plane-majority.md)
uses a successful pair differing in each individual sign. Below half
that pair may be absent. Instead, look for changes of at most
$\lceil\log_2(1/a)\rceil$ signs at a time. Distinct prime orders let us
separate every input that changes. The few signs left over can be
handled together using a single successful sum.

## 1. Statement

Fix an integer $d\ge2$, put $k=d-1$, and let $\kappa_d$ denote the volume
of the Euclidean unit ball in dimension $d$. Take a unimodular lattice
$L$ with Haar probability in dimension $d$. Conditional on $L$, take
independent uniform points $x_i$ of exact orders $p_i$ in $\mathbb R^d/L$,
where $p_1,\ldots,p_m$ are the first $m$ odd primes. Use **zero shift**.
Among the $M=2^{m-1}$ sign labels modulo simultaneous reversal, let $Y$
count those with $\sum_i\sigma_i x_i$ at distance at most $u$ from zero,
where $\kappa_d u^d=x/M$ and $x>0$ is fixed. Put
$$
 B_j=\prod_{i=1}^m\frac{p_i^j-1}{p_i^d-1},\qquad A_m=u^{dk}B_k.
$$

For a unit-covolume lattice $\Lambda$ in dimension $k$, define
$$
 G_\Lambda(R)=\Pr_{z\ \mathrm{uniform\ on}\ \mathbb R^k/\Lambda}
   \{\operatorname{dist}(z,0)\le R\},\qquad
 R_a(\Lambda)=\inf\{R:G_\Lambda(R)\ge a\}.
$$
Thus $R_1$ is the covering radius. The CDF is continuous and strictly
increasing up to that radius. Indeed each distance level has measure
zero by lifting to countably many spheres, and the distance function on
the connected torus attains each intermediate value. A nonempty open
preimage has positive measure. Let $\mu_k$ be Haar probability on the
space $X_k$ of unit-covolume lattices, with $X_1=\{\mathbb Z\}$.

**Theorem.** For every **fixed** $0<a<1$ as $m\to\infty$,
$$
 \begin{aligned}
 \Pr(Y>aM)&\sim C_{a,d} A_m,\\
 \Pr(Y=M)&\sim C_{1,d} A_m,\qquad
 C_{a,d}=\frac{\kappa_d}{2\zeta(d)}
       \int_{X_k}R_a(\Lambda)^{-dk}\,d\mu_k(\Lambda)
                    \qquad(0<a\le1).
 \end{aligned}                                                    \tag{1}
$$
For any integer sequence $r\to\infty$ with $r\le M$, writing $(Y)_r$
for the falling factorial,
$$
 \frac{\mathbb E[(Y)_r\,;\ Y>aM]}{(M)_r}\sim C_{1,d}A_m.           \tag{2}
$$
The constants are positive and finite since $R_a\ge(a/\kappa_k)^{1/k}$.
All normalizations in (1) are for the Euclidean radius $u$.
These statements concern a random lattice with its torsion inputs.
Section 6 permits a decreasing fraction under an explicit size condition.
See also the [sharp logarithmic boundary](poisson-moving-threshold.md)
and the [full high moment](poisson-high-moments.md).

## 2. Short differences on a subcube

**Lemma.** Put $s=\lceil\log_2(1/a)\rceil$ and $R=d u p_m^s$.
If $Y>aM$, every $x_i$ belongs to the subtorus $(V+L)/L$ with
$$
              V=\operatorname{span}_{\mathbb R}(L\cap\overline B_R).
                                                                  \tag{3}
$$

**Proof.** Use all sign vectors before identifying opposite labels.
The successful set $S$ has density $Y/M>a$. Call an index good if some
two members of $S$ at Hamming distance at most $s$ differ there. The
remaining set $T$ has fewer than $s$ indices. Otherwise fix any $s$
of them. Each subcube varying just those signs contains at most one
success, giving density at most $2^{-s}\le a$.

Write $V_0$ for the span in (3) using radius $2u p_m^s$. For a successful
pair differing on $I$ with $|I|\le s$, subtract lifts of norm at most $u$.
The resulting vector $w$ represents $\sum_{i\in I}\pm2x_i$.
Multiplication by $\prod_{i\in I}p_i$ gives a lattice vector of norm
at most $2u p_m^s$. Thus $w\in V_0$. In the torus, multiplying by the
product over $I\setminus\{i\}$ isolates an invertible multiple of $x_i$
modulo $p_i$, since all primes are odd and distinct. Hence every good
input is in $(V_0+L)/L$.

For large $m$ we have $R<1$, as $p_m=O(m\log m)$ and $s$ is fixed.
The determinant of $d$ independent lattice vectors would be at least
one, so $\dim V_0\le\dim V\le k$. Take any successful lift $z$, and put
$P_T=\prod_{i\in T}p_i$. Then $P_T z\in V_0+L$. Choose independent
vectors from $L\cap\overline B_{2u p_m^s}$ spanning $V_0$. Reduce the
$V_0$ component modulo their integer span so that its coefficients
have absolute value at most $1/2$. This gives
$$
 P_T z=v+l,\qquad v\in V_0,\quad |v|\le k u p_m^s,\quad l\in L,\quad
 |l|\le (1+k)u p_m^s=R.
$$
Consequently $z\in V$. Subtracting the good inputs in the torus now
puts the signed sum over $T$ in $(V+L)/L$. The same prime-by-prime
separation gives (3) for each remaining input. If $R\ge1$ and $V$ is
proper, its dimension is still at most $k$ and the same argument
works. If $V$ is the entire space there is nothing to prove.

For the rest of the proof take $m$ sufficiently large that $R<1$.
For each fixed $L$, the probability of membership of all inputs in
this subtorus is $B_{\dim V}$, because $L\cap V$ is primitive and a
basis extends to a basis of $L$. Ranks less than $k$ contribute at most
$B_{k-1}=o(A_m)$, since $B_{k-1}/B_k\le\prod_i p_i^{-1}$ and
$u^{-dk}=O(M^k)$. This also covers $k=1$ with $B_0=0$.

## 3. Counting short hyperplanes

Write $\lambda_k(\Gamma)$ for the last successive minimum of a rank-$k$
lattice in its span. A primitive vector $y\in L^*$ defines a hyperplane
lattice $\Gamma=L\cap y^\perp$ of covolume $q=|y|$. Indeed adjacent
layers of $L$ have spacing $1/q$ and $L$ has covolume one. The pair
$\{y,-y\}$ gives the same hyperplane.

For a nonnegative Borel test $F$ of $q$ and the isometry class of the
normalized lattice, the mean over such **unoriented** hyperplanes is
$$
 \mathbb E_L\sum_{\{y,-y\}} F(q,q^{-1/k}\Gamma)
 =\frac{d\kappa_d}{2\zeta(d)}\int_0^\infty q^{d-1}
              \int_{X_k}F(q,\Lambda)\,d\mu_k(\Lambda)\,dq.         \tag{4}
$$
Here and below the sum ranges over primitive dual vectors modulo sign.

For clarity, use the row convention and the Haar coordinates in
[Strömbergsson (2010), §2, (2.9)–(2.12)](https://arxiv.org/pdf/1008.3805#page=11),
also given in [Strömbergsson (2011), §2.1, (2.10)–(2.12)](https://arxiv.org/pdf/1104.0108#page=7).
Marking a primitive dual vector before the sign quotient amounts to
choosing a basis whose first row pairs to one with it and whose other
rows pair to zero. Unfolding the sum over markings replaces the integral
on the full lattice quotient by one modulo precisely the integer changes
of basis preserving that first column of pairings. These are the matrices
with top row $(1,n)$ and bottom block $(0,U)$ for $n\in\mathbb Z^k$,
$U\in\mathrm{SL}_k(\mathbb Z)$. This unfolding follows by tiling with
translates of a fundamental region, since primitive integer columns
form a single orbit.

The first row has positive height $b=1/q$ along the chosen unit normal.
The other rows form a basis of $b^{-1/k}\Lambda$ in the orthogonal
hyperplane. In the cited coordinates the Haar density is
$$
 \zeta(d)^{-1} b^{-d-1}\,db\,d\sigma\,d\mathbf u\,d\mu_k
$$
on the group, with surface area $d\sigma$ on the unit sphere and the
lower-dimensional Haar measure normalized to quotient volume one.
The shear $\mathbf u$ can be expressed in coordinates of the bottom
rows by a unit triangular change, hence with determinant one. Integrating
modulo $U$ and then modulo $n$ gives $X_k$ and a shear torus of volume
one. Integrating the direction contributes $d\kappa_d$, changing
$b$ to $q$ gives $q^{d-1}dq$, and dropping orientation divides by two.
This proves (4).

When $\lambda_k(\Gamma)\le R<1$, the hyperplane equals $V$ by (3) and
the determinant bound. Conversely each $V$ of dimension $k$ yields
exactly one such unoriented hyperplane by primitivity. In this range
$q\le R^k$ by taking $k$ independent vectors of length at most $R$.
Thus (4) bounds the probability of this rank by $O_d(R^{dk})$.
The next lattice layer has height $1/q>u$, so for inputs in the subtorus
all distance tests take place in the plane of $\Gamma$.

## 4. A uniform cutoff for the last minimum

There is a constant $c_k$ such that every rank-$k$ lattice $\Gamma$
has a basis in which the last vector has perpendicular height
$h\ge\lambda_k(\Gamma)/c_k$ over the earlier ones. To see this,
successively take a shortest nonzero vector in the orthogonal projection
off the preceding span and lift it to a basis vector $w_i$. Each step
extends a primitive partial basis because the projected shortest vector
is primitive in the projected lattice. Reduce its coefficients along
the preceding basis into $[-1/2,1/2]$. For the projected lengths $h_i$,
$$
 |w_i|\le h_i+\tfrac12\sum_{j<i}|w_j|,\qquad
 h_{i+1}\ge(\sqrt3/2)h_i .
$$
For the second inequality lift the next projected vector one step back
and reduce along the current shortest vector, leaving component at most
$h_i/2$ in its direction. The resulting nonzero vector has length at
least $h_i$. The two inequalities give $\max_i |w_i|\le c_k h_k$
with $c_k$ depending only on $k$. Take $h=h_k$.

Put $D=4c_k/a$. If $\lambda_k(\Gamma)>D u$, then a hit requires
the last coordinate modulo one to lie in $[-a/4,a/4]$, since
$u/h<a/4$. Conditional on membership of all inputs, their coordinates
are independent and uniform on the nonzero vectors modulo $p_i$.
Let $\nu_m$ be the empirical probability of all $2^m$ signed sums in
basis coordinates. For any fixed nonzero frequency $\xi\in\mathbb Z^k$,
$$
 \widehat\nu_m(\xi)=\prod_i\cos(2\pi \xi\cdot y_i/p_i),\qquad
 \mathbb E|\widehat\nu_m(\xi)|^2=O_\xi(2^{-m}),                  \tag{5}
$$
where $y_i\in\mathbb F_{p_i}^k\setminus\{0\}$. Indeed, unless $p_i$
divides every component of $\xi$, the individual second moment is
$(1-1/(p_i^k-1))/2$ by the double-angle formula. There are only finitely
many exceptional primes. The estimate is independent of $\Gamma$.

Majorize the indicated interval by a fixed real trigonometric polynomial
of mean less than $a$ on the last circle. Such a polynomial follows by
slightly enlarging the interval with continuous linear shoulders, uniformly
approximating, and adding the approximation error. Its empirical mean
has mean-square deviation from its constant term $O_a(2^{-m})$ by (5).
The probability of more than fraction $a$ is therefore $O_a(2^{-m})$.
This range of last minima contributes
$O_{d,a}(R^{dk}B_k 2^{-m})=o(A_m)$, since $R/u=d p_m^s$ grows only
polynomially. All omissions also apply to the perfect score and to (2),
whose normalized integrands are bounded by the same event.

## 5. Shape and scale

Apply (4) on $\lambda_k(\Gamma)\le D u$ and put $q=u^k t$.
Eventually $D u<R$. In units of the test radius the lattice is
$t^{1/k}\Lambda$. Conditional on membership the relative hit count
$Y/M$ is the empirical mass of the radius-one ball projected to this
torus. For each of our three statistics let $F_m(t,\Lambda)$ be its
conditional expectation there, including the normalization in (2).
By the preceding estimates the statistic divided by $A_m$ is
$$
 \frac{d\kappa_d}{2\zeta(d)}
 \int_{X_k}\int_0^{(D/\lambda_k(\Lambda))^k}
      t^{d-1} F_m(t,\Lambda)\,dt\,d\mu_k(\Lambda)+o(1).           \tag{6}
$$
These are Borel tests, as seen in basis coordinates by checking
countably many lattice translates and taking finite averages.
The upper endpoint is at most $D^k$ since $\lambda_k(\Lambda)\ge1$.

Couple the normalized input coordinates for all $m$ by a single sequence.
Equation (5) and summability give almost sure convergence to zero at
all nonzero frequencies simultaneously. Trigonometric approximation
then gives weak convergence to torus Haar probability. The projected ball has
null boundary, hence $Y/M\to G_\Lambda(t^{-1/k})$ almost surely for
each $t>0$ and $\Lambda$. A level equal to $a<1$ occurs for at most one
$t$ by strict increase of the CDF up to the covering radius. Therefore
the first indicator converges off a null set to the indicator of
$t<R_a(\Lambda)^{-k}$. If the limiting fraction equals one, closedness
gives full coverage and $Y=M$ exactly. If it is smaller than one the
perfect-score indicator eventually vanishes and
$(Y)_r/(M)_r\le(Y/M)^r\to0$. Thus both other integrands tend to the
indicator of $t\le R_1(\Lambda)^{-k}$.

For $t^{1/k}\lambda_k(\Lambda)>D$, the height argument already bounds
the covered fraction by $a/2$. So none of these limiting tests loses
mass to the upper endpoint in (6). Bounded convergence followed by
integration of $t^{d-1}$ proves (1) and (2).

**Conditional shape and scale.** On $Y>aM$, with conditional probability
tending to one, (3) gives a hyperplane. Take the isometry class of
$\Lambda=q^{-1/k}(L\cap V)$ with $q$ its original covolume, and put
$U=(q/u^k)^d R_a(\Lambda)^{dk}$. Assign arbitrary values on the
exceptional event. The joint law converges to the product of the shape
law proportional to $R_a(\Lambda)^{-dk}\,d\mu_k(\Lambda)$, pushed to
isometry classes, and uniform measure on $[0,1]$. Indeed the bounded
convergence in (6) holds in $L^1$ for the conditional probabilities.
The change $U=t^d R_a(\Lambda)^{dk}$ sends the limiting scale density
to $R_a(\Lambda)^{-dk}\,dU/d$ on that interval. The same proof uses
$R_1$ when conditioning on a perfect score or weighting as in (2).

## 6. A decreasing fraction

**Theorem.** Keep $d$ and $x$ fixed as above. Let $0<a=a_m<1$ tend
to zero, and assume that eventually
$$
              R=d u p_m^s<1,\qquad s=\lceil\log_2(1/a)\rceil.     \tag{7}
$$
In particular it suffices that $s\log p_m\le c m$ for any fixed
$c<(\log 2)/d$. Then
$$
 \Pr(Y>aM)\sim\frac{\kappa_d\kappa_k^d}{2\zeta(d)}A_m a^{-d}.     \tag{8}
$$
Conditional on this event, the probability of a hyperplane in (3)
tends to one. Its unit-covolume shape and
$(a q/(\kappa_k u^k))^d$ jointly tend to Haar shape and an independent
uniform variable on $[0,1]$. Also (2) continues to hold for every
sequence $r\to\infty$ with $r\le M$.

The [wider threshold range](poisson-moving-threshold.md) uses a separate
geometric reduction. The analytic argument below applies whenever
$\log(1/a)=o(m)$ and a radius $D u<R<1$ singles out a hyperplane
containing every input in its subtorus on $Y>aM$, apart from events
of probability $o(A_m)$. Here $D=4c_k/a$. More precisely, use (3) with
this radius and require dimension $k$ and membership up to that error.
For the lower bound all hyperplanes with $\lambda_k(\Gamma)\le D u$
occur in (6), since the determinant bound forces their span to equal
the space in (3).

**Proof.** Condition (7) gives $\log(1/a)=O(m/\log m)$ since
$\log p_m\ge\log m$. In particular $D=4c_k/a=\exp(o(m))$ and
$D u<R$ eventually. The subcube lemma and the lower-rank estimate
are unchanged. We replace two convergence arguments in Sections 4–5
by a uniform bound for the empirical law on the coordinate torus.

### Uniform approximation

For any fixed $J>0$, outside an event of probability at most $e^{-Jm}$,
$$
 \left|\int f\,d\nu_m-\int f\,dz\right|\le a^2                    \tag{9}
$$
simultaneously for all functions $0\le f\le1$ with Lipschitz constant
at most $C_k a^{-2}$ for any prescribed constant $C_k$. Here $dz$ is
normalized volume on $\mathbb R^k/\mathbb Z^k$ and the coordinate
inputs have the conditional law of Section 4.

Indeed take $N=\lceil a^{-6}\rceil$. For a fixed positive integer $l$
and $0<\|\xi\|_\infty<N$, at primes $p_i>2l$ not dividing all
coordinates of $\xi$ the $2l$-th moment of the cosine factor in (5) is
$$
 \frac{p_i^k\rho_l-1}{p_i^k-1}\le\rho_l,\qquad
                 \rho_l=4^{-l}\binom{2l}l.
$$
This follows by expanding the power into characters. Only its constant
coefficient survives the full residue sum, from which the zero vector
is removed. At most $2l+\log_2 N=o(m)$ primes are exceptional.
Thus $\mathbb E|\widehat\nu_m(\xi)|^{2l}\le\rho_l^{m-o(m)}$ uniformly.
Since $\rho_l=\prod_{j=1}^l(1-1/(2j))\to0$, choose $l$ fixed with
$-\log\rho_l>J+1$. Markov's inequality and a union bound over at most
$(2N)^k$ frequencies show that, except with probability at most $e^{-Jm}$,
all of these coefficients are bounded by $a^2/(2(2N)^k)$.
The number of frequencies and the reciprocal threshold are both
$\exp(o(m))$.

Convolve $f$ with the product of the one-dimensional Fejér kernels
$N^{-1}(\sin(\pi N z)/\sin(\pi z))^2$. Each has integral one and
is bounded by $\min(N,1/(4N z^2))$ on $0<|z|\le1/2$. Its first
absolute moment is $O(\log N/N)$. Hence the uniform approximation
error is $O_k(C_k a^{-2}\log N/N)=o(a^2)$. The mean is preserved,
all Fourier coefficients are at most one in absolute value and the
frequencies have maximum norm below $N$. This proves (9).

### The large and small last minima

Use (9) with $J>k\log 2$. For each hyperplane choose the basis of
Section 4 before sampling its inputs. Uniformly in that choice, the
exceptional probability after imposing membership and averaging the
lattice is at most $B_k e^{-Jm}=o(A_m)$ because
$u^{-dk}=O(2^{km})$. If $\lambda_k(\Gamma)>D u$, majorize the vertical
interval of Section 4 by a function equal to one on $[-a/4,a/4]$,
zero outside $[-3a/8,3a/8]$ and linear on the intervening intervals.
Its integral is $5a/8$ and its Lipschitz constant is $8/a$.
Thus more than fraction $a$ is impossible on the good event.

For the remaining planes use (6) with its moving cutoff. In the
chosen basis the lengths of the scaled basis vectors are $O_k(1/a)$
by Section 4, since their bound $c_k h_k$ has $h_k\le\lambda_k(\Gamma)$
before scaling. The last inequality follows by projecting $k$
independent vectors of lengths at most $\lambda_k(\Gamma)$.
Consequently distance on $t^{1/k}\Lambda$ pulled back to the coordinate
torus is $O_k(1/a)$-Lipschitz. Bound the unit-ball test above and below
by linear ramps in distance across $[1,1+a]$ and $[1-a,1]$,
respectively. These have Lipschitz constants $O_k(a^{-2})$.
On the good event,
$$
 G_\Lambda((1-a)t^{-1/k})-a^2
 \le Y/M\le G_\Lambda((1+a)t^{-1/k})+a^2
 \le\frac{\kappa_k(1+a)^k}{t}+a^2.                                \tag{10}
$$
Only the volume of the unprojected ball is used in the last bound.
In (6) one can discard just those samples violating (10), a test
independent of the basis. Their total contribution before division by
$A_m$ is at most $B_k e^{-Jm}$ as above. Thus the restricted conditional
expectations are still isometry-invariant.

### Scale limit

Put $b=a t$. On the good event $Y>aM$ requires
$b\le \kappa_k(1+a)^k/(1-a)$ by (10). For every fixed $\Lambda$ and
$0<b<\kappa_k$, the cutoff
$(b/a)^{1/k}\lambda_k(\Lambda)\le D$ holds eventually. For $k=1$ use
$\lambda_1(\mathbb Z)=1$ and $b<2$. The scaled shortest length tends to
infinity, so the inner ball in (10) projects injectively and its mass is
$\kappa_k(1-a)^k a/b$. The lower bound exceeds $a$ eventually.
For $b>\kappa_k$ the upper bound rules out the event eventually.
Thus after extending by zero outside the cutoff and ignoring the
exceptional samples, the integrands for the probability in (6) tend to
$\mathbf1_{\{0<b<\kappa_k\}}$ off its endpoint. The change of variables
gives $t^{d-1}dt=a^{-d} b^{d-1}db$. Bounded convergence on a fixed
bounded $b$-interval proves (8) and the product law after normalizing
and setting $U=(b/\kappa_k)^d$.

For (2) retain $t$ as variable. Wherever the weighted statistic can
be nonzero on the good event we have $t=O_k(1/a)$, so (10) implies
$Y/M\le C'_k/t$. For all sufficiently large $m$, $r\ge d+1$ and hence
the normalized statistic is bounded by
$\min(1,C'_k/t)^{d+1}$, integrable against $t^{d-1}dt$.
For fixed $t,\Lambda$ the cutoff eventually holds. The pointwise
perfect-score argument of Section 5 applies since $a\to0$ and the
exceptional probability tends to zero. Dominated convergence proves (2).

## 7. Consequences and scope

* For $d=2$, $R_a(\mathbb Z)=a/2$, giving $C_{a,2}=12/(\pi a^2)$.
* For $d=3$ start from (1) with the shape measure
  $(3/\pi)\,dX\,dY_0/Y_0^2$ on the full modular domain. This gives
  $(2/\zeta(3))\int_{\mathcal F}R_a^{-6}\,dX\,dY_0/Y_0^2$ without
  imposing the earlier fixed bound of 20 on the second basis length.
  The [strip calculation](poisson-plane-majority.md#5-evaluating-the-majority-constant)
  then applies throughout $0<a\le\pi/4$ and gives
  $C_{a,3}=[2\pi^4-(9\pi^2+48)a]/[3\zeta(3)a^3]$.
* As $a\downarrow0$ in the limiting constant,
  $C_{a,d}=\frac{\kappa_d}{2\zeta(d)}(\kappa_k/a)^d(1+O_d(a))$.
  Indeed $R_a=(a/\kappa_k)^{1/k}$ unless the shortest vector is
  shorter than twice that radius. For $k\ge2$ the exceptional
  probability is $O_k(a)$ by Siegel's mean formula or
  [Xing, Theorem 2.13](https://arxiv.org/pdf/2212.14373#page=18).
  For $k=1$ use the exact formula above. This argument takes the
  limit in $m$ first.
* For fixed $a$ or for $a_m$ satisfying (7) and tending to zero, if
  $2^{r-1}/(m\log m)\to\lambda\in(0,\infty)$ along a subsequence,
  then $m^{-1}\log\mathbb E[(Y)_r\,;\ Y>aM]\to
  \log\lambda+1-(d-2)\log 2$. Indeed $(M)_r\sim M^r$,
  $\log B_k=-\sum_i\log p_i+O(1)$ for $k\ge2$ and the error is
  $O(\log m)$ for $k=1$. The prime number theorem gives the mean of
  $\log p_i$ as $\log m+\log\log m-1+o(1)$. Thus $\lambda>2^{d-2}/e$
  suffices for exponential growth of the full moment. A competing
  contribution from smaller fractions could cause growth earlier.

The geometric order of the cusp probability already appears in
[Xing, Theorem 2.13](https://arxiv.org/pdf/2212.14373#page=18).
The function $G_\Lambda$ is the Voronoi spherical CDF studied by
[Ordentlich, Theorem II.3](https://arxiv.org/pdf/2506.19791#page=5),
which bounds its mean at a fixed radius. Equation (1)
integrates a negative power of its inverse at a fixed fraction.

The inputs to this proof are the marked-lattice integration formula,
the prime number theorem and elementary geometry and Fourier analysis.
The proof does not assume a uniform approximation for growing moments
of arbitrary affine lattice counts. It is a paper proof, with the
[majority verification scope](poisson-plane-majority.md#verification-scope)
describing the earlier partial Lean coverage in dimension three.
