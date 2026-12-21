# The factorial moment in the critical window

## 1. Result

Use the [whole-surface model](poisson-threshold.md#1-statement).
On a Haar random area-one two-dimensional lattice take independent
uniform torus points of exact orders $N_i\ge3$, pairwise coprime.
Take all signed sums modulo global reversal, translated by a common
point of order dividing two. Conditional on the shape the translation
is independent of the inputs. There are $M=2^{m-1}$ labels. Let
$Y_x$ count the labels whose squared distance to zero, multiplied
by $\pi M$, is at most $x$. Write $(Y_x)_r$ for the falling factorial.

Let $m\to\infty$ and let **integer** orders $r$ satisfy
$$
 w=2^{r-1},\qquad
 \frac{w}{m\log m}\to d_*,\qquad
 (1+d_*)\log(1+d_*)-d_*\log d_*=\log 2.
$$
Put $n_i=N_i/\gcd(2,N_i)$ and
$$
 \psi(n)=n\prod_{p\mid n}(1+1/p),\qquad
 \alpha_i=\frac1{\psi(n_i)},\qquad
 P=\prod_{i=1}^m(1+(w-1)\alpha_i),\quad T=P/M,\quad
 C_r=\frac{6}{\pi^2}\frac{r}{r-3}.
$$
Here and below the product in $\psi$ runs over distinct primes.

**Theorem.** For some $c>0$, uniformly in the orders, shift laws
and $1/2\le x\le2$, for all sufficiently large pairs in this regime,
$$
 \boxed{\displaystyle
 \mathbb E(Y_x)_r=x^r+C_r x^2 T+O(e^{-cm}).}                  \tag{1}
$$
In particular the unit-window moment tends to $1+6\tau/\pi^2$
if and only if $T\to\tau$ for $0\le\tau<\infty$, and tends to
infinity if and only if $T\to\infty$. The error is absolute, so
when $T$ is exponentially small (1) need not resolve the excess
relative to its size. The result concerns growing moments. It is
compatible with a Poisson weak limit for the count.

The previous [finite prime sum](poisson-inner-window.md#1-uniform-upper-estimate)
$S$ controls an envelope. Indeed
[the sharp product bound](poisson-fiber-inputs.md#3-largest-product)
gives $T\le 2e^S\prod_{i\le m}p_i/(p_i+1)=\exp(o(m))$ as an upper
bound, since $p_i$ is the $i$th prime including two and $S=o(m)$.
Thus **bounded $S$ gives convergence to one uniformly** at $x=1$.
The full [center and rounding calculation](poisson-fiber-score.md)
and [attainable limits](poisson-fiber-range.md) explain where the
nonzero excess occurs.

## 2. Reduction to a single vertical fiber

Set $u=\sqrt{x/(\pi M)}$. In a reduced basis $(s,0),(\beta s,1/s)$
a fiber consists of labels with equal vertical coordinate up to sign
in basis coordinates modulo one. Let $z=s/u$.
We use the following estimates from the preceding arguments.

* On $s\ge M^{-1/8}$ the [ordinary-shape estimate](poisson-inner-window.md#2-shape-and-frequency-bookkeeping)
  gives $x^r+O(e^{-cm})$ after integration. The omitted reference
  mass is $O(M^{-1/4}2^r)$.
* On $s<M^{-1/8}$, for any fixed sufficiently small $\epsilon>0$,
  [the normal direction estimate](poisson-normal.md) bounds the
  contribution of tuples meeting different fibers, or with
  $z>e^{\epsilon m}$, by $O(e^{-c_\epsilon m})$.

It remains to count tuples in a **single** fiber with
$0<z\le Z=e^{\epsilon m}$. We take $\epsilon$ small enough that
$u Z<M^{-1/8}$. In this range the density of $s$ is $6s/\pi$
by Haar measure on the modular domain. All estimates below are
uniform in the shear $\beta$ and the shift.

Write $(a_i,b_i)$ for the two basis coordinates of input $i$.
By the [free-sign lemma](poisson-fiber-inputs.md#1-free-signs),
$J=\{i:2b_i=0\bmod1\}$ has independent inclusion probabilities
$\alpha_i$, so $\mathbb E w^{|J|}=P$. For $j=|J|<m$ there are
$M/2^j$ fibers, each consisting of $2^j$ choices of the free signs
on $J$, with one representative of each external sign row up to
overall reversal. We can fix these representatives using $J$ alone.
With $j=m$ there is a single fiber of size $M$. In every case
the number of ordered tuples from a single fiber, summed over all
fibers and allowing repeats, is at most $M w^j$.

## 3. The two tails of the free-sign count

We need exponential bounds on the **unnormalized** truncated sums.
For some fixed $\delta,c_0>0$,
$$
 \mathbb E[w^j\,;\ j<\delta m]\le M e^{-c_0m},\qquad
 \mathbb E[w^j\,;\ m-j<\delta m]\le e^{-c_0m}.                \tag{2}
$$
For $0<v<1$ fixed bound these sums by $v^{-\delta m}$ times,
respectively,
$$
 \prod_i(1-\alpha_i+v w\alpha_i)\le\prod_i(1+v w/p_i),
 \qquad
 \prod_i(v(1-\alpha_i)+w\alpha_i)\le\prod_i(v+w/p_i),
$$
using $\alpha_i\le1/(p_i+1)$ after reordering. The limits of the
logarithms of the majorant products divided by $m$ are
$f(vd_*)$ and $\log v+f(d_*/v)$, by the
[prime sum calculation](poisson-second-order.md#3-summing-the-subsets),
where $f(d)=(1+d)\log(1+d)-d\log d$. As $v\downarrow0$ these tend
to $0$ and $1+\log d_*<0$. Choose $v$ first and then $\delta$.
This proves (2). The stronger bound at the second end pays for
discarding the vertical condition altogether.

In fact, for $m-j\ge\delta m$, each fiber has probability at most
$2us+O(e^{-\Omega_\delta(m\log m)})$ of passing the vertical test
by [the conditional arc estimates](poisson-fiber-inputs.md#2-conditional-arc-estimates).
Here we condition on the set $J$ and the $b_i$ on $J$, leaving
the other vertical coordinates random. Integrating the bound
$M w^j$ times this probability on $s\le uZ$ costs
$O(Z^3 w^j/M)$ plus a superexponentially small error after
averaging, since $P\le M\exp(o(m))$. With $m-j<\delta m$ use
only the mass $O(Z^2/M)$ of this region, at cost $O(Z^2 w^j)$.
By (2) the two ends contribute exponentially little for sufficiently
small $\epsilon$. This includes the exceptional fiber $j=m$.

## 4. Horizontal concentration inside a fiber

Suppose $j,m-j\ge\delta m$. Fix the $b_i$ on $J$ and the full inputs
outside $J$, and fix one of the external sign rows. All its $2^j$
points have the same second basis coordinate modulo one. Write $v$
for its centered representative, including the shift. The vertical
test is $|v|\le us$. When it passes set $y=v/(us)$. The horizontal
test on the signed sum of the $a_i$ on $J$ is membership in a
translated circle arc of length
$$
 \ell(z,y)=\min(1,2\sqrt{1-y^2}/z).
$$
Indeed the vertical component is $v/s$ and the normalized horizontal
coordinate is translated by $\beta v$ as well as by the common shift
and the external horizontal sum. These translations are fixed under
the conditioning.

Let $X$ be the fraction of the $2^j$ sign choices that pass this
horizontal test. With expectation over the internal horizontal
coordinates, uniformly in the arc, for some $c_1=c_1(\delta)>0$,
$$
 \mathbb E X=\ell+O(e^{-c_1m}),\qquad
 \mathbb E X^2=\ell^2+O(e^{-c_1m}).                            \tag{3}
$$
For the first equality average the horizontal estimate in
[the arc lemma](poisson-fiber-inputs.md#2-conditional-arc-estimates)
over a uniform sign row. For the second take two independent
uniform sign rows. Except with probability $O(e^{-c_1m})$, they
agree on at least $j/4$ indices and disagree on at least $j/4$
by a binomial tail bound. For such fixed rows the two sums are
$U+V,U-V$, where $U,V$ are the independent sums on the agreement
and disagreement sets using the first row's signs. Replace each by
Haar measure on the circle in turn. With the other variable fixed,
the test is an intersection of two translated or reflected arcs,
so its discrepancy is bounded by twice the arc error. On the
continuous torus the map $(U,V)\mapsto(U+V,U-V)$ is a surjective
homomorphism, hence preserves Haar probability. This gives (3),
including arcs of length zero or one.

Consequently $\mathbb E|X-\ell|\ll e^{-c_1m/2}$. Writing $D=2^j$,
the fraction of all ordered choices with replacement which pass and
use distinct labels is $(DX)_r/D^r$. Its difference from $X^r$ is
at most $\binom r2/D$ by the collision bound. Since
$|X^r-\ell^r|\le r|X-\ell|$, the conditional expectation of this
fraction is $\ell^r+O(e^{-c_2m})$ for some $c_2>0$. This estimate
is absolute and applies even to very short arcs.

Now restore the external inputs. The vertical coordinate has arc
discrepancy $e^{-\Omega_\delta(m\log m)}$ by the other half of the
arc lemma. The superlevel sets of
$1_{|v|\le us}\ell(z,v/(us))^r$ are arcs, so integration of those
level sets gives the conditional expected fraction, given $J$, as
$$
 us\int_{-1}^1\ell(z,y)^r\,dy
 +O(us e^{-c_2m}+e^{-\Omega_\delta(m\log m)}).                 \tag{4}
$$
The factor $us$ multiplying the first error is essential. The
horizontal estimate was used only when the vertical test passed.
We needed no independence between different fibers.

## 5. Integration

Multiply (4) by $M w^j$ and integrate against $6s\,ds/\pi$. The
coefficient after $s=uz$ is $6M u^4/\pi=6x^2/(\pi^3 M)$.
Since $P/M\le\exp(o(m))$, the first error costs at most
$\exp((3\epsilon-c_2)m+o(m))$. The other error is still
superexponentially small. Choose $\epsilon>0$ so small that this
and the two end estimates of §3 save a fixed exponential.
The integral of the main term stays bounded as $r$ grows, as we
now compute. Thus by (2) we can extend the main term to all $J$,
replacing the truncated weight by $P$.

For $h=2\sqrt{1-y^2}$, $r>3$,
$$
 \int_0^\infty z^2 \min(1,h/z)^r\,dz
  =h^3\left(\frac13+\frac1{r-3}\right),\qquad
 \int_{-1}^1 h^3\,dy=3\pi .
$$
The first identity splits at $h$, and the second follows by setting
$y=\sin t$. The tail omitted beyond $Z$ costs at most
$2^{r+1}Z^{3-r}/(r-3)$ after integration in $y$. The double integral
therefore gives $\pi r/(r-3)$ up to exponentially small error.
The answer from this region is $C_r x^2 T$. Adding the ordinary
term proves (1).

The contribution from the fully covered horizontal sections is
$6x^2T/\pi^2+O(e^{-cm})$. Keeping the partially covered sections matters for
an absolute error estimate when $T$ grows.

## 6. Moving Gross planes

Apply the [sampling convention](poisson-planes.md#1-sample-and-result)
to either available content with $m=\omega(k)\to\infty$.
For odd prime powers exactly dividing $k$, use those prime powers
as the input orders. When $2^a$ exactly divides $k$ with $a\ge1$,
include the order $2^{a+1}$ in content one. For odd $k$ in content
one the extra component is the common two-torsion shift. Thus
$n_i$ are precisely the prime powers exactly dividing $k$.
The formula holds in the iterated limit by the fixed-level model.
In particular the two maximizing lists of input orders correspond
to the first $m$ primes in $k$, or the first $m$ **odd** primes
when restricting to odd $k$.

For simultaneous limits we use [estimate (1) of the level argument](poisson-level.md#1-result-and-external-input),
which invokes Venkatesh's Theorem 7.1 as stated. The original
source omits its proof. Assume $k\le p^\eta$, $\eta<1/3$,
$\eta(A+1)<\delta$ in the notation of that estimate. In particular
$k=p^{o(1)}$ suffices. The exponents here concern the transfer
only. They do not enter the proof for Haar shapes.

For the unit test, smooth at radius $\tau=M^{-1}$ as in
[the factorial comparison](poisson-critical.md#8-gross-populations)
and use the two Haar thresholds $x=e^{\pm2\tau}$. Since
$M^r\le k^{1+o(1)}$ by $k\ge m!$ and $r\log 2\sim\log m$,
the level error at derivative order $j_0$ is
$$
 O(c_g p^{-\delta}k^A M^r\tau^{-j_0})
   \le k^{A+1-\delta/\eta+o(1)}.
$$
Here $c_g=O(M)$ and $M=k^{o(1)}$. On the upper side take the
height cutoff to infinity using the support-independent estimate.
On the lower side truncate at height $s^{-2}\le M^4$, whose
smoothed support is retained by $\eta<1/3$. The omitted Haar
integral is exponentially small: at $s<M^{-2}$, (III) and (IV)
of [the inner estimate](poisson-inner-window.md#2-shape-and-frequency-bookkeeping)
bound the conditional sum by $\exp((\log2+o(1))m)$ and the
shape mass is $O(M^{-4})$. Renormalizing the retained mass
$1+O(M^{-4}+c_g p^{-\delta}k^A)$ preserves the error. In (1)
the change from $x=1$ is $O((r+T)/M)$, exponentially small.
This proves the same expansion for the arithmetic unit window.
For another fixed positive threshold the identical proof uses a
slightly larger compact interval of positive $x$ throughout.

## 7. The shape seen by a tuple of hits

There is also a probability law for the part of the shape space
responsible for the excess. Take $x=1$ and bias the original
experiment by the number $(Y_1)_r$ of ordered tuples of distinct
hits. Thus an event $B$ has probability
$\mathbb E[(Y_1)_r\,;B]/\mathbb E(Y_1)_r$ under this law.
Conditioning just on the existence of a tuple would give a different
weight. View $z=s/u$ in the one-point compactification $[0,\infty]$.

**Corollary.** If $T\to\tau\in[0,\infty]$, set $A=6/\pi^2$ and
$\lambda=A\tau/(1+A\tau)$, with $\lambda=1$ for $\tau=\infty$.
Then under the biased law,
$$
 z\ \Longrightarrow\
 (1-\lambda)\delta_\infty+
 \lambda\,\frac{2}{\pi}z^2\sqrt{1-z^2/4}\,1_{[0,2]}(z)\,dz.      \tag{5}
$$
In particular the continuous part has no atom at the last possible
fully covered section $z=2$.

**Proof.** For $0\le a\le Z$ insert $1_{s\le au}$ in §§2–5.
All error estimates were absolute and the ordinary region contributes
nothing. The unnormalized restricted moment is
$$
 A T K_r(a)+O(e^{-cm}),\qquad
 K_r(a)=\frac1\pi\int_0^a z^2
              \int_{-1}^1\ell(z,y)^r\,dy\,dz .
$$
The contribution of $\ell=1$ to $K_r(a)$ is exactly
$$
 F(a)=\frac2\pi\int_0^{\min(a,2)}z^2\sqrt{1-z^2/4}\,dz.
$$
Section 5 gives $F(2)=1$ and $0\le K_r(a)-F(a)\le3/(r-3)$.
Dividing by (1), the biased distribution function differs from
$AT F(a)/(1+AT)$ by $O(1/r+e^{-cm})$ uniformly on this range,
even if $T$ grows. This proves convergence at every finite $a$.
The balance of the mass goes to infinity. For the simultaneous
Gross limit in §6, shortest lengths change by factors in
$[e^{-\tau_s},e^{\tau_s}]$ under smoothing at radius $\tau_s=1/M$.
The two bounds use $x=e^{\pm2\tau_s}$ and $s\le a\sqrt{x/(\pi M)}$
with the same $a$. The restricted main term acquires just the factor
$x^2$ and the argument of §6 applies.

## 8. Checks and scope

The [integer replay](check_poisson_fiber.py) compares the finite
products and enumerates small exact-order input sets, including the
case when all signs preserve the vertical coordinate. A second
[normal-direction replay](check_poisson_normal.py) checks the
annihilator and the divisibility bound on small inputs.
The [research guide](research-guide.md) records the scope of the
Lean proofs. The estimates on the exceptional matrices, the Haar
argument and the transfer above are paper proofs.
