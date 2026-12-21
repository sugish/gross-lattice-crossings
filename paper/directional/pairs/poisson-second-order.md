# A second-order obstruction from partially horizontal inputs

We sharpen the [whole-surface obstruction](poisson-multiscale.md#9-all-labels-in-one-window)
to a growing range of Poisson factorial moments. A cluster of hits
can come from *any* subset of the inputs lying on the shortest
circle. The sum over these subsets changes the constant in the
divergence criterion. This gives a sufficient condition for
divergence. The [matching strict criterion](poisson-threshold.md#1-statement)
is complemented by [two subsequences at the critical ratio](poisson-threshold.md#9-the-limiting-ratio-alone-does-not-determine-the-answer).

## 1. Statement

Take $N_i$ to be the $i$th odd prime for $1\le i\le m$,
$k=\prod_i N_i$, $M=2^{m-1}$. Use the area-one Haar shape and the
[independent exact-order inputs](poisson-multiscale.md#1-result).
The common shift $t$ of order dividing two may depend on the shape
and is conditionally independent of the inputs. Let $Y$ count
labels with $Z_\sigma\le1$, modulo simultaneous reversal of all
signs. Write $(Y)_r$ for the falling factorial. Put
$$
 f(d)=(1+d)\log(1+d)-d\log d,\qquad
 \theta(d)=d\log(1+1/d),\qquad d>0 .
$$

**Proposition.** Suppose $r=r_m$ is a positive integer with
$r=O(\log m)$ and $2^{r-1}\ge d\,m\log m$ for some fixed $d>0$.
Then
$$
 \liminf_{m\to\infty}\frac1m\log\mathbb E(Y)_r
       \ \ge\ f(d)-\log 2 .                                  \tag{1}
$$
It suffices that the hypotheses hold eventually along the
sequence in question. The same bound holds for the moving Gross
populations in §4 under the level condition there.

In particular let $d_*$ be the unique solution of $f(d_*)=\log 2$
and $c_*=\log(2d_*)$. The function $f$ increases from zero to
infinity since $f(d)=\int_0^1\log(1+d/x)\,dx$ and
$f'(d)=\log(1+1/d)$. For
$$
 r_m=\left\lceil
       \frac{\log m+\log\log m+c}{\log 2}
     \right\rceil
$$
we have $\mathbb E(Y)_{r_m}\to\infty$ for every fixed $c>c_*$,
by taking $d=e^c/2$. One can check $0.29381<d_*<0.29382$
without logarithms. For $d=a/b$ with positive integers $a,b$,
$f(d)>\log2$ is equivalent to $(a+b)^{a+b}>2^b a^a b^b$.
Use $b=100000$ and $a=29381,29382$ respectively. This gives
$-0.532<c_*<-0.531$ by the alternating exponential series.
For instance $d=3/10$ works since
$$
 13^{13}>2^{10}3^3\,10^{10}.
$$
This already allows $c=\log(3/5)$. For comparison, if $t=0$,
the event that all inputs are horizontal on the cusp region
of §2 contributes a constant times
$(M)_r M^{-1}\prod_i(N_i+1)^{-1}$. By the prime estimate in §3
this gives the lower exponent $1+\log d$ at the same lower bound
on $2^{r-1}$. It is positive only for $c>\log 2-1$ when $d=e^c/2$.
At $d=3/10$ it is still negative, while (1) gives a positive bound.

The integer rounding can also force an unbounded subsequence.
For $c>c_*-\log 2$ the limsup of the moments is infinite in the
Haar model. Indeed the expression inside the ceiling is increasing
to infinity in steps tending to zero. Along its first strict
crossings of successive integers, $2^{r_m-1}/(m\log m)\to e^c$.
Apply (1) on this subsequence with $d_*<d<e^c$.

## 2. A cluster counted inside the target disk

Let $u=(\pi M)^{-1/2}$. Restrict the shortest length $s$ to
$u/4\le s\le u/2$, a region of Haar probability $\asymp M^{-1}$
by the cusp area formula $\Pr(s\le y)=3y^2/\pi$ for $0<y\le1$.
In a reduced basis $(s,0),(\alpha s,1/s)$ the shortest circle
consists of points with second basis coordinate zero modulo one.
Let $S$ be the random set of input indices on this circle. Given
the shape, its membership indicators are independent with
$$
 \Pr(i\in S)=\frac{N_i-1}{N_i^2-1}=\frac1{N_i+1}.
$$

Fix $0<\theta_-<\theta(d)<\theta_+<1$ and restrict to
$\theta_-m\le |S|\le\theta_+m$. For each label let $v$ be the
second basis coordinate of its shifted sum, reduced modulo one.
Write $Y_0$ for the number of labels with $\|v\|_{\mathbb R/\mathbb Z}
\le us/2$. Each such point has a lift with vertical component of
size at most $u/2$. Subtracting a multiple of the shortest vector
makes the horizontal component at most $s/2\le u/4$. Thus all
these points have distance at most $\sqrt5\,u/4$ and $Y_0\le Y$.

Changing any subset of signs in $S$ preserves this vertical test.
The action on labels is free since at least one sign outside $S$
is unchanged. The vertical test respects global reversal since
$2t=0$. Consequently $Y_0$ is a multiple of $2^{|S|}$. The full
disk count $Y$ need not have this property. Put $w=d\,m\log m$.
Whenever $Y_0>0$,
$$
 (Y)_r\ge (Y_0)_r
 \ge Y_0\,2^{(r-1)|S|}(1-r/2^{|S|})^{r-1}
 \ge \tfrac12 Y_0\,w^{|S|}                                   \tag{2}
$$
for all large $m$, uniformly on the restricted range. The final
bound also holds for $Y_0=0$.

Given the shape, shift and $S$, the second coordinates outside $S$
are independent uniform nonzero residues divided by their primes.
For each fixed label their signed sum is uniform on the reduced
residues of denominator $D=\prod_{i\notin S}N_i$, before adding the
shift. By inclusion and exclusion the probability of the vertical
test is
$$
 us+O(2^m/\varphi(D))\gg M^{-1}.
$$
This is uniform in the translated arc because
$\varphi(D)\ge(m-|S|)!$ and $m-|S|\ge(1-\theta_+)m$. Thus
$\mathbb E(Y_0\mid S,\text{shape},t)\gg1$. No independence of
the labels is required.

## 3. Summing the subsets

Write $B$ for the restriction on $|S|$. The weighted probabilities
have the elementary product formula
$$
 \mathbb E[1_B w^{|S|}]
 =\left(\prod_{i=1}^m\frac{N_i+w}{N_i+1}\right)
       \Pr_w(B),                                               \tag{3}
$$
where $\Pr_w$ uses independent indicators with probabilities
$w/(N_i+w)$. This identity holds conditionally on any shape.

Use the prime number theorem in the form $N_i\sim i\log i$
([Axler, (1.1)](https://arxiv.org/pdf/1706.03651#page=1),
with the first prime omitted). It gives
$N_i/(m\log m)=i/m+o(1)$ uniformly over $1\le i\le m$ by
monotonicity near zero and uniformity for $i\ge\varepsilon m$.
Hence under $\Pr_w$ the mean of $|S|/m$ tends to
$\int_0^1d/(x+d)\,dx=\theta(d)$ and its variance is at most
$1/(4m)$. In particular $\Pr_w(B)\to1$.

For the logarithm of the product in (3), subtract $\log(m\log m)$
in the numerator and denominator of each logarithmic difference.
The numerator average tends to $\int_0^1\log(x+d)\,dx$.
The denominator average tends to $-1$. Indeed
$\log(N_i+1)=\log i+\log\log i+o(1)$ for $i\ge2$ as $i\to\infty$.
The mean of $\log i-\log m$ tends to $-1$ by Stirling's formula.
The mean of $\log\log i-\log\log m$ over $2\le i\le m$ tends
to zero by splitting at $m/\log m$. Thus the product is
$\exp((f(d)+o(1))m)$.

Let $F$ be $1_B Y_0 w^{|S|}$ on the indicated shape region
and zero elsewhere. By §2 and (3),
$$
 \mathbb E F\gg M^{-1}\exp((f(d)+o(1))m).
$$
Now (2) proves (1).

## 4. Transfer to the moving Gross populations

Use the [support-independent moving-level estimate](poisson-level.md#1-result-and-external-input)
and the population conventions there. Take $g=1$ or the available
$g=4$ row and assume, with the exponents of that estimate,
$$
 k\le p^\eta,\qquad 0<\eta<1/3,\qquad
                  \eta(A+\theta(d))<\delta .                  \tag{4}
$$
For divergence with $c>c_*$ it suffices to impose (4) with
$\theta(d_*)$, by choosing $d$ just above $d_*$ with $2d<e^c$.
The transfer uses the same external input as the moving-level
estimate.

Choose $\theta_+>\theta(d)$ sufficiently close that
$\eta(A+\theta_+)<\delta$. On the conditioned Haar space the origin
is a uniform point of order $2k$ or $k$ respectively. The possible
extra component of order two is precisely an independent common
shift. The set $S$ uses just the odd components. Both $S$ and $Y_0$
are invariant under relabeling by the sign group. The shortest
circle is unique on the support and the vertical test is independent
of the choice of reduced basis there. Hence $F$ descends to the
marked space at level $K(4k)$.

Extend $F$ by zero off the square condition $E_g$ and smooth
by the real kernel of the population comparison at fixed radius
$0<\epsilon<1/10$. This yields a compactly supported
test of derivative cost
$$
 O_\epsilon(M w^{\theta_+m})=k^{\theta_++o(1)}
$$
since $\log k\sim m\log m$. Its entire support is retained, as
the height is $O(M)$ and $k^3 M^2=o(p)$. Every counted point
in a translated configuration has distance at most $\sqrt5\,u/4$
there, and therefore distance at most
$e^\epsilon\sqrt5\,u/4<u$ before translation. Thus the original
$Y$ is at least the translated $Y_0$ whenever the translated
test is positive. Apply (2) with these two counts and average
over the kernel to bound the original $(Y)_r$ below by half
the smoothed test.

The smoothed Haar integral equals the unsmoothed one. The square
conditioning factor is $c_g=O(M)=k^{o(1)}$. By (4) the resulting
comparison error is
$k^{A+\theta_+-\delta/\eta+o(1)}$, exponentially smaller than
$\mathbb E F$ on the scale $m$. Conditioning further on retention
can only increase the expectation of the nonnegative smoothed
test. This proves (1) in the stated arithmetic range.
