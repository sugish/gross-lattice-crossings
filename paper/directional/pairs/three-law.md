# A change of mechanism in dimension three

## 1. The threshold

Let $\Lambda$ be a Haar random unimodular lattice in dimension three.
Given it, take independent uniform points of exact orders $p_i$ on
$\mathbb R^3/\Lambda$, for the first $m$ odd primes. There is no shift.
Form all signed sums, identifying each label with its negative.
Write $M=2^{m-1}$, $\kappa_3=4\pi/3$, $\kappa_3 u^3=x/M$, and let $Y$
count the labels within distance $u$ of zero. The statistic is
$F_{m,r}(x)=\mathbb E[(Y)_r]$, counting **ordered distinct** labels.
We use natural logarithms. The following results are uniform for $x$
in compact subintervals of $(0,\infty)$.

**Theorem.** Along any sequence of positive integers $(m,r)$ with
$m\to\infty$ and
$$
       \lambda_m=\frac{2^{r-1}}{m\log m}\longrightarrow\lambda
                     \in(0,\infty)
$$
one has
$$
 \lim_{m\to\infty}\frac{\log F_{m,r}(x)}m
              =\max\{0,\log\lambda+1-\log 2\}.                 \tag{1}
$$
For $\lambda<2/e$ there is $c>0$ such that
$$
                  F_{m,r}(x)=x^r+O(e^{-cm}).                  \tag{2}
$$
In particular, in a window of unit rescaled volume the factorial
moment tends to one below $2/e$ and grows exponentially above it.
At equality (1) gives exponential rate zero. The
[finer estimate](three-window.md) treats the competition there.
Integer rounding matters. A positive finite limit of $\lambda_m$
requires a subsequence, since for consecutive $m$ it would force
$r(m+1)-r(m)=0$ eventually.

In the [planar comparison](poisson-threshold.md) the partial alignment
term already forces divergence before perfect scores do. In three
dimensions the cost of the short dual vector is $M^{-2+o(1)}$.
At $\lambda=2/e$ the partial-alignment exponent
$f(\lambda)-2\log2$ is still strictly negative, where
$f(z)=(1+z)\log(1+z)-z\log z$. The proof has to bound *all*
intermediate configurations as well as these two examples.

The [arithmetic comparison](three-transfer.md) uses actual normalized
Gross shapes with independently sampled torsion inputs. This is a
different statistical experiment from extracting marked planes from
the arithmetic data.

## 2. The contribution outside the deepest cusp

Use the [fixed-shape notation](three-threshold.md#2-reduction-to-a-scalar-count)
$K_i,U,H,\mathcal L_m,\lambda_i(m),k,j,X$. In particular $K_i\le M$,
$U=\prod K_i\gg M$, and $H=\max K_i$ is dyadic. Fix $0<\eta<1/8$.
We prove the following statement for every fixed limiting $\lambda$,
including those above the threshold:
$$
 \mathbb E[(Y)_r\mathbf1_{H\le M^{1-\eta}}]
                    =x^r+O_\eta(e^{-c_\eta m}) .               \tag{3}
$$
Constants may also depend on the limiting ratio and the compact range
of $x$. The complement has probability $O(M^{-2+3\eta})$ by the
shortest dual vector bound. In applications this estimate alone
does not bound its contribution to the moment.

For a fixed sign matrix and $H\le M^{1-\eta}$, the probability of
its hits is at most
$$
                 e^{O(r)}M^{-j}\exp(-bX),\qquad b=1+\eta/2.     \tag{4}
$$
Indeed, for $1\le y\le H$,
$\prod_i\min(y,K_i)\ge y^{\log U/\log H}\ge y^b$ for large $m$.
Apply this to each small successive minimum in the three scalar
kernel bounds. The remaining $j$ factors save $U^{-j}$. The
inequality applies to arbitrary shapes under the stated cutoff.

### Short relations

Here are details of how the [prefix count](poisson-critical.md#3-prefix-counts-with-few-recorded-positions)
applies. Choose $\alpha=(1+\eta/8)/\log2$ and $\epsilon=\eta/16$.
For large $m$, $r\le\alpha\log m$,
$\alpha(1+\epsilon)\log 2<b$ and
$\alpha(\log2)(1/2+4\epsilon)<1$.
The prefix count in that reference, equations (4)–(9), is entirely
in the $r$-dimensional scalar relation lattice. Its inputs are the
coprime orders, signs, $r\le\alpha\log m$ and
$\log H\le m(\log2)/b$. All hold here. Allowing all signs in
the first column costs at most $2^r$. In that count
$P=e^X$ and the recorded approximation $P_0$ satisfies
$$
 \log P_0\le X\le(1+\epsilon)\log P_0+r .
$$
For each of $\exp(o(m))$ dimension records, the matrix count is
at most
$$
 2^{jm}\exp\{(\alpha(1+\epsilon)\log 2+o(1))\log P_0+o(m)\}.
$$
Thus after (4) its contribution is at most
$\exp(-c\log P_0+o(m))$. There are $O(m)$ dyadic $H$.
For $k\ge1$ the records with $\log P_0\ge m/20$ are negligible
with an exponential saving.

For the others let $W$ be the orthogonal complement of the short
relation span in $\mathbb R^r$. If two coordinate functionals agree
up to sign on $W$, Cramer's rule expresses a nonzero integer
multiple $D(e_h\pm e_l)$ as an integral combination of the $k$
independent successive relations, with
$1\le |D|\le r^{k/2}P$. The corresponding sum or difference of
the two torus points is killed by $D$. It is nonzero since the
two labels are distinct modulo reversal, all orders are odd primes
and the primary components are independent in the direct sum sense.
For two hits this forces
$$
          \lambda_1(\Lambda)\le2u r^{k/2}P.
$$
The probability of such a shape is exponentially small by Siegel's
mean formula, since $3(1+\epsilon)/20<\log2$ and $r\log r=o(m)$.
Use the uniform $\exp(o(m))$ bound just obtained on that set.

If the coordinates are separated up to sign on $W$, use the
[pivot saving](poisson-critical.md#4-tuples-with-a-relation-at-the-target-scale).
At the top threshold the proportion of unmarked steps is at least
$1-\alpha(\log2)/b-o(1)>0$. While the prefix dimension exceeds
$k$ there is an extra factor $1/2$ in the number of choices.
Once it equals $k$, the span is final. Independent rows at this
prefix have maximal minors of modulus at most $r^{k/2}P$.
A dependent coordinate of a sign column either cannot be a sign,
or has at least two nonzero coefficients, except at primes dividing
the pivot minor and the relevant nonzero numerator minors or a
nonzero difference of squares. For one such coordinate use only the pivot minor and two chosen
nonzero numerator minors, or the pivot minor and the nonzero
difference of the two squares in the single-coefficient case.
The product of these exceptional integers is $\exp(O(m))$, so it excludes $o(m)$
distinct primes. With two nonzero coefficients, varying those signs
gives at least three residues among four possibilities, at most
three of which can be signs. The extra factor $3/4$ on top
unmarked steps is incorporated **before** the branch sums, as in
the cited proof following its equation (9). Its error
$O((1+\log m)2^{-\lceil\sqrt{\log m}\rceil})$ per step is $o(1)$.
This saves $e^{-cm}$ over the whole record. This deals with every
$k\ge1$ contribution of distinct labels.

### Regular matrices and primitive inputs

Take $H_*=M^{1/2+4\epsilon}$ and call a tuple regular if
$\mathcal L_m$ has no nonzero vector of sup norm at most $H_*$.
The [one-deletion count](poisson-critical.md#5-a-tuple-test-allowing-one-deleted-column)
is stronger than needed. Its equation (10) bounds the proportion of
irregular tuples among all labels, with repetitions, by
$2^{(-1+\alpha(\log2)(1/2+4\epsilon)+o(1))m}$.
Sign reversal of any row preserves regularity. A regular tuple
has distinct labels.

Discard for this comparison the shapes with
$\lambda_1(\Lambda)<M^{-\epsilon/2}$. Their probability is
$O(M^{-3\epsilon/2})$. On the remaining shapes the dual basis from
the fixed-shape estimate has lengths $O(M^{\epsilon/2})$:
the primal basis dual to it has each length bounded by a constant
times the reciprocal of the corresponding dual length, by the
cross-product formula and the bounded product. Every primal basis
vector has length at least $\lambda_1(\Lambda)$. The primal basis
lengths in turn are $O(M^\epsilon)$ by the same formula. Also
$H\ll M^{1/3+\epsilon}<H_*$, so regular tuples here have $k=0$
and the shapes satisfy the cutoff in (3).

For a regular tuple start with the full prime grids. Given that
the inputs at a subset of primes of product $D\le M^{2\epsilon}$
are zero, every nonconstant joint frequency in the coordinate box
of radius $K=\lfloor M^{1/2+2\epsilon}\rfloor$ still vanishes.
Otherwise multiplying a surviving nonzero scalar row of frequencies
by $D$ gives a forbidden relation of size at most $H_*$.
Smooth each of the $3r$ coordinates as in the
[regular-tuple sieve](poisson-critical.md#6-the-sieve-on-a-regular-tuple),
using the normalized $2n$-th power of a Dirichlet sum of length
$\lfloor K/n\rfloor$, $n=\lceil10r/\epsilon\rceil$.
The smoothed law is uniform on the product torus. The probability
that any coordinate moves by more than $M^{-1/2-\epsilon}$
is at most $M^{-4r}$ for large $m$, by the same sine estimate.
Hence the perturbation in physical distance is $O(M^{-1/2})$
outside that event. The ball and both comparison balls are
embedded, with volumes $x/M+O(M^{-1-1/6})$. Comparing the two
products of $r$ volumes yields the conditional hit probability
$$
                   (x/M)^r+O(M^{-r}e^{-cm}).
$$

For each prime the probability of its zero event is $p_i^{-3}$.
Expand the product excluding the zero events in increasing order
of the primes until a selected product first exceeds $M^\epsilon$.
Every stopped product is distinct and at most $M^{2\epsilon}$
since $p_m<M^\epsilon$ eventually. Apply the expansion to the
hit indicator minus $(x/M)^r$. Unstopped terms have total error
$O(M^{-r}e^{-cm}\sum_D D^{-3})$. Bound stopped terms in absolute
value by the sum of the hit indicator and $(x/M)^r$ on the selected
zero events, at cost $M^{-r}e^{o(m)}\sum_{D>M^\epsilon}D^{-3}$.
The probability of excluding all zeros is at least $1/\zeta(3)$.
This proves the same estimate for the primitive inputs.

Summing over the regular tuples gives $x^r+O(e^{-cm})$. For
$k=0$ the omitted shapes and the irregular tuples are negligible
by (4) and their exponentially small proportions. The short
relations were already handled. This proves (3).

## 3. Matching the two exponents

The [uniform estimate](three-threshold.md#1-bound-and-its-use-in-the-cusp)
bounds the remaining contribution by
$\exp((\Gamma(2\lambda)-(2-3\eta)\log 2+o(1))m)$.
For $\lambda<2/e$ take $\eta$ small enough for exponential decay.
Otherwise let $\eta$ decrease to zero **after** the upper limit,
obtaining (1) from above. Equation (3) always gives a lower rate
of at least zero.

For the other lower bound take the perfect scores alone. By the
[fixed-fraction law](poisson-fixed-fraction.md) their contribution
is asymptotic to
$$
 (M)_r C_{1,3}A_m,\qquad
 A_m=u^6\prod_{i\le m}\frac{p_i^2-1}{p_i^3-1}.
$$
Here $(M)_r\sim M^r$. The prime number theorem, applied to
$\log p_i=\log i+\log\log i+o(1)$ for $i\to\infty$ and summed,
gives $\sum_{i\le m}\log p_i=m(\log m+\log\log m-1)+o(m)$.
The logarithm of this contribution divided by $m$ therefore tends
to $\log\lambda+1-\log2$. This proves (1).
The estimates use only fixed upper and lower bounds on $x$.
For perfect scores, uniformity also follows by monotonicity on a
finite mesh and continuity of the limiting factor proportional to
$x^2$.
