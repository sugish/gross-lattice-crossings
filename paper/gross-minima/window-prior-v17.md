# Short directions just above radius one — comparisons with earlier work

For a Haar random unimodular lattice in fixed dimension $n\ge2$, write
$\lambda_i$ for successive Euclidean lengths and count each primitive
line once. The six comparisons below distinguish known inputs from the
questions investigated here. They do not assert priority.

## 1. Correcting a plane count in dimension three

[Strömbergsson and Södergren, Theorem 2.5](https://arxiv.org/pdf/2211.05454#page=7)
state the classical primitive-frame mean for $k<n$.
Our [earlier paper, §2](gross-minima.pdf#page=3) uses $k=2,n=3$ and
planar reduction to count primitive planes containing two independent
vectors of length at most $b$. The mean is $b^6/(2\zeta(3))$.
[Kim, Theorems 3 and 5](https://arxiv.org/pdf/2005.10874#page=2)
counts sublattices and flags by covolume. Two planes in dimension three
are neither an independent pair of sublattices nor a flag.

The additional step is pointwise. At ranks $0,1,2$ of the short span
the plane counts are $0,0,1$. At rank three with exactly three short
lines the count is three. Thus the excess over
$\Pr(\lambda_2\le b)$ is $2\Pr(\lambda_3\le b)$ as long as extra lines
at full rank have probability zero. The distinction between a count
and a probability persists even when the mean is less than one.

## 2. When can a spanning set acquire an extra line?

[Forrester, Proposition 4.2, (4.15)–(4.16)](https://arxiv.org/pdf/1604.07462#page=16)
already displays the planar breakpoint $b=(4/3)^{1/4}$. The question
here is the first value of $b^n$ permitting full rank and more than $n$
short lines **in every dimension**. The planar hexagonal example
with mutually perpendicular extra axes attains $2/\sqrt3$. Attainment
on a closed ball differs from a positive Haar probability at the endpoint.

Two other notions of rank have different sample spaces.
[Shi and Xue, §§1–3](https://arxiv.org/pdf/2612.29025#page=1) organize
packing minima using a canonical filtration of a normed lattice.
[Katznelson](https://www.jstor.org/stable/2160455) and
[W. Kim and Oh, §10.1, Theorem 10.1](https://arxiv.org/pdf/2607.18038#page=86)
count matrices of prescribed rank in growing regions of matrix space.
Here the rank is that of the span of *all* short vectors of a single
random lattice, and line multiplicity matters even at a fixed rank.

## 3. A check on the exponent at full rank

[Xing, Proposition 2.11 and Theorem 2.13](https://arxiv.org/pdf/2212.14373#page=18)
treats atomlessness and estimates for $\Pr(\lambda_i\le b)$ as
$b\to0$ for $i<n$. Full rank starts at $b=1$ by Hadamard's inequality.
There is a direct check using older determinant laws.

Take independent uniform vectors in the unit ball and let $D$ be the
absolute determinant. By [Forrester and Zhang, §2.1, (2.1) and (2.6),
reporting Ruben](https://arxiv.org/pdf/1805.05529#page=5), with all
$\nu_j=2$, $D^2$ is a product of independent beta variables with
parameters $((n-j+1)/2,(j+1)/2)$ for $1\le j\le n$. Near one, their
negative logarithms have densities asymptotic at zero to constants
times $x^{(j+1)/2-1}$. Convolving on the simplex gives density exponent

$$
\sum_{j=1}^n (j+1)/2-1=(n-1)(n+4)/4.
$$

The *density* enters because the invariant measure imposes a fixed
determinant ([Forrester, §2.2](https://arxiv.org/pdf/1604.07462#page=5)).
Passing from that slice to a probability requires normalization and
control of how many bases each lattice contributes. The beta identity
does not give that count. In dimension two, integrating (4.16) above
already gives $\Pr(\lambda_2\le b)\sim(4\sqrt2/\pi)(b^2-1)^{3/2}$.

## 4. Lengths and angles at the endpoint

[Södergren, Theorem 1.2](https://arxiv.org/pdf/1012.3376#page=2)
fixes the number of shortest vectors and sends the ambient dimension
to infinity. Here the dimension stays fixed, all $n$ independent
directions are required, and $b$ decreases to one. The determinant
law alone integrates out the individual lengths and angles. Recovering
their joint fluctuations requires retaining these coordinates on the
slice, with an ordering and a sign convention for the lines.

## 5. The full three-dimensional distribution

[Forrester, §4.4 and Figure 3](https://arxiv.org/pdf/1604.07462#page=19)
studies precisely three successive lengths and the angles of a reduced
basis, using numerical histograms. The target here is an exact integral
for their joint law. For a primitive plane of area $A$, a positive
oriented completion has height $1/A$ and a planar displacement modulo
the plane lattice. Selecting a nearest representative on that torus
minimizes length in the first layer. One must also justify why higher
layers cannot intervene and impose the inequalities selecting the
first two directions. An integral representation and closed expressions
for all marginal densities are different conclusions.

## 6. From Haar measure to Gross samples

[Pham, Theorems A and B(1), (1.8)–(1.10)](https://arxiv.org/pdf/2611.18167v1#page=4)
already gives convergence of shapes and of successive lengths for
uniform or inverse-automorphism weighted geometric classes. Gross
lengths are divided by $(2p)^{1/3}$. Thus fixed continuity sets in the
three lengths pass to the limit directly. Angle statistics require a
shape observable continuous almost everywhere, including control of
ambiguous choices. The conditional endpoint law can then be taken
in two limits, first $p\to\infty$ at fixed $b>1$, then $b\downarrow1$.
For a simultaneous $b=b(p)\downarrow1$, weak convergence by itself
does not control an error relative to the vanishing full-rank mass.
Pham's effective estimate applies to smooth compactly supported tests
with a Sobolev cost. That cost and the moving boundaries need separate
bounds.
