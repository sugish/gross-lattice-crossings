# Prime-product regularity in a short multiplicative window

This verifies the comparison-sequence assumptions (b.1) and (b.2) in
[Ford–Maynard, §4.2](https://arxiv.org/pdf/2407.14368#page=12)
for the parameters of the [transfer calculation](strip-transfer.md).
It uses a short-interval theorem for ordinary primes and mean squares
of products of prime sums. It requires no averaging over the centers.

## 1. Statement

Put $x=2P$, $L=\log P$, $h=P^{-t}$, $Y=Ph$ with
$1/6<t<.1668$. Let $W$ be a fixed nonnegative smooth compactly
supported function with positive integral. For $Z\asymp P$, assume
the support of $W((u-Z)/Y)$ lies in $(P,2P]$. Put

$$
b_n=W((n-Z)/Y),\qquad B_*=\sum_{p\ {\rm prime}} b_p .
$$

Then $B_*=(1+O(1/L))Y\int W/L$. For every convex set $T$ and
test function $f$ of (b.2), uniformly for $\|f\|_\infty\le1$ and
Lipschitz constant at most one,

$$
\sum_{\substack{n=p_1\cdots p_k,\ p_1\le\cdots\le p_k\\
\mathbf v(n)\in T}} b_n f(\mathbf v(n))
=B_*\left(\int_T \frac{f(\mathbf u)\,du_1\cdots du_{k-1}}
{u_1\cdots u_k}+O(1/L)\right). \tag{1}
$$

Here $v_i=\log p_i/\log n$ and $u_k=1-\sum_{i<k}u_i$.
In particular $O(1/L)$ is sufficient for every fixed sieve parameter
$B$ and all sufficiently large $P$. In this application
$\theta=.04225$, $\beta=.1664$, $\nu=\beta-\theta=.12415$.
Every coordinate of $T$ lies above $\beta$, since it is a proper
subsum avoiding $[\theta,\beta]$ and is at least $\nu>\theta$.
Thus $2\le k\le6$ whenever $T$ is nonempty.

A positive linear combination of these windows satisfies (1) with
the same uniform error. In particular coefficients incorporating a
nonnegative constant $\mu_d$ on each window cause no change to
the argument.
For such a combination, if $Y$ times the sum of coefficients is
$\gg P/L^C$ for a fixed $C\ge0$, (b.1) follows for any fixed
$\varpi>C+1$. This normalization concerns the combined sequence.

## 2. Prime tuples in boxes

Take intervals $I_i\subseteq [M_i,2M_i]$ with $M_i\ge P^{.15}$,
$\prod M_i\asymp P$. In either of the following cases, for every
fixed $A>0$ we have

$$
\sum_{p_i\in I_i} W\left(\frac{\prod_i p_i-Z}{Y}\right)
=\int_{\prod_i I_i}W\left(\frac{\prod_i y_i-Z}{Y}\right)
\prod_i\frac{dy_i}{\log y_i}+O_A(YL^{-A}). \tag{2}
$$

**A large variable.** Suppose some $M_i\ge P^{.43}$.
Fixing all other primes, the $i$th variable ranges in an interval
of length $O(hM_i)$. Replace this sum by its prime integral with
error $O_A(hM_iL^{-A})$ by partial summation and
[Guth–Maynard, Corollary 1.3](https://arxiv.org/pdf/2405.20552#page=3).
Indeed subintervals shorter than $hM_iL^{-A-2}$ have this error
trivially. Above this length and up to $O(hM_i)$ the lengths are
between $M_i^{.60}$ and $M_i^{.99}$ for large $P$, within the
stated prime number theorem range. On $[u,u+y]$ the change from
$y/\log u$ to the prime integral costs $O(y^2/(u\log^2 u))$,
negligible since $y\ll hu$. Summing the errors gives (2)'s
error bound. In the resulting integral use the variable
$v=(\prod y_i-Z)/Y$. Writing $m=\prod_{j\ne i} y_j$, the new
integrand is

$$
W(v)\frac{Y}{m\log((Z+Yv)/m)}
\mathbf 1_{(Z+Yv)/m\in I_i}.
$$

With $v$ and all but one of the remaining variables fixed, the
indicator restricts that variable to an interval. The smooth factor
has sup norm and total variation $O_W(Y/\prod_{j\ne i}M_j)$.
Successive use of the ordinary prime number theorem with arbitrary
logarithmic saving and partial summation now gives (2).
This also proves the assertion for $B_*$ by taking $k=1$.

**Two long groups and a spare prime.** Suppose two disjoint groups
of variables each have product of lengths at least $P^{.18}$ and
at least one variable is outside both groups. Use Fourier inversion
in $\log(\prod y_i/Z)$ with kernel
$K(v)=W(Z(e^v-1)/Y)$. Then
$|\widehat K(\tau)|\ll_D h(1+h|\tau|)^{-D}$ for every fixed $D$,
so frequencies above $P^{.17}$ cost $O_A(YL^{-A})$ by trivial
bounds, taking $D$ large. For $|\tau|\le L^{A+20}$ replace the
prime sums $\sum_{p\in I_i}p^{i\tau}$ by
$\int_{I_i}y^{i\tau}dy/\log y$ using the ordinary prime number
theorem with sufficiently many powers of log saved.

At the remaining frequencies the spare prime gives

$$
\left|\sum_{p\in I_i}p^{i\tau}\right|
\ll_A M_i L^{-A-10}. \tag{3}
$$

For clarity, apply truncated Perron to $-\zeta'/\zeta(s-i\tau)$
at half-integer endpoints $u\asymp M_i$, initially on
$\Re s=1+1/L$, to height $P^3$. The truncation error is
$O(uL^2/P^3)$ by summing the elementary Perron error over the
integers on either side of $u$. Shift to $\Re s=1-\delta$ with
$\delta=cL^{-2/3}(\log L)^{-1/3}$ for small fixed $c>0$.
The [Vinogradov–Korobov zero-free region](https://arxiv.org/abs/2212.06867)
leaves a gap at least $\delta$ from all zeros at the relevant
heights. The logarithmic derivative on the new sides is
$O(L^{O(1)})$ by the local partial fraction expansion with
$O(L)$ nearby zeros and the pole at 1 separated. Thus the twisted
von Mangoldt sum is $u^{1+i\tau}/(1+i\tau)$ up to
$O(u^{1-\delta}L^{O(1)}+uL^{O(1)}/P^3)$. Removing prime powers
and partial summation prove (3).

For either group with product of lengths $M$ the product of prime
sums is $F(\tau)=\sum_{n\asymp M}a_n n^{i\tau}$ with $|a_n|\le k!$
by unique factorization. Expanding the square and summing
$|\log(n/m)|^{-1}\ll M/|n-m|$ off the diagonal gives

$$
\int_{|\tau|\le P^{.17}} |F(\tau)|^2\,d\tau
\ll P^{.17}M+M^2L\ll M^2L.
$$

Cauchy–Schwarz on the two groups, (3), the trivial bound on any
other factors and $|\widehat K|\ll h$ give the error in (2).
The corresponding continuous integrals cost as little by the bound
$O(M_i/(1+|\tau|))$ on each factor, by integration by parts.

## 3. The convex cutoff

Use disjoint dyadic boxes in the factor variables. There are
$O_k(L^k)$ relevant boxes. In one meeting $T$ with product in
the window, the normalized log coordinates vary by $O_k(1/L)$.
If the largest coordinate at such a point is at least $.44$,
the large variable case applies. Otherwise $k\ge3$. For $k=3,4$
the second largest coordinate exceeds $.56/3>.18$, so use the
two largest separately and keep one other prime. For $k=5,6$ use
two disjoint pairs, leaving at least one prime. In all these cases
(2) applies, with $M_i\ge P^{.15}$ for large $P$.

The continuous measure under $z=\prod y_i$, $u_i=\log y_i/\log z$
is exactly

$$
\prod_i\frac{dy_i}{\log y_i}
=\frac{dz}{\log z}\frac{du_1\cdots du_{k-1}}{u_1\cdots u_k}.
$$

In particular the total window mass of the relevant boxes is
$O(Y/L)$. Boxes meeting both $T$ and its complement in the window
are within $O_k(1/L)$ of the relative boundary in the sum-one
hyperplane. Their continuous mass is $O_k(Y/L^2)$, uniformly in
the convex set. Indeed the boundary of a bounded closed convex
set in dimension $k-1$ is covered by $2(k-1)$ Lipschitz graphs
over coordinate subsets. Group supporting unit normals by the
sign and position of a largest component. The two supporting
inequalities at any pair of points in one group bound the
difference in this coordinate by the sum of the other coordinate
differences in absolute value. A grid of mesh $1/L$ then proves
the required volume bound, also for the closure of a nonclosed or
lower-dimensional convex set.

By (2), taking $A>k+3$, the same bounds hold for the prime mass.
Discard the boundary boxes and replace $f$ by a representative
value in each interior box at a total cost $O(Y/L^2)$.
Equation (2) now gives (1) after the change of variables and the
$k=1$ estimate. The ordering is part of $T$, including any allowed
ties, so no factorial factor enters (1).

The argument verifies (b) alone. The signed error sequence and
the hypotheses on Type I and Type II sums need separate checks.
