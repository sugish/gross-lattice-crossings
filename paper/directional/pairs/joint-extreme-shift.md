# The extremal slope and the common critical shift

The limiting slope and the common critical shift have **positive covariance**.
Nevertheless every atom of the slope occurs together with every open
interval of positive shifts. As the atoms approach $1/6$, their conditional
laws have **exactly two distinct limits**. The choice between the two is
determined by a single sign at 7.

These statements concern the joint law obtained by first taking a prime
limit. The limiting joint law is formed before taking a sequence of atoms toward the edge.

## 1. Joint convergence and support

Write $Z_p=B(p)/p$ and $S_p=A_p(\Phi)-\mu_\Phi$ for any one of the
critical statistics of [the prime limit theorem](critical-law.md).
For a Haar profinite unit $u$, let $Z(u)$ be the supremum of $1/6$ and the
residue scores in the [spectrum proof](../spectrum/proof.md), and let
$S(u)=\mathcal S(u)$ be the series in (2) of the prime limit theorem.
Use the **same** unit in both coordinates. In dyadic prime samples or up
to $X$, also in any fixed reduced progression with the corresponding
conditional Haar law,

$$
 (Z_p,S_p)\longrightarrow (Z,S)
 \quad\text{in every } W_r,\quad 1\le r<\infty .
$$

Indeed for fixed $t>1/6$ replace the slope by the finite maximum
$S_{R(t)}$ of the spectrum proof. On the prime side that maximum is
evaluated only at primes coprime to the fixed modulus. Where it is at least
$t$, the error is uniformly $O_t(1/p)$. Otherwise the upper estimate for
omitted axes and the eventual lower bound $Z_p\ge1/6$ give error at most
$t-1/6+o_t(1)$. The model error is at most $t-1/6$. For the finite
maximum, mix the critical convergence theorem over the finitely many
refined residue classes. Their weights converge by the prime number
theorem in progressions, and their moments of order above $r$ are
bounded. Let $t$ decrease to $1/6$.

Every atom $s>1/6$ of positive mass is decided by finitely many
congruences. Its conditional shift has a Schwartz density $f_s$ positive
everywhere on $(0,\infty)$ by [smoothness](critical-smooth.md) and
[strict positivity](critical-positive.md), applied in each winning
class. In particular its support is $[0,\infty)$. This also describes
the limit at primes selected by a sufficiently small fixed open
interval around $s$ whose closure contains no other slope in the
support. The equality $Z_p=s$ is not the selection rule.

Thus the joint support is the product of the marginal supports,
including the whole vertical half-line at $1/6$ in the unrestricted law.
Every point of this product is a subsequential prime limit. Every open
neighbourhood is visited with positive lower relative prime density.
The shift conditional on $Z=1/6$ itself is not determined since that
event has measure zero.

## 2. Dependence and its sign

In this section sampling is unrestricted. Put
$Z_q=(u/q)$ and $\sigma_{kq}=(-k/q)$ for odd primes $q$, and write
$\mu_k=\mathbb E\mathcal F_k$ for the nonnegative means of the summands.
At a free odd prime, fixing $Z_q$ multiplies the expected Euler factor
by $1+\sigma_{kq}Z_q/q$, including when $q\mid k$. The
[mean calculation](mean.md) gives $\mu_6=\pi/324>\mathbb ES/2$.
Consequently for every nonempty finite set $J$ of primes $q\ge5$,

$$
 \mathbb E\left[S\prod_{q\in J}(-6u/q)\right]
 =\frac{\sum_k\mu_k\prod_{q\in J}(6k/q)}{\prod_{q\in J}q}
 \ \ge\ \frac{2\mu_6-\mathbb ES}{\prod_{q\in J}q}>0.
$$

In particular the [largest atom](../spectrum/README.md#the-eight-largest-values)
is $Z=8/23$ precisely when $(-6u/23)=+1$. The conditional mean there
exceeds the mean on the complement by at least $2(2\mu_6-\mathbb ES)/23$.

The covariance with the actual slope also has a sign. A rational certificate
gives

$$
 3070 < 10^9\,\frac{8}{9\pi}\operatorname{Cov}(Z,S) < 3162 .
$$

Run `python -B -O check_shift_covariance.py`. The
[checker](check_shift_covariance.py) uses the local rules from
[check_law.py](../spectrum/check_law.py) and splits the first winning
events through $x=1/(6s-1)\le10$ into disjoint cells, with 148 cells
including the survivors. On a cell with $u\equiv a\bmod24$ and
$e_q=(-6u/q)$ fixed for $q$ in a finite set $J$ of primes above 3,
the conditional mean of term $k$, divided by $9\pi/8$, is

$$
 \frac{2^{\omega(k)}-2}{k^4}\,g(k)\,w(ka)
 \left(1+\frac{(-ka/3)}3\right)
 \prod_{q\in J}\left(1+\frac{e_q(6k/q)}q\right),
 \qquad g(k)=\prod_{\substack{q\mid k\\q>2}}(1-q^{-2}),
$$

where $w(n)$ is $4,8/3,2$ for $n$ modulo 8 equal to $7,3,$ or anything
else, respectively. Bound $Z$ on surviving cells by $1/6$ and $11/60$,
also enclosing $\mathbb EZ$ by averaging those bounds. Multiply the
resulting bounds on $Z-\mathbb EZ$ by the nonnegative summands for
$2\le k\le625$ and average. The omitted absolute error is at most

$$
 \frac15\frac{16}3\frac25\,625^{-5/2},
$$

since the slope range has width below $1/5$, the unconditional multiplier
at 2 is at most $8/3$, and $2^{\omega(k)}\le2\sqrt k$.

## 3. The two laws at the accumulation point

Continue with unrestricted sampling. Write $t_x=(x+1)/(6x)$ for $x>20$.
Call an odd prime above 3 split or inert according to
$\chi(q)=(-6/q)=+1$ or $-1$. The inert classes are
$R=\{13,17,19,23\}$ modulo 24. The [exact tail test](../spectrum/tail.md)
gives the following description conditional on $Z\le t_x$.

* $u\equiv1\bmod24$, and $Z_q=+1$ at $5,11,31,59,79$.
* Write $\epsilon=Z_7$. On the branch $\epsilon$ fix $Z_q=+1$ at
  all inert primes in
  $I_\epsilon(x)=\{q:q\bmod24=r\in R,\ q<\lambda_{\epsilon,r}x\}$.
  In the indicated order the cutoffs are $(3,1,5,25)$ on the minus branch
  and $(3,25/7,5,25)$ on the plus branch.
* All remaining odd signs are free and independent. The odds of plus to
  minus are $2^{-M(x)}$ with $M(x)=\pi_{17}(25x/7)-\pi_{17}(x)$,
  using strict prime cutoffs.

At an atom $Z=t_x$ the winning inert prime on the cutoff has $Z_q=-1$
in addition. The family $x=q$ for $q\equiv17\bmod24$ uses only minus,
and $x=7q/25$ for $q\equiv17\bmod24$ uses only plus. The other three
families, $q/3,q/5,q/25$ for residues $13,19,23$, retain both branches
with the same odds. These statements follow by taking the difference of
the two nested sign tests on opposite sides of a jump. In particular
the extra prime is always at least $x$. The prime number theorem gives
$M(x)\gg x/\log x$.

Use $c_k=b_k w(k)$, the coefficients in [the scalar smoothing
argument](critical-smooth.md) for $u\equiv1\bmod8$. Define

$$
 R_{k,\epsilon}=\prod_{\substack{q=3\ \mathrm{or}\\q\ \mathrm{split}}}
       (1-\sigma_{kq} Z_q/q)^{-1}
$$

with the prescribed signs at $3,5,7,11,31,59,79$, including $Z_3=1$.
For $k$ outside the square class of 6 put

$$
 C_k=\prod_{q\ \mathrm{inert}}(1-\sigma_{kq}/q)^{-1}
$$

in increasing prime order. Our two limiting variables and their
first corrections are

$$
 Y_\epsilon=\sum_{\substack{k\ge2\\6k\ \mathrm{nonsquare}}}
    c_k C_k R_{k,\epsilon},\qquad
 V_\epsilon=\sum_{r\ge1}c_{6r^2} R_{6r^2,\epsilon}
      \prod_{\substack{q\mid r\\q\ \mathrm{inert}}}(1+1/q).
$$

All four are positive almost surely. The coefficients of $Y_\epsilon$
omit the entire square class that supplied over 74 percent of the
unrestricted mean.

**Theorem.** As $x\to\infty$, the conditional law of $S$ given
$Z\le t_x$ converges to $Y_-$. The same holds along four atom families
given $Z=t_x$. Along the fifth, $x=7q/25$, the limit is $Y_+$.
Both laws have Schwartz densities strictly positive on $(0,\infty)$.
They are distinct, with $\mathbb EY_+>\mathbb EY_-$.
In all cases the densities converge in the Schwartz topology, and
there are couplings with

$$
 S_x=Y_\epsilon+T_\epsilon(x)V_\epsilon+O_{L^r}(1/\log x),\qquad
 T_\epsilon(x)=\prod_{q\in I_\epsilon(x)}(1+1/q)^{-1}
 \sim\frac{\kappa}{\sqrt{\log x}}
 \tag{1}
$$

for every fixed $1\le r<\infty$, with the same $\kappa>0$ for both signs.
Here $S_x$ has the indicated conditional law and $\epsilon$ is its limiting
branch. In particular convergence holds in every finite Wasserstein
distance. Since $V_\epsilon>0$, the difference of means gives a matching
lower bound for the coupling upper bound in $W_1$, so

$$
 W_1(\mathcal L(S_x),\mathcal L(Y_\epsilon))
 \sim \kappa\,\mathbb EV_\epsilon/\sqrt{\log x}.
$$

### Coupling proof

For the chosen branch use the same split signs throughout. The inert
primes not fixed in the test have $q\ge x$. Their random product is
$1+O_{L^r}(x^{-1/2})$ uniformly in $k$. Indeed its logarithm is a
centered sign sum with coefficients $O(1/q)$ plus $O(1/x)$, so its
$L^{2r}$ norm is $O_r(x^{-1/2})$ by the even moment bound. Apply
$|e^z-1|\le |z|(1+e^z)$ for real $z$ and the uniform product moments.
A single additional prescribed winner changes this estimate by $O(1/x)$.
The split products $R_{k,\epsilon}$ have uniformly bounded moments of
each fixed order by the same argument as in the scalar smoothing proof.

For the deterministic inert products use the identity at primes above 3

$$
 1_{\mathrm{inert}}(q)\sigma_{kq}
 =\tfrac12\left((-k/q)-(6k/q)\right).
$$

If $6k$ is nonsquare both characters on the right are nonprincipal.
For $k\le\log x$, [Siegel–Walfisz](https://arxiv.org/pdf/2108.10878#page=3)
and partial summation give an error $O_N((\log x)^{-N})$ on replacing
the product over inert primes below $x$ by $C_k$. Indeed for all
$t\ge x$ both character moduli are at most $24\log t$ and summing the
progression errors costs only one logarithmic power. The higher logarithmic
terms contribute $O(1/x)$. The extra primes between $x$ and $25x$ in the
unequal cutoffs cost $O(1/\log x)$ by the prime number theorem.
For $k=6r^2\le\log x$, every inert prime not dividing $r$ has
$\sigma_{kq}=-1$. The exact deterministic product is then
$T_\epsilon(x)\prod_{q\mid r,\ q\ \mathrm{inert}}(1+1/q)$.
The stated asymptotic for $T_\epsilon(x)$ follows by partial summation
of Siegel–Walfisz in the four fixed progressions modulo 24, giving
$\tfrac12\log\log x$ plus a constant and $o(1)$ for the sum of inert
prime reciprocals through $x$. The different cutoffs change
the logarithm by $O(1/\log x)$.

For clarity, both the finite deterministic products and $C_k$ are
$O(k^{1/4})$ uniformly. Up to $\exp(k^{1/4})$ use Mertens' upper bound
for the full product. Beyond this point apply the same two-character
argument with moduli at most $24(\log t)^4$. For a nonsquare $6k$
the sum on any interval in this range is bounded. Extending the
smallest cutoff to the other three changes the bound by at most a
constant by the reciprocal sum on $[x,25x]$. For square $6k$ the
finite products are at most one, while the factor in $V_\epsilon$ is
at most $\tau(r)\le2\sqrt r$. Hence all weighted tails beyond $K$ are
$O_r(K^{-9/4})$ in $L^r$, using $c_k\ll k^{-7/2}$ and truncating by $k$.
Taking $K=\log x$ proves (1) on a fixed branch. In a mixture, the
other branch has probability at most $2^{-M(x)}$. Sample it independently
when selected, at $L^r$ cost $O_r(2^{-M(x)/r})$ by the uniform moments.

### Density and support of the two limits

Here are the changes to [the smoothness proof](critical-smooth.md).
They work uniformly for both limiting variables and for all the
conditional series just used. The deterministic coefficients including
the fixed factors are $O(k^{-13/4})$. The coefficient at 10 is bounded
below by a positive constant, as $60$ is nonsquare and $C_{10}>0$.
Use **only split primes** in the Fourier block. All sufficiently large
ones remain independent, and their count in $(X,2X]$ is asymptotic to
$X/(2\log X)$. In (2) of that proof replace $A_6$ by $A_{10}$.
The bound for the $L^j$ norm of the coefficient tail becomes
$O(K^{-9/4}\log(2j))$, still sufficient with $K=\lceil(\log T)^3\rceil$.
The test for active coordinates now averages
$\sigma_{kq}\sigma_{10,q}$ over split primes. Multiplying by the split
indicator on all primes above 3 gives

$$
 \tfrac12\left((10k/q)+(-60k/q)\right).
$$

The second character is always nonprincipal. The first is principal
exactly when $10k$ is a square. Thus the same uniform Siegel–Walfisz
estimate gives (3) with another constant. The finite Walsh bound,
nonlinear remainder, and derivative argument then give uniform Schwartz
bounds on the characteristic functions. Their derivatives converge
pointwise by the coupling and moment bounds. Splitting into a compact
interval and its complement, with the next derivative bounded on the
compact interval, proves Schwartz convergence and hence the same for
the densities by Fourier inversion.

The [positivity proof](critical-positive.md) also applies. Its control
primes are $1\bmod 8\operatorname{lcm}(1,\ldots,K)$ and are split for
$K\ge6$. Their dyadic intervals leave the alternate split blocks free
for smoothing. The same scaling argument therefore gives strict positivity
on the open positive half-line for both limits.

As a consequence the conditional kernel at the atoms has no weakly
continuous extension to $1/6$. In the reverse direction, if $f$ and $f_-$
are the densities of $S$ and $Y_-$, then for every $y>0$,

$$
 \frac{\Pr(Z\le t_x\mid S=y)}{\Pr(Z\le t_x)}
 \longrightarrow \frac{f_-(y)}{f(y)}.
$$

Use the continuous version given by the density ratio, locally uniformly
in $y>0$. Indeed the countable mixture of atom densities is uniformly
convergent by the uniform bounds above and finiteness of the head, so
its identity with $f$ holds pointwise.

## 4. Certifying that the edge laws differ

At 7 the difference of the two multipliers is $7\sigma_{k7}/24$.
Thus with $D=24\pi(\mathbb EY_+-\mathbb EY_-)/63$ we have

$$
 D=\sum_{\substack{k\ge2\\6k\ \mathrm{nonsquare}}}
 \frac{(2^{\omega(k)}-2)w(k)}{k^4}\,\sigma_{k7}\,C_k
 \prod_{q\in F}(1-\sigma_{kq}/q)^{-1}
 \prod_{q\in G,\ q\nmid k}(1-q^{-2})^{-1},
$$

where $F=\{3,5,11,31,59,79\}$ and $G$ consists of the split primes
outside $F\cup\{7\}$. Let $L(D')=L(1,\chi_{D'})$ for a discriminant
$D'$ with its possibly imprimitive Kronecker character. Comparing local
Euler factors gives

$$
 C_k^2=\frac{L(-4k)(1-\sigma_{k3}/3)}{L(24k)}
       \prod_{q\ \mathrm{inert},\ q\nmid k}(1-q^{-2})^{-1}.
$$

Indeed, both nonprincipal characters have convergent first-order
logarithmic sums at 1 by the fixed-modulus estimate in Section 3.
The higher powers converge absolutely, so the Abel limit from $s>1$
agrees with the prime-ordered product and gives the indicated $L(1)$.

The inert correction is between 1 and $13/12$, and the free split
correction between 1 and $29/28$, by telescoping the products over
all integers starting at 13 and 29. The fixed product is below $9/4$.

For an effective tail, $L(-4k)\le2+\log(4k)$ by summing one period
and bounding the remainder by partial summation.
[Peter, Proposition 2.2](https://arxiv.org/pdf/math/0104234#page=4)
applies to the positive nonsquare discriminant $24k$, including
nonfundamental cases. Its Pell unit exceeds $\sqrt{24k}$, so
$L(24k)\ge\log(24k)/(2\sqrt{24k})$. Since
$2+\log(4k)\le(3/2)\log(24k)$, we obtain $C_k\le5k^{1/4}$.
The absolute summand is at most $94k^{-13/4}$, so the tail beyond
$K=256$ is less than $42K^{-9/4}$.

Run `python -B -O check_edge_shift.py`. The [checker](check_edge_shift.py)
sums 16 complete character periods with outward rounding, bounding
the remaining error by the largest absolute partial sum in a period
divided by the truncation point. Square roots are enclosed by integer
square roots. The rational bounds give

$$
 \frac{3206}{10^7}<D_{256}<\frac{3878}{10^7},\qquad
 \frac{1604}{10^7}<D<\frac{5481}{10^7}.
$$
