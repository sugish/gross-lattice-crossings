# A common fluctuation of critical moments over the primes

At each prime $p$ with at least two types use one of the three laws in
[Typical pairs](typical-pairs.md). One can take a uniform ordered pair
of distinct types, or sample two geometric supersingular classes
independently, uniformly or with weights proportional to the reciprocal
of the automorphism order. In the latter two cases condition on distinct
Frobenius orbits. Set $s=9/2$,
$D_p=(2p)^{2/3}$, and let $\Phi$ be any of

$$
x^a y^b\quad(a,b\ge0,\ a+b=s),\qquad
\min(x,y)^s,\qquad\max(x,y)^s.
$$

Omit factors of exponent zero. Put

$$
A_p(\Phi)=\mathbb E_p[\Phi(h_X/D_p,h_Y/D_p)],
\qquad \mu_\Phi=\mathbb E[\Phi(U,V)],
$$

where $U,V$ are independent copies of the squared first minimum of
a Haar-random unimodular rank-three lattice. We study the numbers
$A_p(\Phi)$ as **the prime varies**. The average over pairs has
already been taken.

**Theorem.** Fix a reduced residue class $c\bmod m$, allowing $m=1$.
For primes sampled uniformly in this class in $(X,2X]$, and any fixed
finite list of these functions and sampling laws, we have

$$
\big(A_p(\Phi)\big)_\Phi\ \longrightarrow\
\big(\mu_\Phi+\mathcal S\big)_\Phi
$$

in distribution and in every Wasserstein distance $W_r$, $1\le r<\infty$.
All fixed positive moments converge. We suppress the choice of sampling
law in $A_p(\Phi)$. The same random variable
$\mathcal S$ occurs in every coordinate and has support $[0,\infty)$.
In fact even before taking prime averages, for any two such functions,

$$
A_p(\Phi)-A_p(\Psi)=\mu_\Phi-\mu_\Psi+o(1).
$$

One may include the critical moment of the normalized first distinguishing
degree $4J/D_p$ with the same shift as for the minimum. One may also sample
the primes up to $X$ instead of in $(X,2X]$, omitting the finitely many primes with fewer than two types.

This paper proof takes the [fixed-plane expansion](fixed-planes.md)
as its geometric input for each sampling law. The common fluctuation is a sum of correlated
Euler products. In particular, every open interval meeting
$[\mu_\Phi,\infty)$ contains $A_p(\Phi)$ for a positive proportion
of primes in each sufficiently large dyadic block of the chosen class.

## 1. Expansion and the random model

Write $L_a(p)=L(1,\chi_{-ap})$ when $-ap$ is a discriminant, and zero
otherwise. Use the Kronecker character, retaining the Euler factors
appropriate to an imprimitive character. For $k\ge2$ set

$$
r_k=\omega(k),\qquad
b_k=\frac{72}{\pi k^4\,2^{r_k}}\binom{2^{r_k-1}}{2},
\qquad
F_k(p)=b_k\left(2L_{16k}(p)+[kp\equiv3\bmod4]\,L_k(p)\right).
$$

The input we need from the fixed-plane calculation is

$$
A_p(\Phi)=\mu_\Phi+\sum_{k\ge2} F_k(p)+o(1). \tag{1}
$$

For the uniform type law, the factor $(p/D_p)^s/(t(p)(t(p)-1))$
for $t(p)$ types is
$72p^{-1/2}(1+O(p^{-1/2}\log p))$. The class numbers for discriminants
$-16kp$ and $-kp$ supply $4\sqrt{kp}/\pi$ and $\sqrt{kp}/\pi$
times their respective $L$-values. These give (1) from the ordered
count. The fixed-plane expansion shows that the other two laws
have the same leading term. In particular $F_6(p)=L_{96}(p)/(36\pi)$, consistent with
the [two-completion lower bound](critical-max.md#large-critical-moments).
Since $0\le b_k\ll k^{-4}2^{r_k}\ll k^{-7/2}$ and
$L_a(p)\ll\log(2ap)$, extending a power cutoff to infinity and
replacing the type factor by its leading term both cost $o(1)$.

Let $u$ be a random profinite unit with Haar law conditioned on
$u\equiv c\bmod m$. Equivalently, for each multiple $M$ of $m$ its
residue is uniform among the units modulo $M$ above $c$, compatibly
under reduction. For an admissible residue $-au\equiv0,1\bmod4$ put

$$
\mathcal L_a(u)=\prod_\ell
 \left(1-\frac{(-au/\ell)}{\ell}\right)^{-1},
$$

and set $\mathcal L_a=0$ for the other residues. The symbol at $2$
uses $u\bmod8$. The product is an $L^2$ limit, as shown below.
Define $\mathcal F_k(u)$ by replacing $p$ by $u$ and $L$ by
$\mathcal L$ in $F_k$. The common random shift is

$$
\mathcal S(u)=\sum_{k\ge2}\mathcal F_k(u). \tag{2}
$$

All terms use the **same** $u$. For example, at any odd prime
$\ell\nmid a$ the random sign is $(-a/\ell)(u/\ell)$.

## 2. Finite congruence approximations

Take $M$ a fixed multiple of $M_0=\operatorname{lcm}(m,8)$.
In the class $d\bmod M$ above $c$, write

$$
P_a(d,M)=\prod_{\ell\mid M}
 \left(1-\frac{(-ad/\ell)}{\ell}\right)^{-1}
 \prod_{\ell\nmid Ma}(1-\ell^{-2})^{-1},
\qquad
Q_a(M)=\prod_{\ell\nmid Ma}(1+\ell^{-2}).
$$

As before set $P_a=0$ in an invalid discriminant class. Conditional
on this class, the remaining nontrivial local signs for each fixed
$a$ are independent and equiprobable. The first two moments of a
free Euler factor are $(1-\ell^{-2})^{-1}$ and
$(1+\ell^{-2})(1-\ell^{-2})^{-2}$. Their products converge. Moreover,
the product on a tail of free primes tends to one in mean square
uniformly in the upper endpoint, by these same two moment formulas.
Independence from the initial product gives the $L^2$ Cauchy property.
Thus the conditional mean and variance of $\mathcal L_a$ are

$$
P_a(d,M),\qquad P_a(d,M)^2\big(Q_a(M)-1\big). \tag{3}
$$

By the [prime average lemma](critical-max.md#prime-average), these
are also the limiting mean and variance of $L_a(p)$ in that class.
The second moments for $M=M_0$ are bounded in terms of $m$ alone,
including uniformly for $1\le a\le16\log X$ on the prime side.

Let $M_y=\operatorname{lcm}(M_0,\prod_{\ell\le y}\ell)$ over primes.
Since $Q_a(M_y)-1\ll1/y$, the mean square error in replacing
$\mathcal L_a(u)$ by $P_a(u,M_y)$ is $O_m(1/y)$. Indeed the average
of the squared conditional means is bounded by the original second
moment. For each fixed $a,y$, the mean square error of the same
replacement at primes tends to the random mean square error. This
uses (3) and the prime number theorem in the finitely many reduced
classes modulo $M_y$ above $c$. Here and throughout, primes dividing
a fixed auxiliary modulus disappear from the block as $X$ grows.

## 3. Higher moments and joint convergence

For every fixed integer $j\ge2$ we have

$$
\mathbb E_{X,c,m}|L_a(p)|^j\ll_{j,m}1\quad(1\le a\le16\log X),
\qquad
\mathbb E|\mathcal L_a|^j\ll_{j,m}1\quad(a\ge1).
\tag{4}
$$

Here $\mathbb E_{X,c,m}$ averages over the primes in the indicated
block and class. For the random bound, split first into classes
modulo $M_0$. The free local $j$-th moments are

$$
\frac{(1-1/\ell)^{-j}+(1+1/\ell)^{-j}}2=1+O_j(\ell^{-2}).
$$

Thus the finite products have bounded $j$-th moments and Fatou's
lemma applies along an almost surely convergent subsequence.

For the prime bound we detail the changes to the
[prime average proof](critical-max.md#prime-average).
Work in one admissible class modulo $M_0$. With $L=\log X$, truncate
first at $D=\sqrt X\,L^{j+6}$, then at $Y=L^{4j+12}$. The first
pointwise error is $O_j(L^{-j-4})$ by Pólya–Vinogradov. The same
all-integer square sum as in that proof bounds the second root mean
square error by

$$
\ll_m \left(\frac{L\log(2Y)}Y+
            \frac{LD\log(2D)}X\right)^{1/2}.
$$

Since the value and both short sums are $O_j(L)$, these errors
change the mean of the $j$-th power by $o(1)$. The original values
are nonnegative by the class number formula. For the short sum
expand the $j$-th power. For each product of indices $v\le Y^j$
apply Siegel–Walfisz modulo $8M_0 v$. The modulus and the number
of classes are bounded by a fixed power of $L$, and the sum of tuple
weights is $O_j((1+\log Y)^j)$. Thus choosing an arbitrarily high
fixed power saving in $L$ gives total error $o(1)$. The unit average
vanishes unless $v=d n^2$ with $d\mid\operatorname{rad} M_0$.
The absolute main term is therefore bounded by

$$
\sum_{d\mid\operatorname{rad} M_0}\sum_{n\ge1}
  \frac{\tau_j(d n^2)}{d n^2}\ll_{j,m}1,
$$

where $\tau_j(v)$ counts ordered $j$-factorizations and
$\tau_j(v)\ll_j v^{1/4}$ by the divisor bound. This proves (4)
uniformly in $a$.

Fix $1\le r<\infty$. By (4) and Jensen's inequality the conditional
means $P_a(u,M_y)$ have uniformly bounded moments of each fixed
integer order. At primes the corresponding moments converge for
fixed $y$ by the prime number theorem in progressions. For $1\le r\le2$ use monotonicity of probability norms.
For $r>2$ interpolate the mean square errors of Section 2 with a
fixed integer moment above $r$. These bounds give replacement errors tending to zero in $L^r$,
taking first $X\to\infty$ and then $y\to\infty$.

For any fixed finite sum of the $F_k$ this proves convergence in
$W_r$ to the corresponding sum of $\mathcal F_k$. Indeed $W_r$ is
the infimum of the $L^r$ distances over couplings. The replacements
on each side are coupled to the original sums by construction.
For fixed $y$ the two replaced sums are functions of a finite
residue class, including the indicator modulo four. Match the common
probability mass class by class. The unmatched mass tends to zero
and the replaced values are bounded for this fixed $y$. The triangle
inequality proves the claim. The argument applies also to vectors
of finitely many such sums.

For primes $X<p\le2X$, the terms with $k>\log X$ have total
$O((\log X)^{-3/2})$ pointwise by the logarithmic bound in Section 1.
For $K<k\le\log X$, (4) and the triangle inequality give

$$
\left\|\sum_{K<k\le\log X}F_k(p)\right\|_r
\ll_{r,m}\sum_{k>K} k^{-7/2}\ll_{r,m} K^{-5/2}.
$$

The same bound applies to the entire random tail after $K$. Thus (2)
converges in every finite $L^r$, $r\ge1$, and almost surely by
nonnegativity. Combining these estimates with (1) proves joint
$W_r$ convergence. Convergence of each positive moment follows by
taking $r$ at least that large and using the $L^r$ couplings.
For primes up to $X$, mix the dyadic couplings with prime-count
weights. For any fixed tolerance all sufficiently large blocks have
error below that tolerance, and the bounded initial range contributes
$o(1)$ to the expected $r$-th power of the distance.

By the [degree identity](typical-pairs.md#6-degree-counts),
$0\le4J-\min(h_X,h_Y)\le3$. The mean value theorem and the bounded
subcritical moment of order $s-1$ show that the two critical moments
differ by $O(D_p^{-1})$.

## 4. Full support

All the terms of (2) are nonnegative. To realize an arbitrary target
$z$ with $z>0$, fix a large integer $K$ and choose any unit class
$d\bmod M_K$ over $c$. Let $F$ be the conditional mean of
$\sum_{2\le k\le K}\mathcal F_k$ and $T$ that of the tail.
For $K\ge6$ we have

$$
K^{-1}\ll_m F\ll_m K,\qquad T\ll_m K^{-3/2}. \tag{5}
$$

In fact each nonzero $P_a(d,M_K)$ lies between a constant times $1/K$
and a constant times $K$. The local factors at primes dividing $M_0$
are bounded above and away from zero. For the others use
$\prod_{\ell\le K}(1-1/\ell)^{-1}\le\prod_{j=2}^K j/(j-1)=K$
and $(1+1/\ell)^{-1}\ge1-1/\ell$. The lower bound for $F$ uses
$k=6$ alone. The bound for $T$ uses $\sum_{k>K}b_k\ll K^{-5/2}$.

Refine the class by prescribing $(u/q)=\sigma$ at finitely many
new primes $q>K$ not dividing $M_K$, all with

$$
q\equiv1\pmod{8\,\operatorname{lcm}(1,\ldots,16K)}.
$$

At each prime choose a single compatible reduced residue. Such a
refinement has positive probability by the Chinese remainder theorem.
For every $a\le16K$ we have $(-a/q)=1$ by quadratic reciprocity.
Consequently the ratio of the new local mean to the old one at $q$
is $(1-\sigma/q)^{-1}(1-q^{-2})=1+\sigma/q$ for every active term
of the finite sum. The indicator modulo four is unchanged.

Use all plus signs if $z>F$ and all minus signs if $z<F$. The sum
of reciprocals in this fixed progression diverges by the prime number
theorem in progressions. Hence one can stop as soon as
$\rho F$, with $\rho=\prod_q(1+\sigma/q)$, first crosses or reaches
$z$. Use no new primes when $F=z$. Each step changes the running
value by relative size at most $1/K$, so

$$
|\rho F-z|\ll z/K,\qquad
\max(\rho,\rho^{-1})\ll_{m,z} K .
$$

For every term of the tail the local multiplier at $q$ is either
$1$ or $1\pm1/q$. Thus the new conditional tail mean is at most
$T\prod_q(1+1/q)\le T\max(\rho,\rho^{-1})\ll_{m,z} K^{-1/2}$.
This estimate uses nonnegativity and remains valid when $q$ divides
one of the parameters of a tail term.

Finally (3) still holds on the refined class, with $Q_a-1\ll1/K$.
By the triangle inequality for centered variables, the conditional
standard deviation of the finite sum is at most
$O(K^{-1/2})$ times the sum of its conditional means, hence
$O(z/\sqrt K)$. There is no independence assumption across $k$.
The conditional expected absolute distance from $\mathcal S$ to
$z$ is therefore $O_{m,z}(K^{-1/2})$. Every neighborhood of the
target has positive probability by taking $K$ large and applying
Markov's inequality. Closedness adds the endpoint zero. This proves
the claim on support and, by weak convergence on open sets, the claim
on positive proportions.

## 5. Above the critical degree

Let $s>9/2$ be fixed and take the same functions of total degree $s$.
By the [supercritical fixed-plane expansion](fixed-planes.md),
$p^{3/2-s/3}A_p(\Phi)$ is a common series plus $o(1)$. In this case
the bounded Haar term vanishes after scaling. The coefficient in (1)
is replaced by

$$
b_{k,s}=\frac{576}{2^{2s/3}\pi\, k^{s-1/2}2^{r_k}}
        \binom{2^{r_k-1}}{2}.
$$

These coefficients are still nonnegative, $b_{6,s}>0$, and
$b_{k,s}\ll_s k^{-7/2}$. Thus Sections 2–4 apply unchanged. At this
fixed degree the normalized moments have a common limit law with
support $[0,\infty)$ and convergence in every finite $W_r$, $r\ge1$.

## Further properties

The [mean](mean.md) is given by two absolutely convergent products.
The law has a [smooth, rapidly decreasing density](critical-smooth.md)
which is [positive on the open half-line](critical-positive.md).
At distinct degrees there is a [joint density](joint-smooth.md)
whose [positive region](joint-support.md) is more restrictive.
