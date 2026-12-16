# The optimal upper constant for a balanced Type II interval

Keep the notation of [the lower constant, §5](strip-balanced-transfer.md#5-the-optimal-constant-under-the-original-fm-hypotheses).
Write FM for [Ford and Maynard, *On the theory of prime-producing sieves*, v1](https://arxiv.org/abs/2407.14368v1).
Fix real parameters

$$
 \frac13<\theta\le\frac25,\qquad
 \nu=1-2\theta,\qquad \frac{\nu}{2}\le\nu'\le\nu,\qquad
 \theta\le\gamma\le1-\theta .
$$

We use FM Definitions 4.7–4.8 with width $\nu'$. Thus $C^+$ is
the infimum of the constants $C$ such that for each $\varpi>1$
some $B>0$ ensures $\sum_p a_p\le C\sum_p b_p$ for all sufficiently
large $x$ and every admissible pair of nonnegative sequences on
$(x/2,x]$. Here $b$ must satisfy (b.1), (b.2) and $a-b$ must
satisfy (I), (II), (w) of FM. Our parameters belong to
$\mathcal Q_0$ in FM (6.1), and the equal triple $(1/3,1/3,1/3)$
belongs to $\mathcal R$, so this region is nonempty.

Let $T$ be the increasingly ordered triples of sum one with all
entries in $(\nu,\theta)$, and $I=\int_T ds\,du/(suv)$ with
$v=1-s-u$. Put $c=1/3$ and, for $\nu\le s\le\theta$, define

$$
 L(s)=\log\frac{\theta}{1-s-\theta},\qquad
 W(s)=\frac{1+L(s)}{s(1-s)}.
$$

**Theorem.** There is a unique $a\in(\nu,c)$ satisfying

$$
 \int_a^\theta(s-c)W(s)\,ds=0.
 \tag{1}
$$

The upper constant in FM Definition 4.8 is

$$
 \boxed{\displaystyle C^+(\gamma,\theta,\nu')
   =1-2I+\frac23\int_a^\theta W(s)\,ds.}
 \tag{2}
$$

The sieve weight is affine above a cutoff. To match it we need a
symmetric measure on triples of sum one with prescribed marginal
density. A complete mixability theorem gives that measure. We
smooth it inside the triangle to meet the regularity and pointwise
requirements of the FM construction.

## 1. The cutoff

Write $h=\theta-c$ and $a_0=c-11h/10$. Then
$\nu=c-2h<a_0$, $a_0\ge13/50$. For $z=1-s-\theta$
put $A=z(1+\log(\theta/z))$. Since $\nu\le z\le\theta$,

$$
 \frac13\le \nu(1+\log(\theta/\nu))\le A\le\theta .
$$

Indeed $z(1+\log(\theta/z))$ increases up to $z=\theta$.
The expression with $\nu=1-2\theta$ is concave in $\theta$
(its second derivative is $-4/\nu-4/\theta-\nu/\theta^2$),
and its values at $1/3,2/5$ are at least $1/3$, using
$\log 2>2/3$.

On $[a_0,\theta]$ we have

$$
 (\log W)'(s)=1/A-1/s+1/(1-s)>0.
$$

In fact $1/A\ge5/2$ and $-1/s+1/(1-s)$ increases from a value
above $-5/2$ at $13/50$. The derivative is at most $3/2$ to the
left of $c$ and $13/6$ to its right. Hence

$$
 \frac{W(c-u)}{W(c)}\ge1-\tfrac32u\quad(0\le u\le11h/10),
 \qquad
 \frac{W(c+u)}{W(c)}\le1+2.55u\quad(0\le u\le h),
$$

using $\exp(13u/6)\le1/(1-13u/6)$ and $h\le1/15$.
After multiplying by $u$ and integrating, the first integral is
at least $0.605h^2-0.6655h^3$, strictly greater than the second
integral's upper bound $0.5h^2+0.85h^3$. Thus the integral in
(1) is negative at $a_0$, positive at $c$ and strictly increasing
in its lower endpoint on $(\nu,c)$. This proves (1) and shows
that $W$ is increasing on $[a,\theta]$.

## 2. The upper sieve

The [grouping argument](strip-balanced-transfer.md#5-the-optimal-constant-under-the-original-fm-hypotheses)
shows that FM's $\mathcal H$ consists exactly of the pairs
$(s,1-s)$ with $\nu<s<\theta$ and the triples in $T$, up to
permutations. It also verifies the support condition
$|\mathbf y|+\psi(\mathbf y)\le\theta\le\gamma$ for the empty
list and the singletons in this interval. Set

$$
 H(s)=\frac{2(s-a)_+}{1-3a},\qquad
 g(\varnothing)=1,\qquad g((s))=H(s)-1\quad(\nu<s<\theta),
$$

with $g$ zero elsewhere. This is piecewise affine on finitely many
polytopes, as required in FM Definition 7.2. The convolution
$\mathbf1\star g$ is $H(s)$ on the pairs and
$H(s)+H(u)+H(v)-2$ on the triples. Both are nonnegative because
$(s-a)_++(u-a)_++(v-a)_+\ge1-3a$ on the triples.

For any bounded measurable test $F$ we have

$$
 \int_T\frac{F(s)+F(u)+F(v)}{suv}\,ds\,du
   =\int_\nu^\theta\frac{F(s)L(s)}{s(1-s)}\,ds .
 \tag{3}
$$

Indeed distinguish one coordinate and integrate the smaller of
the remaining two from $1-s-\theta$ to $(1-s)/2$. Consequently
[FM Theorem 7.3(b)](https://arxiv.org/pdf/2407.14368v1#page=37)
gives

$$
 C^+(\gamma,\theta,\nu')
 \le 1-2I+\int_\nu^\theta H(s)W(s)\,ds
 =1-2I+\frac23\int_a^\theta W(s)\,ds,
$$

by (1).

**Repeated primes.** The same sign holds for the ordinary divisor
weight in FM (7.13)–(7.15). On grouped composites with no prime
below the $\nu'$ cutoff this weight counts each distinct qualifying
prime once. For repeated normalized coordinates $s,s,v$ with
$v=1-2s\ne s$ it equals $H(s)+H(v)-1\ge0$ because
$2(s-a)_++2(v-a)_+\ge1-3a$. To see the latter, if $v\ge a$
use $2s+v=1$, and if $v<a$ use $2(s-a)>1-3a$.
For a cube the weight is $H(c)\ge0$. The difference on repeated
positions in the comparison integral is absorbed by FM (b.2)
on the equality faces with test one. These have zero projection
measure. In the proof of FM Proposition 7.22 the singleton divisor
can be summed at the first occurrence of its prime by adding the
linear cut $p_{i-1}<p_i$ for $i>1$ in the ordered large-prime list.
This preserves the finite polytope argument there. One may use
$P^+(d_1)\le n^{\nu'}<P^-(d_2)$ consistently as in that proof,
since no grouped vector contains an entry equal to $\nu'$ by the
subsum gap. The Type I argument of FM Lemma 7.21 allows either
endpoint convention by partial summation.

## 3. A measure on triples of sum one

Let $Z=\int_a^\theta W(s)\,ds$. Use the probability density
$W(s)/Z$ on $[a,\theta]$, zero elsewhere. By Section 1 it is
increasing on the interval, and by (1) has mean $1/3$.
We use [Bin Wang and Ruodu Wang, *The complete mixability and
convex minimization problems with monotone marginal densities*,
Corollary 2.9, p. 13 of the authors' manuscript](https://sas.uwaterloo.ca/~wang/papers/2011Wang-Wang-JMVA.pdf#page=13).
For an increasing density on a bounded interval $[a,\theta]$,
zero outside, the theorem gives complete mixability with index
three if the mean is at most $\theta-(\theta-a)/3$. This holds
since $a>\nu=1-2\theta$.

Thus three variables with this common law admit a joint law with
constant sum, necessarily one. Average over permutations and multiply
by $Z/3$ to obtain a symmetric measure $\mu$ on the sum-one plane
of mass $Z/3$ with each coordinate marginal of density
$W\mathbf1_{[a,\theta]}/3$. The joint law need not have a density.

For $0<\delta\ll1$ shrink this measure about $(c,c,c)$ by the
factor $1-\delta$, then convolve within the plane with a smooth
permutation-invariant probability bump of radius $\delta^2$.
The result has smooth density with respect to the projection
measure $ds\,du$, which is invariant under permutations. Its
support is compactly contained in the region where all three
coordinates lie in $(a,\theta)$, since $a<c<\theta$.

Each coordinate density before convolution is the pushforward
of the original marginal by $s\mapsto c+(1-\delta)(s-c)$.
At any point $s$ in the new support the convolved marginal is
an average of values
$$
 \frac{W(c+(s-z-c)/(1-\delta))}{3(1-\delta)}
$$
with $|z|\le\delta^2$, taken as zero when the argument lies
outside $[a,\theta]$. Since $W$ is Lipschitz and bounded away
from zero there, the marginal is pointwise at most
$(1+C_\theta\delta)W(s)/3$. Divide the measure by
$1+C_\theta\delta$. Write $D_\delta$ for the resulting symmetric
smooth density, $m_\delta$ for its common marginal density and
$M_\delta$ for its mass. Then

$$
 0\le m_\delta(s)\le W(s)/3\quad(\nu<s<\theta),\qquad
 M_\delta\longrightarrow Z/3 .
 \tag{4}
$$

## 4. The matching construction

Use $\eta=\nu<1-\gamma$ in FM Definition 6.2. Define symmetric
functions on the triple and pair regions above and on the singleton
$(1)$, setting them to zero everywhere else,

$$
 \begin{aligned}
 f_3(s,u,v)&=-1+6suvD_\delta(s,u,v),\\
 f_2(s,1-s)&=L(s)-3s(1-s)m_\delta(s),\qquad \nu<s<\theta,\\
 f_1(1)&=-2I+2M_\delta.
 \end{aligned}
$$

Here $D_\delta(s,u,v)$ denotes the density in coordinates
$(s,u)$ with $v=1-s-u$. For each fixed $\delta$ these functions
are bounded and Lipschitz on their respective polytopes. Their
support is allowed by the grouping description. All are at least
$-1$ by (4), nonnegativity and $2I<1$ from the lower calculation.

Check FM (6.2). With two fixed coordinates the sum of those in
any contributing triple would exceed $1-\theta\ge\gamma$.
With one fixed coordinate the only possible case is
$\nu<s<\theta$, since $1-s>1-\theta$. By symmetry the integral
of $D_\delta$ over the ordered slice equals $m_\delta(s)/2$.
Thus the two terms in (6.2) add to

$$
 \frac{f_2(s,1-s)}{1-s}
 -\frac{L(s)}{1-s}+3s m_\delta(s)=0.
$$

With no fixed coordinate the ordered pair integral is
$3I-3M_\delta$ by (3) with $F=1$. The ordered triple integral
is $-I+M_\delta$, as each permutation chamber has one sixth
of the mass. Adding $f_1(1)$ gives zero.

[FM Theorem 6.3(b)](https://arxiv.org/pdf/2407.14368v1#page=28)
therefore gives $C^+\ge1-2I+2M_\delta$. Apply this for each
fixed $\delta$ before taking $\delta\downarrow0$. Equation (4)
proves the reverse inequality in (2). This limiting argument
does not assert attainment by a single bounded density or equality
for the bounded constants at a prescribed fixed divisor exponent.

## 5. Rational enclosures at 19/50

Run [the checker](check_strip_balanced.py) with
`python -B -O check_strip_balanced.py`. For $\theta=19/50$ it proves

$$
 \begin{aligned}
 0.2848413173807&<a<0.2848413173808,\\
 0.9104200251&<C^-<0.9104200252,\\
 1.2780161045&<C^+<1.2780161046.
 \end{aligned}
$$

To reproduce the bounds put $d=\theta-\nu$, $y=(s-\nu)/d$,
$t=d/\theta$, $r=d/\nu$, $p=d/(1-\nu)$. Expand $L(s)$ as
$\sum_{j\ge1}(ty)^j/j$ and $1/(s(1-s))$ as the sum of
the geometric expansions of $1/s$ and $1/(1-s)$. Truncate
each at degree $N=80$ in $y$. On $[0,1]$ the errors are at most

$$
 e_L=\frac{t^{N+1}}{(N+1)(1-t)},\qquad
 e_R=\frac{r^{N+1}}{\nu}+\frac{p^{N+1}}{1-\theta}.
$$

Both product polynomials for $W$ and $L(s)/(s(1-s))$ have
uniform error at most $e_R/(1-t)+e_L/(\nu(1-\theta))$.
This also bounds the error after integration, including with
weight $s-c$. The checker verifies opposite moment signs at the
two rational cutoffs, evaluates $3I$ by (3) with $F=1$, and
bounds the integral in (2) by taking the two endpoints in reverse
order. All operations in these enclosures use rational numbers.
