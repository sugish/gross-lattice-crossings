# Prime counts around arbitrary real centers

The center distribution can supply one of the mean-square estimates in
the [short-window argument](simultaneous-all.md). This permits intervals
of length $P^{1/2+\epsilon}$ for any fixed $0<\epsilon<1/2$, with a
smooth modulus of arbitrary fixed polynomial size. Section 6 uses the
large-value theorem of Guth and Maynard to reach lengths
$P^{1/5+\epsilon}$ for every fixed $0<\epsilon<4/5$. The assertion is an average. It gives no asymptotic at
a particular prescribed center.

## 1. Statement

Fix $a>0$, $0<u_-\le u_+<1/2$ and $0<c<C$. Suppose

$$
 Q=P^{a+o(1)},\qquad P^+(Q)\ll\log Q,\qquad
 P^{-u_+}\le b\le P^{-u_-},
$$

where $Q$ is eight times an odd squarefree integer. Let $E$ be a coset
of a subgroup of index $h$ in the units modulo $Q$ whose quotient has
exponent dividing two. As in [the prime estimate](simultaneous-all.md#1-the-prime-estimate)
write $h\mathbf1_E=\sum_\chi s_\chi\chi$ as a sum of
$h=P^{o(1)}$ real characters with coefficients of modulus one. Use the
[exception convention](near-one.md#relative-saving) at a fixed height
exponent $u_+<\tau<1/2$. Write $s_E$ for the coefficient of the
exceptional character, zero if missing from the sum, and put

$$
 \omega=\min(1,\delta_1\log Q),\qquad
 D_E=1-s_E P^{-\delta_1}\gg_a \omega=P^{-o(1)} .
$$

Here $1-\delta_1$ is the possible exceptional zero. Without an exception
take $\omega=D_E=1$ and omit the exceptional terms. The last estimate
uses Siegel's bound, so thresholds can be ineffective.

Take $K\ge1$ real centers $x_j\in[cP,CP]$, allowing multiplicities.
Assume that every interval of length $bP$ contains at most
$bK P^{o(1)}$ of them. This includes $bP$-separated sets of size
$b^{-1}P^{-o(1)}$, as well as the set of all integers in $[P,2P]$.
Write $z_j(p)=(p/x_j-1)/b$. For each fixed smooth compactly supported
function $f$ on $\mathbb R$,

$$
 \frac1K\sum_j
 \left|\frac h{x_j}\sum_{p\bmod Q\in E}(\log p)f(z_j(p))
  -b(1-s_E x_j^{-\delta_1})\int f\right|=o(b\omega).             \tag{1}
$$

All sums over $p$ are over primes. In fact, for each fixed $B>0$,

$$
 \frac1K\sum_j \sup_{I\subset[-B,B]}
 \left|\frac {h\log P}{b x_jD_E}
       \#\{p\bmod Q\in E:z_j(p)\in I\}-|I|\right|=o(1),          \tag{2}
$$

where the supremum is over intervals, with any endpoint convention.

## 2. A weighted second moment

Choose any complex $a_j$ with $|a_j|\le1$, put $D_j=x_j/P$ and set

$$
 M(t)=K^{-1}\sum_j a_j D_j^{-1-it},\qquad
 v(t)=(1+b^2t^2)^{-1}.
$$

We have $|M(t)|\ll1$ and

$$
 \int_\mathbb R v(t)|M(t)|^2dt\ll P^{o(1)}.                    \tag{3}
$$

Indeed the integral kernel for the pair $j,k$ is bounded by
$O(\min(b^{-1},P/|x_j-x_k|))$ by the integral of $v$ and one
integration by parts, taking the first bound for coincidences.
For a fixed $j$, group the centers on each side into consecutive
intervals of length $bP$ from $x_j$. Their total contribution before
normalization is $O(KP^{o(1)}\log(2/b))$ by the occupancy assumption.
Summing over $j$ gives (3). The rest of the proof only needs (3) for
every choice of the coefficients.

## 3. The explicit formula on a small set

Take $T=P^\tau$ as above. Fix a smooth cutoff $w$ of compact support
in $(0,\infty)$, equal to one on $[c/2,2C]$. Use the notation

$$
 \begin{aligned}
 g(y)&=f((y-1)/b),&
 G(t)&=\int_0^\infty g(y)y^{-it}\,\frac{dy}y,\\
 A_\chi(t)&=P^{-1}\sum_n\Lambda(n)\chi^*(n)w(n/P)(n/P)^{it},
 \end{aligned}
$$

where $\chi^*$ is the primitive inducer. The average of the first
term inside (1) against $a_j$ equals

$$
 \frac1{2\pi}\sum_\chi s_\chi
        \int_{-T}^T G(t)M(t) A_\chi(t)\,dt+o(b\omega).           \tag{4}
$$

Indeed $G(t)\ll_m b(1+b|t|)^{-m}$ for every fixed $m$ by integration
by parts. Hence Mellin inversion has an arbitrarily small power tail
since $bT\ge P^{\tau-u_+}$. Prime powers and omitted Euler factors
cost $O(P^{-1/2+o(1)})=o(b\omega)$ since $u_+<1/2$.

For small positive $\eta,\kappa$ to be fixed, let

$$
 \mathcal E=\{t\in[-T,T]:|t|\le P^\eta\ \text{or}\
                           |M(t)|>P^{-\kappa}\}.
$$

By (3), $\int_{\mathcal E}v\ll P^{\max(\eta,2\kappa)+o(1)}$.
Throughout use $|G(t)|\ll b v(t)$. We can therefore apply the
[small-frequency-set argument](simultaneous-all.md#2-a-small-set-of-frequencies)
with **weighted** measure. Here are the details for the larger height.
For some $s_0>0$ the [near-one estimate (4)](near-one.md#relative-saving)
gives $\sum' P^{\Re\rho-1}=o(\omega)$ over the relevant nontrivial
zeros with $|\Im\rho|\le2T$ and $\Re\rho\ge1-s_0$, omitting the
exception. Assume $s_0<1/4$ by decreasing it.

In the explicit formula for $A_\chi(t)$ the transform at a zero is
$\widehat w(\rho+it)$ with
$\widehat w(s)=\int_0^\infty w(y)y^{s-1}dy$. Its absolute integral in
$t$ is bounded uniformly on the strip. Thus the near-one terms contribute
$o(b\omega)$ to (4) on $\mathcal E$. The other zeros up to height
$2T$ cost $O(P^{-s_0+o(1)})$ pointwise before $G M$, by rapid decay
and the unit-interval zero count. Zeros above $2T$ save an arbitrary
power. The remaining error in
[Helfgott, Lemma 4.1](https://arxiv.org/pdf/1305.2897#page=31)
is $O(P^{-1+\tau+o(1)})$ after division by $P$, since the first
derivative norms of the test $w(y)y^{it}$ are $O(1+T)$.
These pointwise savings suffice if $\max(\eta,2\kappa)<s_0$.

For the pole and the possible exceptional zero, extend the integral
to the whole line by rapid decay outside $|t|\le P^\eta$. For
$\beta=1$ or $1-\delta_1$ the resulting expression is

$$
 \frac{P^{\beta-1}}{2\pi}\int_\mathbb R
 G(t) M(t)\widehat w(\beta+it)\,dt
 =\frac1K\sum_j a_j x_j^{\beta-1}
   \left(b\int f + O_f(b^2(1-\beta))\right).
$$

This is Mellin inversion using $w(D_j y)=1$ on the support of $g$.
The signed combination gives the second term of (1) averaged against
$a_j$, up to $o(b\omega)$.

## 4. The complementary frequencies

Let $\mathcal F=[-T,T]\setminus\mathcal E$. Use
[Vaughan's identity at $V=P^{1/4}$](simultaneous-all.md#3-the-complementary-frequencies)
in $A_\chi$. For the term $(\mu_{>V}*1)*\Lambda_{>V}$, group the
two factors into dyadic blocks, denoting the longer scale by $H$ and
the shorter by $J$. Then

$$
 HJ\asymp P,\qquad H\gg P^{1/2},\qquad J\gg P^{1/4}.
$$

Separate $w$ by its absolutely integrable Mellin transform. For any
resulting frequency shift, the two sums $A(t),B(t)$ of lengths
$O(H),O(J)$ have coefficients bounded by $P^{o(1)}$. Uniformly
in that shift,

$$
 \int_{-T}^T|A|^2\ll H^2P^{o(1)},\qquad
 \int_{-T}^T|B|^4\ll J^4P^{o(1)} .
$$

The usual diagonal and harmonic sum bound for a polynomial of
scale $H$ is $(T+H)H P^{o(1)}$. Apply it also to $B^2$, whose
coefficients remain $P^{o(1)}$ by the divisor bound, with scale $J^2$.
Both $H$ and $J^2$ exceed $T$ for large $P$. On $\mathcal F$,
$\int v|M|^4\le P^{-2\kappa+o(1)}$ by (3). Hölder with exponents
$2,4,4$ against $v(t)dt$ therefore bounds the contribution to (4)
after division by $P$ by $O(bP^{-\kappa/2+o(1)})$, including all
characters and blocks.

The two initial convolutions have the form of (6) in the same
argument, with $m\le P^{1/2}$, $N=P/m$, and inner factor
$L(n)=1$ or $\log n$. For nonprincipal inducers use that argument
unchanged on the whole frequency line. The interval length scale
$bN\ge P^{1/2-u_+}$ permits the
[interval character estimate](simultaneous-all.md#4-uniformity-in-the-interval-origin)
after Mellin inversion. The cost is $O(bP^{-c_1+o(1)})$ for a fixed
$c_1>0$. Subtracting $\mathcal E$ costs at most
$O(bP^{-c_2+o(1)}\int_{\mathcal E} v)$ for a fixed $c_2>0$.
For the primitive inducer on scale $N\ge P^{1/2}$ use the interval
estimate and partial summation up to a sufficiently small fixed power
of $P$ in $|t|$, then
[twisted differencing (2)](twisted.md#1-twisted-sums-at-polynomial-heights)
and partial summation against $L(n)w(n/N)$. Thus $c_2$ is independent
of $\eta,\kappa$ and works throughout $|t|\le P^{4/5}$.

For the principal inducer use higher-order summation to compare
the inner sum over $n$ with its integral. For each fixed integer
$j\ge2$, the smooth compactly supported summand
$L(y)w(y/N)(y/N)^{it}$ has $j$th derivative of absolute integral
$O_j(N\log P\,((1+T)/N)^j)$. The sum minus the integral is bounded
by a constant times this quantity by Poisson summation and $j$
integrations by parts at each nonzero frequency. The integral itself
is $O_j(N\log P\,(1+|t|)^{-j})$. Since $T/N\le P^{\tau-1/2}$
and $|t|>P^\eta$ on $\mathcal F$, these terms save any fixed power
by choosing $j$ large. The remaining Vaughan term $\Lambda_{\le V}$
vanishes on the support of $w$.

Take $0<\eta<\tau$ and $\kappa>0$ with
$\max(\eta,2\kappa)<\min(s_0,c_2)$. All fixed power savings dominate
$h$ and $1/\omega$. This proves (1) by choosing the phases $a_j$
to align the errors.

## 5. Variable endpoints and weights

For $x_j\asymp P$ the exceptional factors differ from $D_E$ by
$O(\delta_1 P^{-\delta_1})=O_a(D_E/\log P)$. In (1) we can therefore
use $D_E$ with error $o(bD_E)$. We may replace $\log p$ by $\log P$
at this precision using (1) also with a fixed nonnegative smooth
majorant of $|f|$.

For any fixed $\epsilon>0$ use a finite mesh and smooth upper and lower
approximations to the intervals in $[-B,B]$ with integrals differing
by at most $\epsilon$. The same finite list works for all $j$ and
all endpoint conventions, including singletons and empty intervals.
The supremum in (2) is at most $\epsilon$ plus the sum of the
normalized absolute errors for that list. Apply (1) and then let
$\epsilon$ tend to zero. This proves (2). The same conclusion holds
for tests of uniformly bounded size and total variation supported on
$[-B,B]$, even when the test is chosen separately at each center.
Indeed a step function is a linear combination of interval indicators
with sum of absolute coefficients bounded by its supremum norm plus
its total variation, by taking successive differences from left to
right. Approximate a bounded-variation function uniformly by such
steps, allowing singleton cells, with no increase in either bound.

## 6. Lengths above the one-fifth power

**Extension.** Both (1) and (2) remain true for
$0<u_-\le u_+<4/5$. Use the exceptional zero convention at height
exponent $4/5$. The weighted second-moment condition (3) for every
choice of coefficients suffices in place of the occupancy bound.

Fix $\max(3/4,u_+)<\tau<4/5$ and $T=P^\tau$. Use the near-one
estimate at height $2P^{4/5}$ and take $0<s_0<1/5$ in Section 3.
Use $c_2$ from Section 4, chosen for $|t|\le P^{4/5}$.
Fix $\eta,\kappa>0$ satisfying $\max(\eta,2\kappa)<\min(c_2,s_0)$.

The proof on $\mathcal E$ in Section 3 is unchanged since
$1-\tau>s_0$. For the conversion to primes in (4) we improve the
crude count there. For $j$ fixed and exponent $\ell\ge2$, the
number of integers $m$ with $m^\ell$ in the support of
$g(\cdot/x_j)$ is $O(1+b P^{1/\ell})$ by taking roots. There are
$O(\log P)$ possible exponents. Thus the normalized prime-power and
Euler-factor cost is $O(P^{o(1)}(P^{-1}+bP^{-1/2}))=o(b\omega)$,
even at a single center.

On $\mathcal F$ use Vaughan's identity with $V=P^{1/5}$. In
the first two convolutions of Section 4, keep as Type I just the
terms with $m\le V$ in the outer sum. Then $N=P/m\ge P^{4/5}$,
so $N/T$ and $bN$ both exceed a fixed power of $P$. The same
proof applies. For $V<m\le V^2$ in the second convolution the
free variable has scale at least $P^{3/5}$. Treat this portion
together with the last convolution as Type II. The term
$\Lambda_{\le V}$ vanishes.

### Two polynomials

After dyadic splitting and Mellin separation of $w$, the two
normalized polynomials in a Type II term have the form

$$
 A_i(t)=H_i^{-1}\sum_{n\asymp H_i} c_{i,n} n^{it},\qquad
 |c_{i,n}|\le P^{o(1)},\qquad H_i\gg P^{1/5},\qquad H_1 H_2\asymp P.
$$

Coefficients include the common frequency shift as a phase.
It suffices to save a fixed power in
$\int_{\mathcal F} v|M A_1 A_2|\,dt$.
Write $H_i=P^{\alpha_i}$, sorting the exponents as $x\ge y$.
In the exponent comparisons we pass to limits on a subsequence,
so $x+y=1$ and $y\ge1/5$.

Split each amplitude dyadically, discarding values below $P^{-2}$
at negligible cost. Consider one common set on which
$|A_i|\asymp P^{-v_i}$ of measure $P^\beta$. For
$\beta\le\kappa/2$ use $|M|\le P^{-\kappa}$, $v\le1$ and the
trivial bounds. Otherwise, by (3), its contribution is at most

$$
 P^{\beta/2-v_1-v_2+o(1)} .                                    \tag{5}
$$

We show $v_1+v_2>\beta/2$ in every limiting configuration with
$\kappa/2\le\beta\le\tau$. This gives a uniform fixed power saving.
Indeed if none existed, we could choose a sequence of such blocks
and amplitude bins with contributions at least $P^{-o(1)}$ and
pass to a subsequence on which all the bounded exponents converge.

The second moment of $A_i^m$, by the divisor bound as in Section 4,
gives
$2m v_i\ge\beta-\max(0,\tau-m\alpha_i)$ for every fixed
integer $m\ge1$. In particular $v_i\ge\beta/8$ for each $i$.
This proves the claim whenever at least one $v_i\ge\beta/2$.

Suppose then that both $v_i<\beta/2$. The
[large-value bounds (8)](general-windows.md#6-three-groups-up-to-the-exponent-1330)
for arbitrary coefficients, from
[Guth and Maynard, Theorem 1.1 and (1.1)](https://arxiv.org/pdf/2405.20552#page=1),
give

$$
 \begin{aligned}
  2v_i&\ge\beta+\alpha_i-\tau,\\
  6v_i&\ge\beta+2\alpha_i-\tau,\\
  4v_i&\ge\beta+\min(2\alpha_i/5,8\alpha_i/5-\tau).
 \end{aligned}                                               \tag{6}
$$

Indeed a maximal 1-separated subset has size at least a constant
times the measure. Divide the coefficients by their common
$P^{o(1)}$ bound, split boundedly many dyadic intervals if needed
and translate time into $[0,2T]$. The threshold in their notation
is $H_i P^{-v_i-o(1)}$. The first term in both large-value
estimates is negligible by $2v_i<\beta$.

* If $x\le5\tau/6$, adding the last inequalities gives
  $4(v_1+v_2)\ge2\beta+8/5-2\tau>2\beta$.
* If $x>5\tau/6$, the first inequality forces $x<\tau$.
  Weight the first two inequalities for this larger scale by
  $2x-\tau$ and $\tau-x$, respectively. This gives
  $(4\tau-2x)v_1\ge x\beta$, so $v_1>5\beta/14$.
  If $y\ge\tau/3$ the moment with $m=3$ gives $v_2\ge\beta/6$,
  which suffices. Otherwise
  $x>1-\tau/3>11\tau/12$, so $v_1>11\beta/26$ and the bound
  $v_2\ge\beta/8$ suffices.

This proves the saving in (5). Summing over the blocks and characters
and integrating the Mellin transform of $w$ completes (1). Section 5
gives (2) and the bounded-variation version.

### What the exponent inequalities imply

The [Lean file](../../../lean/GrossCrossings/Directional/SpacedCenters.lean)
checks the comparison of limiting exponents. The moment and large-value
estimates are inputs. More precisely, for $\beta\ge0$ the preceding
cases give

$$
 v_1+v_2-\beta/2 \ \ge\
 \min\left(\frac{\beta}{42},\frac{4/5-\tau}{2}\right).
$$

The fraction $1/42$ is $5/14+1/6-1/2$. For $\beta\ge\kappa/2$
this gives the saving $\min(\kappa/84,(4/5-\tau)/2)$ in the
limiting exponent of (5). For smaller $\beta$ the pointwise
bound on $M$ gives at least the same saving. These are the
statements `exponent_margin` and `uniform_saving`.

At $\tau=4/5$, take $x=y=\beta=1/2$ and $v_1=v_2=1/8$.
These numbers satisfy the input inequalities with
$v_1+v_2=\beta/2$, as checked by `endpoint_example`.
Thus those inequalities alone cannot force a strict saving
at the endpoint. This example concerns the estimates only.
It does not exhibit a failure of the prime asymptotic.

The interval exponent $1/5$ is sufficient here, with no claim of
optimality. For ordinary primes without the growing coset constraint,
[Guth and Maynard, Corollary 1.4](https://arxiv.org/pdf/2405.20552#page=2)
reaches lengths above the $2/15$ power at almost all integer centers.
