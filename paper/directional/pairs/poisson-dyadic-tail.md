# Dyadic jumps in the unweighted tail of the sign count

At a central power of two, raising the hit threshold by **one** removes
asymptotically all of the tail. Inside the same dyadic band, raising it
by one removes a vanishing fraction. Both assertions concern the
probability of the event when the experiment is run once. The
[earlier shape law](poisson-window-shape.md) samples with the number of
ordered tuples as weight.

## 1. Experiment and result

Take a Haar random area-one planar lattice. Given its shape, take
independent uniform torus points of exact orders $p_1,\ldots,p_m$,
where **here** $p_1=3,p_2=5,\ldots$ are the odd primes in order. Allow
a common translation of order dividing two, independent of the inputs
given the shape. A label is a sign vector up to simultaneous reversal.
Let $Y=Y_x$ count the labels for which the translated signed sum is
within distance $u$ of zero, including the boundary. Write
$$
 M=2^{m-1},\qquad 1/2\le x\le2,\qquad u=\sqrt{x/(\pi M)},\qquad z=s/u,
$$
where $s$ is the shortest nonzero lattice length. The unit test has $x=1$.
All logarithms without a base are natural.

Take integer pairs $m,r\to\infty$ satisfying
$$
 w=2^{r-1},\qquad \frac{w}{m\log m}\longrightarrow d_*,
 \qquad (1+d_*)\log(1+d_*)-d_*\log d_*=\log2 .
$$
This includes the first rounded window with $T\asymp1$ below.
In a reduced basis with the shortest direction horizontal, let $J$ consist
of the inputs with zero second basis coordinate modulo one, and put
$j=|J|$. Fix any measurable tie convention for the basis. Define
$$
 b_j=[t^j]\prod_{i=1}^m\frac{p_i+t}{p_i+1},\qquad
 P=\prod_i\frac{p_i+w}{p_i+1},\qquad T=P/M,\qquad q_j=w^j b_j/P .
$$
Thus $b_j$ gives the actual law of the free-sign count, and $q_j$ is an
auxiliary law used only in the calculation. Set
$$
 \beta_i=\frac{w}{p_i+w},\qquad A=\sum_i\beta_i,\qquad
 V=\sum_i\beta_i(1-\beta_i),\qquad
 L_k=\frac6{\pi^2}\frac{b_k}{M2^k}=\frac6{\pi^2}Tq_k2^{-rk}.
$$

**Theorem.** Fix $C>0$. Uniformly over the shift laws, $x$ above and
integers
$$
 |k-A|\le C\sqrt V,\qquad 2^{k-1}< n\le2^k,\qquad \tau=n/2^k,
$$
the ordinary probability satisfies
$$
 \Pr(Y\ge n)=(1+o(1))\,x^2\tau^{-3}L_k.                     \tag{1}
$$
In particular
$$
 \frac{\Pr(Y\ge2^k+1)}{\Pr(Y\ge2^k)}
 \sim 8\,2^{-r}=\frac4w,\qquad
 \Pr(Y=2^k\mid Y\ge2^k)\longrightarrow1 .                   \tag{2}
$$
If $2^{k-1}<n<2^k$, the ratio at $n+1$ and $n$ tends to one uniformly.

Given $Y\ge n$, the conditional distribution of $\tau z$ approaches
the distribution function
$$
 F(a)=\int_0^{\min(a,2)}\frac2\pi v^2\sqrt{1-v^2/4}\,dv
 \quad (a\ge0),\qquad F(\infty)=1 .
$$
With conditional probability tending to one, $j=k$ and exactly one
vertical fiber passes the vertical test. All hits then lie in it.

**Finite sum with an exponential remainder.** For some $c>0$,
uniformly also in $0\le a\le\infty$,
$$
 \frac{\Pr(Y\ge n,\ \tau z\le a)}{x^2\tau^{-3}L_k}
  =\sum_{d=0}^{m-k}\left(\frac4w\right)^d
        \frac{q_{k+d}}{q_k} F(a/2^d)+O(e^{-cm}).                \tag{3}
$$
The error is measured on the scale of the whole tail, including at
cutoffs where the main term vanishes. In particular,
$$
 \Pr(Y=2^k,\ z\le a)=x^2 L_k\big(F(a)+O(e^{-cm})\big).          \tag{4}
$$
The reason for the factor $4$ is geometric. Adding a free sign halves
the number of fibers and doubles the allowed length scale, giving
$2^3/2$ before the change in the probability of the free-sign count.

**Restricted version.** Already the local argument gives
$$
 \Pr(Y\ge n,\ j=k,\ z\le4,\ \tau z\le a)
   =x^2\tau^{-3}L_k\big(F(a)+O(e^{-cm})\big).                 \tag{5}
$$
This version uses neither the ordinary-region moment bound nor the
estimate for tuples meeting several fibers. The bound $4$ is fixed
even when $\tau$ decreases to $1/2$.

These are paper results in the planar experiment. The proof below
specifies the earlier paper inputs. No simultaneous arithmetic limit,
uniform sampling of pairs of maximal orders, or end-to-end Lean
verification is used or asserted.

## 2. The free-sign scale and a local limit estimate

For each input its two numerator coordinates modulo $p_i$ are uniform
on the $p_i^2-1$ nonzero pairs. Exactly $p_i-1$ pairs have second
coordinate zero. Hence the membership indicators in $J$ are independent
with probabilities $1/(p_i+1)$, even after fixing shape and shift.
In particular $J$ is independent of the shape. Tilting by $w^j/P$
changes these probabilities to $\beta_i$ and keeps independence.

The prime number theorem and Riemann sums give
$$
 \frac Am\to\theta=\int_0^1\frac{d_*}{t+d_*}\,dt
 =\log2-\log(1+d_*)\in(0,1),\qquad
 \frac Vm\to\int_0^1\frac{td_*}{(t+d_*)^2}\,dt>0 .
$$
Indeed $p_i/(m\log m)$ approaches $i/m$ uniformly away from $i/m=0$,
and the summands are bounded. Also $\log T=o(m)$. For this last
claim the mean of $\log(1+w/p_i)$ tends to
$\int_0^1\log(1+d_*/t)\,dt=\log2$. The first $\sqrt m$ terms
cost $O(\sqrt m\log m)$ and for the rest $p_i\gg i\log m$,
giving the integrable majorant $\log(1+C_0/t)$ for a constant $C_0$.
The mean of $\log(1+1/p_i)$ tends to zero. Thus the proof needs no
positive constant lower bound for $T$.

Here is the local limit argument. Let $\varphi$ be the characteristic
function of the centered sum of the tilted indicators. Multiplying
the individual squared moduli gives
$$
 |\varphi(t)|^2=\prod_i(1-4\beta_i(1-\beta_i)\sin^2(t/2))
 \le e^{-4V\sin^2(t/2)} .
$$
For a Bernoulli variable of mean $\beta$ its centered absolute third
moment is at most $\beta(1-\beta)$. Taylor expansion of each centered
factor, then of its logarithm near one, gives
$\log\varphi(t)=-Vt^2/2+O(V|t|^3)$ for sufficiently small $|t|$,
uniformly in the probabilities. After $t=v/\sqrt V$, extend the
integrand $\varphi(v/\sqrt V)$ by zero outside $|v|\le\pi\sqrt V$.
It converges in $L^1(\mathbb R)$ to $e^{-v^2/2}$ by domination by
$e^{-2v^2/\pi^2}$. Fourier inversion now gives
$$
 \sup_j\left|\sqrt V q_j-\frac{1}{\sqrt{2\pi}}
                    e^{-(j-A)^2/(2V)}\right|\to0 .
$$
The phases in the inversion integral have modulus one, giving the
uniformity. In our range, also with $k$ replaced by $k+1$ after
increasing $C$ by one,
$$
 k/m\to\theta,\quad q_k\asymp_C m^{-1/2},\quad
 q_{k+1}/q_k\to1,\quad
 b_j/b_k=w^{k-j}q_j/q_k\ll_C w^{k-j}\quad(0\le j\le m).        \tag{6}
$$

## 3. Three inputs and their ranges

We explain the two global bounds first. They concern positive counts.
In particular we never estimate a rare event by subtracting two
order-one factorial moments.

**A. Ordinary shapes.** It suffices that
$$
 \mathbb E\big[(Y)_{r+1}\mathbf1_{s\ge M^{-1/8}}\big]
       \le \exp(o(m)),                                       \tag{7}
$$
where $(Y)_h=Y(Y-1)\cdots(Y-h+1)$. Here is a derivation using just
the frequency count behind the
[ordinary-region argument](poisson-inner-window.md#2-shape-and-frequency-bookkeeping).
At order $h=r+1$ we have $h/\log m\to1/\log2$ but
$2^{h-1}/(m\log m)\to2d_*$. The critical whole-surface formula at
order $h$ would therefore be inapplicable.

Fix the shape and a sign matrix of $h$ rows with columns $c_i$.
For the grid bound use the relation lattice
$\mathcal L=\{v\in\mathbb Z^h:p_i\mid v^tc_i\ \forall i\}$.
Take the [scalar cutoffs](poisson-multiscale.md#4-the-gain-from-the-successive-minima)
$K_1=\lfloor s/(16u)\rfloor$, $K_2=\lfloor1/(8us)\rfloor$
and round $K_2$ up to a power of two $H$ allowing equality.
Here $K_1K_2\asymp M$, $K_1\gg M^{3/8}$, $H\ll M^{5/8}$ and
$H^{1/2}\le K_1\le H$ for large $m$. The last upper bound uses
$s^2\le2/\sqrt3$. Thus $\log H\le(2\log2/3)m$ eventually.

Write $l$ for the number of sup-norm successive minima
$\lambda_i\le H$ of $\mathcal L$, $e=h-l$ and $D=\prod_{i\le l}\lambda_i$.
Replacing primitive inputs by full grids costs at most $\zeta(2)$.
The scalar kernels in the cited argument have Fourier coefficients
bounded by $1/K_i$ and are bounded below by an absolute positive
constant on the necessary intervals for a hit. Only relation
frequencies survive, with the fixed translation giving phases of
modulus one. Subdivision modulo powers of two at $H$ bounds the
second frequency list by $(4H)^l/D$. The same subdivision at $K_1$
bounds the first by
$$
 (4K_1)^l\Big/\prod_{i\le l}\min(K_1,\lambda_i)
       \le (4K_1)^l D^{-1/2}.
$$
For minima above $K_1$ the missing dimensions cost at most the
displayed bound. Thus the hit probability is at most
$\exp(o(m))M^{-e}D^{-3/2}$, the
[intermediate saving](poisson-subcritical.md#2-reduction-to-a-uniform-upper-bound).

For clarity, the counting input is
[the prefix estimate (9)](poisson-critical.md#3-prefix-counts-with-few-recorded-positions).
Take its parameter $a_0=5/(4\log2)$, so $h\le\lfloor a_0\log m\rfloor$
eventually, and its mesh parameter $\xi=1/40$. The required strict
inequalities with saving $3/2$ are
$a_0\log2\,(1+\xi)<3/2$ and $a_0\log2\,(1/2+4\xi)<1$.
That estimate counts all sign matrices for each fixed list of
dimensions. With the lower rounded product $1\le D_0\le D$ of
its equation (6), the count is at most
$$
 2^{em}\exp\big((a_0(1+\xi)\log2+o(1))\log D_0+o(m)\big).
$$
It only uses the dimension records, the pairwise coprime orders,
$h\le a_0\log m$ and $\log H=O(m)$ here. Multiplication by the
frequency bound absorbs the product since the coefficient is
strictly below $3/2$ and $2^{em}M^{-e}=2^e$. Rank zero also follows
immediately by counting at most $2^{hm}$ matrices. There are
$\exp(o(m))$ dimension lists. Summing and integrating proves (7),
even allowing repetitions for this upper bound. This avoids needing
the sharper ordinary-region sieve at the shifted order.

**B. The rest of the cusp.** Fix $\varepsilon>0$ and put
$Z=\exp(\varepsilon m)$. By the
[normal direction proposition](poisson-normal.md#1-statement)
the expected number of ordered distinct $r$-tuples of hits with
$s<M^{-1/8}$ and either $z>Z$ or more than one vertical fiber
is $O(e^{-c_\varepsilon m})$. This is the original order $r$.
The proposition allows all pairwise coprime exact orders at least
three, a conditionally independent common two-torsion shift and
$1/2\le x\le2$. Its larger radius $ru$ is a frequency parameter
only. We use its integrated count, without conditioning on $J$.

**C. Local estimates.** Fix $0<\delta<\min(\theta,1-\theta)/4$.
Use a reduced basis $(s,0),(\gamma s,1/s)$. Write $(a_i,b_i')$
for the input coordinates modulo one and $(t_1,t_2)$ for the
common shift. For $j<m$ fix one representative of each external
sign row on $J^c$ up to reversal by making its first sign positive.
There are $R_j=M/2^j$ such rows. Each row gives a fiber of $2^j$
labels. Indeed equality of two vertical coordinates after choosing
orientations forces each individual signed difference to vanish
by coprimality. Since $2t_2=0$, changing orientation takes care of
equality up to sign. Every external $2b_i'$ is nonzero.
For $j=m$ there is a single fiber of size $M$.

Let $v$ be the centered vertical coordinate of one representative,
including $t_2$. Whenever $us<1/2$ the vertical test is $|v|\le us$.
On passing it set $y=v/(us)$. The normalized horizontal coordinate
is translated by the fixed shift, external horizontal sum and
$\gamma v$. The fraction $X$ of the $2^j$ labels hitting the disk
is the fraction of internal signed sums in a translated closed arc of
length
$$
 \ell(z,y)=\min(1,2\sqrt{1-y^2}/z).
$$
Put $X=0$ on failure of the vertical test. If $\ell=1$, then $X=1$
exactly, also at equality of the horizontal diameter and period.

For $\delta m\le j\le(1-\delta)m$, the following hold uniformly.

* Given $J$, shape and shift, $v$ has arc discrepancy
  $\Delta\le e^{-c_0m\log m}$ by
  [the conditional arc lemma](poisson-fiber-inputs.md#2-conditional-arc-estimates).
  This includes closed arcs and singletons. The external vertical
  inputs are still random here.
* Fix also **all** external inputs. On a vertical pass,
  $\mathbb E|X-\ell|\ll e^{-c_H m}$ over the internal horizontal
  inputs by [horizontal concentration (3)](poisson-fiber-law.md#4-horizontal-concentration-inside-a-fiber).
  Indeed the two moment estimates there give exponentially small
  $\mathbb E(X-\ell)^2$, and Cauchy–Schwarz gives this bound
  with a smaller exponent. The internal vertical inputs vanish.
  No independence of the horizontal and vertical coordinates outside
  $J$ is needed.

For the Haar shape, $s$ has density $6s/\pi$ below one, as follows
by using height $1/s^2>1$ and width one in the modular domain with
density $3\,d\gamma\,d(\mathrm{height})/(\pi\,\mathrm{height}^2)$.
The bounds above are uniform in shear and shift. In integrating
conditional probabilities we can therefore use this density even if
the shift law varies with the shape.

## 4. Two external rows cannot often pass together

Take $\varepsilon$ sufficiently small that
$$
 \varepsilon<3\log2/8,\qquad 4\varepsilon<\theta\log2,\qquad
 3\varepsilon<c_H/2 .
$$
Then $uZ<M^{-1/8}$ and $2u^2Z<1/2$ eventually. Throughout the
calculation on $z\le Z$ we include the upper endpoint.

Fix $J$ with $j<m$. For distinct representative rows, split $J^c$
into the agreement and disagreement sets. Both are nonempty, since
we fixed the first external sign. If both pass the vertical test,
adding and subtracting their coordinates gives
$$
 \left\|2\sum_{i\in I}\sigma_i b_i'\right\|_{\mathbb R/\mathbb Z}
        \le2us
$$
on each set $I$, with signs from the first row. The common shift
disappears. Conditional on $J$, each external vertical numerator is
uniform on the nonzero residues at its odd prime, independently of
the others. The Chinese remainder theorem identifies the doubled sum
with a uniform unit modulo $D_I=\prod_{i\in I}p_i$, divided by $D_I$.
In particular zero is impossible. At most $2\lfloor2usD_I\rfloor$
residues can pass. This bound has **no additive one**, even for a
set consisting of a single index. The two sums are independent. Their
joint test, and hence the two-row event, has probability at most
$$
 16(us)^2\prod_{i\notin J}(1-1/p_i)^{-1}\le16(us)^2(m+1),
$$
using $p_i\ge i+1$.

Let $H_v$ be the number of vertically passing rows. Integrate the pair
bound over $s\le uZ$ and use $R_j^2$ as an upper bound for the number
of pairs. This gives
$$
 \mathbb E\left[\mathbf1_{z\le Z}\binom{H_v}{2}\ \middle|\ J\right]
  \ll m R_j^2 u^6 Z^4\ll\frac{m Z^4}{M2^{2j}}.                 \tag{8}
$$
The same bound controls the probability of at least two passing rows.
If $H_n$ counts rows individually contributing at least $n$ hits, then
$$
 \big|\mathbf1_{Y\ge n}-H_n\big|\le\binom{H_v}{2}.
$$
Indeed for at most one passing row the two counts agree. With at least
two, the loss when none reaches $n$ is at most one and the excess
otherwise is at most $H_v-1$. This pointwise comparison also permits
any extra cutoff on $z$.

Multiply (8) by $b_j$ and sum for $k-1\le j<m$. Relative to $L_k$,
(6) bounds the result by
$$
 O_C\left(mZ^4\,2^{-k}\sum_{d=-1}^{m-1-k}(4w)^{-d}\right)
     =O_C(mwZ^4\,2^{-k})=O(e^{-cm}).                          \tag{9}
$$
Here and below the positive constant $c$ may decrease. In particular
$j=k-1$ is negligible despite the possibility that a single row falls
short by just one hit.

## 5. One row at an inclusive threshold

Choose $\lambda>0$ so small that
$$
 \lambda<\varepsilon,\qquad
 5\lambda+3\varepsilon<c_H,\qquad
 \lambda<(1-\theta)\log2/4 .
$$
Put $D_m=\lfloor\lambda m/\log2\rfloor$ and $\eta=e^{-5\lambda m}$.
For $j=k+d$ with $0\le d\le D_m$, both $j$ and $m-j$ exceed
$\delta m$ eventually. A row reaches $n$ if $X\ge t$, where
$$
 t=\tau2^{-d}\in[\tfrac12 e^{-\lambda m},1].
$$
We derive a uniform estimate given the set $J$ for one fixed row.

On a vertical pass use the upper test $\ell\ge t-\eta$ and the
lower test $\ell\ge\min(1,t+\eta)$. Outside $|X-\ell|\ge\eta$ these
sandwich the event $X\ge t$. When the lower test is capped at one,
the exact implication $\ell=1\Rightarrow X=1$ applies even without
the deviation bound. By C and Markov's inequality each comparison
costs at most $O(e^{-c_Hm}/\eta)$ conditional on the external data
on a pass. After averaging those data the cost is at most
$$
 O\big((2us+\Delta)e^{-c_H m}/\eta\big).
$$
It is essential that the horizontal error carries the vertical pass
probability.

For a test $\ell\ge h$ with $0<h\le1$ on a vertical pass, the
permitted vertical arc has length $2us\sqrt{(1-h^2z^2/4)_+}$.
For $hz>2$ the test is empty, and for $hz=2$ it is a singleton.
Thus the vertical probability differs from this length by at most
$\Delta$. With any cutoff $0\le B\le Z$, integration against
$6s\,ds/\pi$ gives the main term
$$
 \frac{12u^4}{\pi}\int_0^B z^2\sqrt{(1-h^2 z^2/4)_+}\,dz
       =6u^4 h^{-3}F(hB).                                    \tag{10}
$$
The substitution $v=hz$ gives this equality, and $v=2\sin t'$
gives $F(2)=1$. The total comparison error for either test is
$$
 \ll u^4 Z^3e^{-c_Hm}/\eta
        +u^2Z^2\Delta(1+e^{-c_Hm}/\eta)
   \ll u^4e^{-cm}.
$$
Here $u^{-2}=O(M)$ is harmless against the superexponential discrepancy.

Returning from either $h$ to $t$ in (10) changes its value by at most
$6u^4|h^{-3}-t^{-3}|$. Indeed the integrands are ordered for every
$z$, so the difference up to $B$ is bounded by the difference up to
infinity. Since $h\ge t/2$ eventually, this costs
$O(u^4\eta t^{-4})=O(u^4e^{-\lambda m})$. Consequently
$$
 \Pr(X\ge t,\ z\le B\mid J)
    =6u^4 t^{-3}F(tB)+O(u^4e^{-cm}).                          \tag{11}
$$
In particular for $B=\min(Z,a/\tau)$ one has $F(tB)=F(a/2^d)$,
since $tZ\ge2$ eventually throughout this range. The same statement
holds for $a=\infty$.

**Proof of (5).** Use only $d=0$ and $B=\min(4,a/\tau)$ in (11).
Here $4\tau\ge2$, so $F(tB)=F(a)$. Multiply by $b_k R_k$ and use
(8) or (9) for the overcount and the possibility of several rows
adding to $n$. Since $6u^4 b_k R_k=x^2 L_k$, this proves (5).
Only the local input C, the free-sign calculation and the two-row
bound entered this proof.

## 6. Summing the bands and discarding the complement

We measure all errors against $L_k$. For $h=r,r+1$,
$(n)_h/n^h=1+O(h^2/n)$ uniformly since $k/m\to\theta>0$.
By (7) and Markov's inequality the ordinary part of the tail,
divided by $L_k$, is at most
$$
 \exp(o(m))\frac{2^{r+1-k}}{Tq_k}=O(e^{-cm}).
$$
Input B gives for the cusp with $z>Z$, on the same scale, at most
$$
 O\left(e^{-c_\varepsilon m}\frac{2^r}{Tq_k}\right)=O(e^{-cm}).
$$
Both estimates use $2^r=O(m\log m)$, (6) and $\log T=o(m)$.

On $z\le Z$ and $j\le k-2$, no fiber holds more than $2^{k-2}<n/2$
hits. If $Y\ge n$, at most a fraction $2^{1-r}$ of all ordered
distinct $r$-tuples of hits belong to just one fiber. After any first
hit, at each subsequent draw without replacement the fraction still
in that fiber is at most $1/2$ if all previous draws were in it.
Thus at least $(n)_r/2$ tuples meet different fibers. The same
estimate from B applies up to a factor two. It is here that a
mixed-tuple estimate suffices. For $j=k-1$ it would lose too much
when the second row contributes only one hit. That case was dealt
with by (9).

For $d>D_m$ the entire probability of $j=k+d$, regardless of shape
or hits, suffices. Indeed
$$
 \frac{1}{L_k}\sum_{d=D_m+1}^{m-k} b_{k+d}
  \ll_C M2^k\sum_{d>D_m}w^{-d}=\exp(-\Omega(m\log m)).
$$
This includes $j=m$. In particular the exceptional all-free fiber
has never been counted as $2^m$ distinct labels.

For $0\le d\le D_m$, (9) allows summing the one-row probabilities
(11) with $B=\min(Z,a/\tau)$. Average over $J$ at fixed $j=k+d$
and multiply by $b_j R_j$. The main term is exactly
$$
 6u^4 b_j R_j(\tau2^{-d})^{-3} F(a/2^d)
   =x^2\tau^{-3}L_k\left(\frac4w\right)^d
         \frac{q_{k+d}}{q_k}F(a/2^d).
$$
The sum of the errors in (11) is $O(L_k e^{-cm})$ because
$\sum_{d=0}^{D_m}b_{k+d}R_{k+d}\ll_C b_kR_k$ by (6).
Extending the displayed main terms to the finite endpoint $m-k$
costs at most $O_C(\sum_{d>D_m}(4/w)^d)$ on the normalized scale,
again superexponentially small. The endpoint term is included by
this bound alone. This proves (3), including cutoffs below the upper
edge of the cusp.

## 7. Consequences at and between the jumps

The $d=0$ term in (3) is $F(a)$, while the sum over $d\ge1$ is
$O_C(1/w)$ by (6). Taking $a=\infty$ proves (1), and dividing by
the total gives the conditional shape law uniformly in $a$.
Equation (5) accounts for asymptotically all of this probability.
Together with (8) at $j=k$, it proves the assertion about one
vertically passing row. For $n$ and $n+1$ in the same band, (1)
gives the ratio $(1+1/n)^{-3}(1+o(1))$.

For the step at $2^k$, the position of $2^k+1$ in the next band is
$\tau'=(1+2^{-k})/2$. Thus the ratio from (1) is
$$
 (1+o(1))\,(\tau')^{-3} 2^{-r}\frac{q_{k+1}}{q_k}
       \sim 8\,2^{-r}.
$$
This proves (2). To see the sharper atom formula (4), keep the
**same** cutoff $z\le a$ in the two applications of (3). In units
of $x^2 L_k$ the second tail then has main term
$$
 (1+2^{-k})^{-3}\sum_{d=1}^{m-k}
       \left(\frac4w\right)^d\frac{q_{k+d}}{q_k}
       F\big((1+2^{-k})a/2^d\big).
$$
Here the upper index in the next band was $m-(k+1)$ before
reindexing. Replacing $1+2^{-k}$ by one costs $O(2^{-k})$ uniformly
because $vF'(v)$ is bounded on the positive axis and $F$ is constant
above two. Both normalized errors are exponentially small, since
$L_{k+1}/L_k=O(2^{-r})$. Subtraction cancels every term except $F(a)$,
proving (4).

## 8. Moving beyond the central standard deviations

The same conclusions hold for **every sequence** $k/m\to\theta$.
In particular the distance from $A$ can be much larger than $\sqrt V$.
The errors are uniform in $n,x,a$ and the shift laws as above, and
in $|k/m-\theta|\le\epsilon_m$ for any fixed sequence $\epsilon_m\to0$.
The probabilities in (1)–(5) still use the original integer $r$.

For real $v>0$ define $P(v),q_j(v),A(v),V(v)$ by replacing $w$
by $v$ in §1. Choose $w'>0$ with $A(w')=k$, which is possible
uniquely for $0<k<m$ by strict monotonicity and the two endpoint
limits. For each fixed $b>0$ the limit of $A(bw)/m$ is
$\int_0^1 bd_* /(t+bd_*)\,dt$, strictly increasing in $b$ and
equal to $\theta$ at one. Bracketing with $b=1\pm\xi$ for each
$0<\xi<1$ gives $w'/w\to1$. In particular $V(w')/m$ has the same
positive limit as $V/m$. The Fourier argument at the new tilt gives
$$
 q_k(w')\asymp m^{-1/2},\qquad
 q_{k+1}(w')/q_k(w')\to1,\qquad \sup_j q_j(w')\ll m^{-1/2}.
$$
Since $d\log P(v)/d\log v=A(v)\le m$,
$$
 q_k(w)=q_k(w')(w/w')^k P(w')/P(w)=\exp(-o(m)).
$$
For every $-k\le d\le m-k$ one has
$$
 \frac{q_{k+d}(w)}{q_k(w)}
    =(w/w')^d\frac{q_{k+d}(w')}{q_k(w')}
    \ll(w/w')^d .
$$
In particular the ratio at $d=1$ still tends to one. In all sums
bounding errors, $b_{k+d}/b_k\ll(w')^{-d}$ now replaces (6), so the
geometric majorants simply use $w'$ in place of $w$. The denominators
in the two global estimates only require $1/(Tq_k)=\exp(o(m))$.
All choices of $\delta,\varepsilon,\lambda$ retain strict slack.
This proves the extension without applying a factorial-moment
estimate at a nonintegral order. Uniformity on shrinking strips also
follows by choosing a violating sequence if any uniform bound fails.
