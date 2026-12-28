# Short partner windows on individual numerator grids

The [explicit Lean estimate](formal-v22.md#2-the-partner-grid)
now includes the coprime count and both Möbius ranges on a fixed
grid. The guide separates the finite estimates from the asymptotic
inputs used for the source weights.

We extend the [weighted density formula](weighted-partners-v21.md#1-density-formula)
to $2/3\le\beta\le6/7$ and shorter windows, retaining **all**
multiplicities on both sides. The central estimate is on each
individual grid modulo $D$. It uses the proximity of the two
determinants before estimating the Fourier frequencies.

## 1. Statement

Use the same fixed box of positive volume, parity and nonzero
nonnegative smooth test as in the [full-denominator estimate](absolute-v21.md#2-a-large-set-of-full-denominators).
Write
$$
 h\asymp R^{-\beta},\quad H=Rh,\quad U=R\sqrt h,\quad B=R^2h,
 \quad T=H^2U,\quad \delta=X/R^2.
$$
Let $\mathcal D$ consist of every occurring primitive minor. Thus
$D,E=R^2+O(B)$ and $m_E$ counts the primitive blocks of minor $E$.
We use $\lesssim$ for an upper bound allowing $R^{o(1)}$ and the
[second moment of the multiplicities](diagonal-v20.md#1-parameters-and-coefficients)
$$
 \sum_E m_E\ll T,\qquad \sum_E m_E^2\lesssim T+H^4\ll T.
 \tag{1}
$$
Take $R\le X\ll R/h$ and a fixed nonnegative nonzero smooth $\psi$
compactly supported in $(0,\infty)$. Define
$$
 \begin{aligned}
 N_D(\theta)&=\sum_{\substack{E\in\mathcal D\\(E,D)=1}}m_E
       \sum_{\substack{n\in\mathbb Z\\(n,E)=1}}
          \psi((E\theta-n)/\delta),\\
 M_D&=\delta\left(\int_{\mathbb R}\psi\right)
       \sum_{\substack{E\in\mathcal D\\(E,D)=1}}m_E\varphi(E)/E,\\
 W_{D,j}&=D|A_D(j/D)|^2\quad ((j,D)=1),\qquad
 W_{D,j}=0\quad ((j,D)>1).
 \end{aligned}
$$
At $\theta=j/D$ a contributing gap $g=Ej-Dn$ satisfies
$0<g\asymp X$. Both numerators are units in the weighted sum,
and $(D,E)=1$ throughout. The circle mean of $N_D$ is $M_D$.

**Proposition.** Put $\mathcal Q=X\delta T/B$ and
$\mathcal E=(\delta T)^{-1/2}+\mathcal Q^{-1/4}$. If $\mathcal Q\ge1$,
then
$$
 \sum_{D\in\mathcal D}\sum_{j\bmod D}
 W_{D,j}|N_D(j/D)-M_D|
 \lesssim XhT^2\mathcal E,\qquad
 \sum_{D,j}W_{D,j}M_D\gg XhT^2/(\log R)^4 .
 \tag{2}
$$
In particular for $X\asymp R^{1+\eta}$ with
$3\beta/4-1/2<\eta\le\beta$ the relative error saves a power.
Indeed $\delta T\asymp R^{2+\eta-5\beta/2}$,
$\mathcal Q\asymp R^{1+2\eta-3\beta/2}$ and
$5\beta/2-2\le3\beta/4-1/2$ in this range.
At $\beta=6/7$ this permits every $\eta>1/7$ up to $6/7$.
At full width $X\asymp R/h$ the relative error is
$\lesssim R^{-1+\frac34\beta}+R^{-1/4-\beta/8}
\ll R^{-1/4-\beta/8}$ up to subpowers, giving $R^{-5/14+o(1)}$
at $\beta=6/7$.
The result concerns a single squared coefficient times a count.
Cancellation between two signed coefficients remains a separate question.

## 2. Frequencies on a fixed grid

Fix $D$ and use the normalized grid norm
$\|f\|_p^p=D^{-1}\sum_{j\bmod D}|f(j/D)|^p$, including nonunits.
Write $\Psi_s(x)=\sum_{n\in\mathbb Z}\psi((x-n)/s)$,
$e(x)=\exp(2\pi i x)$ and
$$
 F_b(\theta)=\sum_{\substack{E\in\mathcal D\\(E,D)=1,\ b\mid E}}
          m_E\Psi_{\delta/b}((E/b)\theta),\qquad
 C_b=\frac{\delta}{b}\left(\int\psi\right)
          \sum_{\substack{E\in\mathcal D\\(E,D)=1,\ b\mid E}}m_E .
$$
Möbius inversion on $(n,E)$ gives $N_D=\sum_b\mu(b)F_b$ and
$M_D=\sum_b\mu(b)C_b$. Here $C_b$ is the circle mean, so we
must still count all nonconstant modes folding to zero on the grid.

For each $b$ we claim
$$
 \|F_b-C_b\|_2^2\lesssim
 \delta(1/b+B/X)\sum_{b\mid E}m_E^2 . \tag{3}
$$
On the right the sum runs over minors divisible by this fixed $b$.
The Fourier expansion uses $t\ne0$ with coefficients
$m_E(\delta/b)\widehat\psi(\delta t/b)$ and frequency $tE/b$.
For $b=1$ the frequency on the grid is simply $t(E-D)$ modulo $D$.
For every contributing $b$, multiplication by $b$ permutes residues
modulo $D$, since $b\mid E$ and $(E,D)=1$. Thus in the whole grid
norm we can replace the sample $j$ by $bj$ and the frequency by
$t(E-D)$ exactly. No division of $E-D$ by $b$ is needed.

First take $0<|t|\le b/\delta$ and then dyadic shells up to
$|t|\le Yb/\delta$, $Y=2,4,\ldots$. The products $t(E-D)$ are
nonzero integers, because $E=D>1$ is excluded. They have size
$O(YbB/\delta)$, so each residue modulo $D$, including zero,
receives at most $O(1+YbB/X)$ distinct products. Each has
$O_\epsilon(R^\epsilon Y^\epsilon)$ representations by the divisor
bound, as $b\ll R^2$ and $1/\delta\le R$. By grid orthogonality
and Cauchy within each residue, the squared norm of a shell is
$$
 \ll_{\epsilon,A} R^\epsilon Y^\epsilon
 (1+YbB/X)(Yb/\delta)(\delta/b)^2 Y^{-A}
 \sum_{b\mid E}m_E^2
$$
for every fixed $A>0$, with $Y=1$ for the initial range.
Summing the norms by rapid decay proves (3).

## 3. Small and large Möbius divisors

For $1\le P\le R^4$ take the triangle inequality, use (3), then
apply Cauchy keeping the weights $1/b+B/X$ in the first factor.
This gives
$$
 \begin{aligned}
 \left\|\sum_{b\le P}\mu(b)(F_b-C_b)\right\|_2^2
 &\lesssim \delta \left(\sum_{b\le P}(1/b+B/X)\right)
                 \left(\sum_E\tau(E)m_E^2\right)\\
 &\lesssim \delta(1+PB/X)T .
 \end{aligned}
 \tag{4}
$$
Here each $E$ occurs at most $\tau(E)$ times and we used (1).
For larger divisors put
$G=\sum_{b>P} F_b$. Pointwise $0\le G\lesssim F_1$, since for each
integer numerator only divisors of $E$ can occur. Moreover
$$
 \|G\|_1+\sum_{b>P} C_b\lesssim\delta T/P .
 \tag{5}
$$
For the grid term expand $F_b$ using numerators $n$ divisible by $b$.
For fixed $E,b$ the possible integers $g=Ej-Dn$ are positive multiples
of $b$ bounded by $O(X)$, hence number $O(X/b)$ even for $b>X$.
Each gives at most one $j\bmod D$ and then one $n$ for the chosen
representative, by $(E,D)=1$. Dividing by $D$ gives $O(\delta/b)$.
Summing over divisors proves (5), with the circle term immediate.

Since $C_1\ll\delta T$, positivity and Cauchy yield
$$
 \|G\|_2^2\lesssim C_1\|G\|_1+\|G\|_2\|F_1-C_1\|_2 .
$$
Solving this quadratic inequality and using (3)–(5) gives
$$
 \frac{\|N_D-M_D\|_2}{\delta T}
 \lesssim (\delta T)^{-1/2}+\sqrt{P/\mathcal Q}+P^{-1/2}.
$$
Take $P=\mathcal Q^{1/2}\ll R^2$. This gives
$\|N_D-M_D\|_2\lesssim\delta T\mathcal E$ uniformly in $D$.

## 4. Restoring the source energy

The [single-block fourth moment](dual-energy-v21.md#2-the-fourth-moment-at-every-high-denominator)
at the full denominator applies since $D\asymp R^2>BH^\tau$ for
the small $\tau$ there. By the triangle inequality in the fourth
norm, $\|W_D\|_2\lesssim h m_D^2$. Applying Cauchy on each grid and
then (1) bounds the first sum in (2) by
$\lesssim R^2h\delta T\mathcal E\sum_D m_D^2$, as claimed.

The [rough-minor argument](absolute-v21.md#2-a-large-set-of-full-denominators)
supplies $\gg T/(\log R)^2$ partner blocks with no prime below
$R^\rho$ dividing $E$, for sufficiently small fixed $\rho>0$.
Then $\varphi(E)/E=1-o(1)$ uniformly. For any fixed $D$, only
$O_\rho(1)$ primes $p\mid D$ can exclude such a partner.
Each removes $O(T(1/U+1/p))$ blocks since at fixed diagonal
entries the off-diagonal entry lies in at most two classes modulo $p$.
Thus $M_D\gg\delta T/(\log R)^2$.
Finally the [energy on the full denominator](absolute-v21.md#3-the-absolute-mass-of-the-coefficients)
gives $\sum_{D,j}W_{D,j}\gg R^2Th/(\log R)^2$, proving (2)
without a cutoff on either multiplicity.

The main-term lower bound in (2) uses no lower bound on
$\mathcal Q$. It holds throughout the original range of $X$,
including where the discrepancy estimate ceases to save a power.
The discrepancy bound also permits arbitrary factors of modulus at
most one on the source weights, on the original absolute scale.
One can replace $m_E$ in both $N_D$ and $M_D$ by complex weights
$a_{D,E}$ satisfying $|a_{D,E}|\le m_E$, independent of both
numerators. Indeed (3)–(4) only use squared magnitudes, and the
old positive $G$ still majorizes the large-divisor tail. No lower
bound for the resulting complex main term is implied.
