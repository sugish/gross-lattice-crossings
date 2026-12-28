# Cancellation from the center phase on a short partner window

We retain the moving center in the
[full-denominator count](short-partners-v21.md#1-statement).
A common Fourier mode in the partner fraction is allowed. The
estimate does require control of how the partner weight depends on
its numerator.

## 1. A uniform estimate

Use the same fixed box, parity and nonnegative nonzero smooth test
as in the [individual grid estimate](short-partners-v21.md). Let
$2/3\le\beta\le6/7$, $h\asymp R^{-\beta}$ and put
$$
 H=Rh,\quad U=R\sqrt h,\quad B=R^2h,\quad T=H^2U,\quad
 R\le X\ll R/h,\quad \delta=X/R^2 .
$$
The occurring primitive minors form a set $\mathcal D$ in
$R^2+O(B)$. Their block counts satisfy
$\sum_E m_E\ll T$ and $\sum_E m_E^2\lesssim T$ by
[the multiplicity bound](diagonal-v20.md#1-parameters-and-coefficients).
Here $\lesssim$ allows $R^{o(1)}$ losses.

Write $e(x)=\exp(2\pi i x)$. Fix a smooth nonnegative function
$\psi\not\equiv0$ of compact support in $(0,\infty)$, an integer
$c$ with $|c|\asymp R^3$ and complex numbers $|a_{D,E}|\le1$.
They may select any set of partners separately for each $D$ and
are independent of both numerators. Consider
$$
 S_D(\theta;c)=
 \sum_{\substack{E\in\mathcal D\\(E,D)=1}}m_E a_{D,E}
 \sum_{\substack{n\in\mathbb Z\\(n,E)=1}}
 \psi((E\theta-n)/\delta)\,e(c(\theta-n/E)).
$$
At $\theta=j/D$ the gap $Ej-Dn$ is positive and comparable to $X$.
Use the normalized grid norms $\|f\|_{p,D}^p=D^{-1}\sum_{j\bmod D}
|f(j/D)|^p$, and the source energy $W_{D,j}=D|A_D(j/D)|^2$
on units, zero elsewhere.

**Proposition.** For any fixed $A>0$, put
$$
 \mathcal R_A=(X/R)^{-A}+
 \min\left\{\frac1{\delta\sqrt T},
             \left(\frac H{\delta T}\right)^{1/4}\right\}.
$$
For the second alternative inside the minimum require $\delta T\ge H$
(otherwise omit it). Uniformly in the indicated weights and centers,
$$
 \|S_D\|_{2,D}\lesssim \delta T\mathcal R_A,\qquad
 \sum_{D,j} W_{D,j}|S_D(j/D;c)|\lesssim XhT^2\mathcal R_A .
 \tag{CP1}
$$
The comparison scale $XhT^2$ is that of the unrestricted positive
partner count up to subpowers, by
[the mass estimate](short-partners-v21.md#4-restoring-the-source-energy).
No lower bound on the mass of an arbitrary selected subset is required.

At $\beta=6/7$ and $X\asymp R^{1+\eta}$ the two alternatives are
$R^{4/7-\eta}$ and $R^{(2/7-\eta)/4}$ up to constants.
Thus a power is saved for $\eta>2/7$. At full width $\eta=6/7$ the
first estimate gives a relative bound $R^{-2/7+o(1)}$.

## 2. Joint completion over all divisors

Insert $\sum_{b\mid(n,E)}\mu(b)$ for the unit condition. For fixed
$E,b\mid E$ set $r=E/b$. With
$\widehat\psi(y)=\int_{\mathbb R}\psi(x)e(-xy)\,dx$, the periodization
over $n=bk$ gives
$$
 \sum_{k\in\mathbb Z}
 \psi((r\theta-k)b/\delta)e(c(r\theta-k)/r)
 =\frac{\delta}{b}\sum_{t\in\mathbb Z}
 \widehat\psi\big(\delta(t/b-c/E)\big)e(tr\theta).
 \tag{CP2}
$$
The $t=0$ terms together are $\lesssim \delta T(X/R)^{-A}$ for fixed $A$
since $\delta|c|/E\asymp X/R$. For $t\ne0$ group by
$|\delta(t/b-c/E)|\le1$ and then by the shells
$Y/2<|\delta(t/b-c/E)|\le Y$, $Y=2,4,\ldots$, using $Y=1$ for
the initial group. There are $O(Yb/\delta)$ choices per $E,b$.

For each shell the nonzero integer frequency $v=tr$ satisfies
$|v-c|\ll YR^2/\delta$. Each residue modulo $D$, including zero,
therefore has $O(1+Y/\delta)$ lifts. At a fixed lift use the weight
$\omega_b=(1+bh)^{-1}$ for each representation. Indeed $r$ is a
positive divisor of $|v|$, and for fixed $r$ the condition
$br=R^2+O(B)$ allows $O(1+B/r)$ integers $b$. For all of these,
$bh\asymp B/r$, and $t$ is determined. Hence the sum of the
$\omega_b$ at this lift is $O_\epsilon(R^\epsilon Y^\epsilon)$ by
the divisor bound, as $0<|v|\ll YR^3$.

Grid orthogonality followed by Cauchy with weights $\omega_b$
inside each residue bounds the squared norm of this shell by
$$
 \ll_{\epsilon,L} R^\epsilon Y^{\epsilon-L}(1+Y/\delta)
 \sum_E m_E^2\sum_{b\mid E}(1+bh)(Yb/\delta)(\delta/b)^2 .
 \tag{CP3}
$$
Here $L$ can be arbitrarily large by smoothness.
The inner sum is $Y\delta\sum_{b\mid E}(1/b+h)\lesssim Y\delta$.
Summing the norms by rapid decay gives $\lesssim\sqrt T$ for all
nonconstant modes, proving the first alternative. The estimate
includes nonconstant modes that become constant on the grid.
The finite weighted Parseval step is
[GapParseval.bounded_mass](../../lean/GrossCrossings/Directional/GapWeighted.lean)
with $v_x=\omega_b$ on the labels in one shell. The local divisor
estimate and passage to all shells are on paper.

## 3. The shorter range

For each fixed $b$, replacing $j$ by $bj$ permutes the grid since
$(b,D)=1$ whenever an $E$ contributes. In (CP2) the frequency
becomes $t(E-D)$ modulo $D$. This integer is nonzero for $t\ne0$
because $E=D>1$ is excluded. In the shell above, $|t|\ll YbR$,
so each residue receives $O(1+YbH)$ possible integers. Each has
$O_\epsilon(R^\epsilon Y^\epsilon)$ representations, by factoring
$t(E-D)$. The same grid argument now gives the squared norm bound
$\lesssim\delta(1/b+H)\sum_{b\mid E}m_E^2$ for this fixed $b$
after summing the shells. Taking the triangle inequality over $b\le P$
and then Cauchy gives
$$
 \left\|\sum_{b\le P}\text{nonconstant part for }b\right\|_{2,D}^2
 \lesssim\delta(1+PH)T
$$
since $\sum_E\tau(E)m_E^2\lesssim T$, where $\tau$ counts divisors.

For $b>P$ the absolute value of the full tail is bounded by the
positive sum $G$ in [the large divisor estimate](short-partners-v21.md#3-small-and-large-möbius-divisors),
with the same $\psi$ and with all $a_{D,E}$ replaced by one.
That estimate gives
$$
 \|G\|_{2,D}\lesssim \delta T/\sqrt P+
                   \sqrt{\delta(1+B/X)T}.
$$
Indeed $G$ is bounded up to a divisor factor by the positive
$b=1$ sum, its grid mean is $\lesssim\delta T/P$, and the latter
$b=1$ sum differs from its circle mean $O(\delta T)$ by
$\lesssim\sqrt{\delta(1+B/X)T}$ in grid norm. Multiply the pointwise
bound by $G$, average, and use Cauchy. As $B/X\le H$, taking
$P=(\delta T/H)^{1/2}\ge1$ gives the second alternative after adding
the small-divisor constant terms from (CP2).

Finally the [single-block fourth moment](dual-energy-v21.md#2-the-fourth-moment-at-every-high-denominator)
and the triangle inequality give $\|W_D\|_{2,D}\lesssim hm_D^2$.
Cauchy on each source grid and $\sum_Dm_D^2\lesssim T$ now yield
the second bound in (CP1).

## 4. A common shift and the remaining correlation

For an integer $s$ common to the partners of $D$,
$$
 e(n_0(\theta-n/E))\,e(-s n/E)
 =e(-s\theta)\,e((n_0+s)(\theta-n/E)).
$$
Thus (CP1) applies unchanged if $|n_0+s|\asymp R^3$. The source
factor has modulus one. For $e(+s n/E)$ the center is $n_0-s$.
For a multiplier $\sum_s c_{D,E,s}e(-s n/E)$ with admissible
centers, the cost in (CP1) is at most
$\sup_D\sum_s\sup_E |c_{D,E,s}|$. For each $D,s$ first divide the
coefficients by their supremum over $E$ (omit a zero family) and
apply the grid estimate, then use the triangle inequality.
The condition on the shifted center matters since $s=-n_0$ removes
the oscillation entirely.

One cannot interchange the sum and the supremum over $E$.
For the **positive** sign, take $s_E$ to be the least nonnegative
residue of $n_0$ modulo $E$, with $n_0\asymp R^3$. Although
$|n_0-s_E|\asymp R^3$ for every partner and each partner has just
one mode of coefficient one,
$$
 e(n_0(\theta-n/E))e(s_E n/E)=e(n_0\theta).
$$
For the negative sign use the residue of $-n_0$ instead.
The resulting absolute value with all partners retained is the
positive count itself. At full width its source-weighted sum is
$\gg XhT^2/(\log R)^4$ by (2) of the individual grid estimate,
contradicting a power saving with only $\sup_E\sum_s|c_{D,E,s}|\le1$.

To compare directly with the [signed sum](diagonal-v20.md#6-what-remains),
keep the true source $A_D(j/D)$ and model the conjugated partner by
$m_E(\sqrt h/R)a_{D,E}e(-s n/E)$. Cauchy and
$\|W_D\|_{2,D}\lesssim hm_D^2$ give
$$
 \frac{\sqrt h}{R}\sum_D\sum_{j\bmod D}^{*}
 |A_D(j/D) S_D(j/D;n_0+s)|
 \lesssim \delta h T^2\mathcal R_A .
$$
Here the star denotes units. Dividing by $(Th)^2$ still costs
$(X/B)\mathcal R_A$, which at full width and $\beta=6/7$ gives
$R^{3/7+o(1)}$ even in this model. The true partner
$\overline{A_E(n/E)}$ contains many numerator phases. We have no
suitable bound here for their joint contribution. This argument
concerns coprime full denominators and a fixed smooth gap window.
It does not establish the signed estimate, the endpoint diagonal
asymptotic or a limiting law over primes.
