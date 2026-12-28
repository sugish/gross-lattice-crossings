# A two-coordinate Fourier bound for moving dual norms

This note estimates a signed **part** of [(8) in the denominator
reduction](diagonal-v20.md#6-what-remains). The two reduced denominators
are the full determinants and are coprime. They can contain squares.
The argument uses both dual norms at once. It uses neither a short
Kloosterman bound nor a distribution assumption on determinant residues.

## 1. Statement

Keep the primitive blocks, fixed smooth test, fixed parity, coefficients
$A_D$ and interval centre $n_0$ of that reduction. In particular
$$
 h\asymp R^{-\beta},\quad H=Rh,\quad U=R\sqrt h,\quad B=U^2,
 \quad T=H^2U,\quad N=RB,\quad n_0\ll R^3 .
$$
Write $\lesssim$ for a bound with a factor $O_\epsilon(R^\epsilon)$
for every $\epsilon>0$, and put $\gamma=\max(1-3\beta/2,0)$.
We have $D,E=R^2+O(B)$ and $D,E\equiv3\bmod4$. Put $m_D$ for the
number of blocks of determinant $D$.
For $1/2<\beta<6/7$, define
$$
 \mathcal F(Y)=
 \sum_{\substack{D,E\\(D,E)=1}}
 \sum_{j\bmod D,\,k\bmod E}^{*}
 {\bf1}_{0<|\xi|\le Y/R^3}\,
 A_D(j/D)\overline{A_E(k/E)}\,
 e(n_0\xi)(1-8N|\xi|)_+,\qquad
 \xi=j/D-k/E\bmod1\ \in(-1/2,1/2].
$$
Both numerators are units. The determinants range over the occurring
ones. Thus equal determinants are automatically excluded.

**Proposition.** Take $Y=R^\eta$ with
$$
 0\le\eta<\min\{\beta,(3-7\beta/2)/2\}.
$$
Then $|\mathcal F(Y)|\ll (Th)^2R^{-\delta}$ for some $\delta>0$.
One can include $\eta=\beta$ if $\beta<6/11$, and in this case
one can retain the whole triangular support. Constants in the gap
cutoff may be changed by any fixed factor. For example, at $\beta=4/7$
the range is $\eta<1/2$. The claim stops short of the full triangle
there. It does not bound the correlations at proper denominators
or at nontrivial common factors.

## 2. The two integer coordinates

For a block $C$, let $F=\operatorname{adj}C$, $Q_C(w)=w^tFw$,
and let $m=Q_C(w)/2$, an integer. Use an $e_0$ with
$A=Q_C(e_0)$ a unit modulo $D$, available by primitivity.
Write $s(w)=e_0^tFw$, $r_w=s(w)/(2A)\bmod D$.
Then $Q_C(w)=4A r_w^2\bmod D$. At full denominators the
[parity Poisson expansion](return-haar-v19.md#3-the-high-frequencies-including-nonsquarefree-minors)
therefore reads
$$
 A_D(j/D)=D^{-1/2}\chi_D(j)\sum_{m\ge0} b(D,m)e_D(-m\overline{4j}).
 \tag{F1}
$$
Indeed its phase is $-A r_w^2/(2j)$ modulo $D$.
The Gauss root, $\chi_D(2A)$, Fourier weight and parity sign, all
independent of $j$, are included in $b$. The Jacobi symbol is denoted
by $\chi_D$. With $\nu>0$ arbitrarily small we truncate at
$|w|\le V=h^{-1/2}R^\nu$. Each summand in $b$ is
$O_s(h(1+\sqrt h|w|)^{-s})$ for every $s$. The discarded contribution
is smaller than any prescribed inverse power, with constants depending
on $\nu$. We use this convention below. We have
$$
 m\ll R^{1+2\nu}/h,\qquad
 \sum_m |b(D,m)|\ll m_D,\qquad
 \sum_{D,m}|b(D,m)|^2\lesssim Th R^{2\nu}.
 \tag{F2}
$$

Here are details of the last inequality since the radius is now
smaller than $U$. It suffices to bound by $\lesssim TV^2$ the number
of pairs with equal determinant and equal norm. In fact the stronger
congruence count with $Q_C(w)=Q_{C'}(w')\bmod D$ in place of equality
satisfies that bound. Use the covering in
[the equal-minor argument, §§1–3](equal-minors-v20.md#1-a-covering-by-four-dimensional-lattices).
Choose $\gamma<\theta<\beta/2$ and $\nu$ sufficiently small. For the
lattices with $\lambda_1\lambda_2>R^\theta$, (2) there with box radius
$V$ bounds the total by
$$
 \lesssim T R^\gamma(1+V+V^2R^{-\theta}+V^3/R+V^4/R^2)
 \lesssim TV^2 .
$$
For the remaining lattices the two short vectors already force the
orthogonal graph there, since $R^\theta\sqrt h=o(1)$ and
$\lambda_3\gg R^{1-\theta}\gg V$. Signed permutation graphs contribute
$O(TV^2)$, as each source block and vector has at most eight images.
The other block pairs number $\lesssim T H R^\theta/U\ll T$ by §3
there. Each such pair costs $\lesssim V^2$ by (2) there, including
the divisor bound for the covering. Multiplication by $O(h^2)$
gives (F2). This includes $m=0$.

## 3. Reciprocity and separation of the real phase

Write $g=DE\xi$ for the signed integer gap. For
$0<|g|\ll RY\ll R/h$ there is one pair of unit labels at $g$
if $(g,DE)=1$, and none otherwise. This follows by CRT from
$jE-kD=g\bmod DE$, since the indicated gaps have magnitude below
$DE/2$. With $m,m'$ the two dual half norms, the character product
is $\chi_D(g)\chi_E(g)$ by quadratic reciprocity. The exponential
product in (F1), conjugating the second factor, is
$$
 e_{4g}\!\left(m E\overline D+m'D\overline E\right)
 e\!\left(-\frac{mE}{4gD}-\frac{m'D}{4gE}\right).
 \tag{F3}
$$
Indeed $j^{-1}=E/g\bmod D$ and $k^{-1}=-D/g\bmod E$.
Apply additive reciprocity to each modulus. The bars on the right are
inverses modulo $4|g|$. The factor four is required by the parity
convention. Put $e_{4g}(x)=e(x/(4g))$ for either sign.

Work in a dyadic range $L\le |g|<2L$ and split the determinant interval
into
$$
 J=\lceil 1+R/L\rceil
$$
bins of length $O(B/J)$. For a pair of bins with centres $D_0,E_0$,
pull out the factors
$e(-m E_0/(4gD))$ and $e(-m'D_0/(4gE))$ into the separate rows.
The residual real phase is
$$
 -\frac{m(E-E_0)}{4gD}-\frac{m'(D-D_0)}{4gE}.
$$
In the four bounded variables $(D-D_0)J/B,(E-E_0)J/B$,
$m h/R^{1+2\nu},m'h/R^{1+2\nu}$ this phase and all fixed-order
derivatives are $O(R^{2\nu})$, since $R/(LJ)\le1$.
The central phase $n_0 g/(DE)$ after subtracting its value at the
centres has bounded derivatives and size $O(1)$, by $Lh/R\ll1$.
The linear part $1-8N|g|/(DE)$ is uniformly smooth as well.
After fixed smooth cutoffs equal to one on these ranges and periodic
extension on a larger cube, the product of these factors is a sum
of separated functions bounded by one with total coefficient mass
$O(R^{12\nu})$. In fact six integrations by parts in a coordinate of
largest Fourier frequency give a summable majorant in dimension four.

Both sharp restrictions $DE\ge |g|R^3/Y$ and $DE\ge8N|g|$ can be used
at once, with a logarithmic cost. Order the $D$ values in the first
bin. For fixed $E$ the allowed indices are a terminal interval. Expand
its indicator on the finite cyclic group of these indices. The Fourier
coefficient at centred frequency $v$ is uniformly $O((1+|v|)^{-1})$
by the geometric sum, and can depend on $E$. This proves the required
separation also with hard endpoints. Empty bins contribute nothing.

## 4. The Fourier operator and the cost of folding

Put $q=4|g|$. For the first block fold the coordinates to
$(D,m\overline D)\bmod q$, and for the second to
$(E,m'\overline E)\bmod q$. The finite kernel in (F3) is the
two-dimensional Fourier matrix with interchanged axes, up to sign.
Its counting-measure operator norm is $q$ by character orthogonality.

For a bin $I$ and a positive integer $r$ write
$$
 Z_{I,r}(g)=
 \sum_{x,y\bmod q}
 \left(\sum_{\substack{D\in I,\ (D,q)=1,\ r\mid D\\
                 D=x,\ m\overline D=y\bmod q}} |b(D,m)|\right)^2 .
$$
The inner sum runs over occurring $D$ and all retained $m$.
Use $\sum_{r\mid D,E}\mu(r)$ to impose coprimality, **after** deriving
(F3) on coprime pairs. The right side of (F3) defines the extension
of the kernel to all pairs of units modulo $q$ for this step.
Each row multiplier has modulus at most one after extracting
$O(R^{-1})$ from each $D^{-1/2}, E^{-1/2}$. For fixed $g,r$, each bin
pair thus costs at most
$$
 \ll R^{-2+12\nu}\log R\; q\, Z_{I,r}(g)^{1/2} Z_{I',r}(g)^{1/2}.
$$
Cauchy over the bins costs $J$. In the sum of $Z_{I,r}$ over $r$,
each term after expansion carries at most a divisor factor. This is
true also on the diagonal. If $\mathcal F_L$ denotes this dyadic piece,
$$
 |\mathcal F_L|\lesssim R^{-2+12\nu} LJ
       \sum_{|g|\asymp L}\sum_I Z_{I,1}(g).
 \tag{F4}
$$

For fixed $D$ let $d_g(D)$ count the occurring $E$ in its bin with
$E=D\bmod q$. Cauchy over these determinants bounds the inner bin
sum by
$$
 \sum_D d_g(D)\sum_{m=m'\bmod q}|b(D,m)b(D,m')|.
$$
Here equality of the second folded coordinate, within a single
determinant, is just equality of $m$ modulo $q$. We have
$$
 d_g(D)\ll 1+B/(JL),\qquad
 \sum_{|g|\asymp L}d_g(D)\lesssim L+\min(B/J,T/J+T/H).
$$
Indeed a different $E$ is counted for at most a divisor number of $g$
since $g\mid E-D$. There are $O(1+B/J)$ possible integers, and fixing
the second diagonal and the off-diagonal leaves $O(1+H/J)$ choices
of the first diagonal. For $m=m'$ use the average bound on $d_g(D)$.
For $m\ne m'$ use its maximum, since $g\mid m-m'$ allows only a
divisor number of gaps. Inserting (F2) and
$\sum_Dm_D^2\lesssim TR^\gamma$ in (F4) gives
$$
 \frac{|\mathcal F_L|}{(Th)^2}
 \lesssim R^{14\nu}
 \left\{\frac{LJ\big(L+\min(B/J,T/J+T/H)\big)}{R^2Th}
       +\frac{(LJ+B)R^\gamma}{R^2Th^2}\right\}.
 \tag{F5}
$$

## 5. Exponents and limits

For $L\le R$, $LJ\asymp R$. In the first fraction of (F5) use
$T/J+T/H$, giving $O(1/(Th)+1/H+1/H^2)$. The second fraction is
$O(R^\gamma/(Th))$. For $L\ge R$ the first term is
$$
 \ll \frac{Y^2}{Th}+\frac{Y\min(B,T)}{RTh}.
$$
The second summand here is at most $O(Y/\sqrt{Th})$ since
$BT=R^2 Th$ and $\min(B,T)\le\sqrt{BT}$.
The second fraction in (F5) is
$O((1+Y/H)R^\gamma/(Th))$. We have
$\gamma<(3-7\beta/2)$ and $\gamma<1-\beta$, so both contributions
save a power for the stated $\eta$. Choose $\nu$ sufficiently small
relative to these strict savings and sum the dyadic ranges.

At $\beta=6/7$, $Th$ is bounded and this argument gives no saving
even for $Y=1$. Beyond $Y=\sqrt{Th}$ the term from matching both
coordinates in (F4) is already too large for this proof. An improvement
would need information beyond the norm of the complete Fourier matrix.
