# Local density with primitive partner numerators

The [partner-window bound](partner-windows-v21.md) counts distinct
determinants. Here we count each partner with its block multiplicity.
We compute the main term for each source determinant and bound the
**absolute deviation** averaged with the source energy.

## 1. Density formula

Use the [notation and inputs of the window estimate](partner-windows-v21.md#1-statement-and-inputs),
including its fixed nonnegative test and its range
$1/2<\beta\le 2/3$, $R\le X\le R/h$. Put $\delta=X/R^2$,
$L=\lceil R^2/\delta\rceil$ and fix $0<\kappa<\beta-1/2$.
On both sides take the occurring determinants
$\mathcal D=\{D:1\le m_D\le R^{\gamma+\kappa}\}$.
No roughness restriction is imposed. For fixed smooth nonnegative
nonzero $\psi$ compactly supported in $(0,\infty)$ put
$$
 N_D(\theta)=\sum_{\substack{E\in\mathcal D\\(D,E)=1}}m_E
     \sum_{(n,E)=1}\psi\left(\frac{E\theta-n}{\delta}\right),\qquad
 M_D=\delta\int_{\mathbb R}\psi(x)\,dx
       \sum_{\substack{E\in\mathcal D\\(D,E)=1}}m_E\frac{\varphi(E)}E .
$$
The inner sum is over integers. At $\theta=j/D$, $0\le j<D$, the gap is
$g=Ej-Dn$ and the argument is $g/(D\delta)$, with $D\delta\sim X$.
The density $M_D$ is the circle mean of $N_D$.

**Proposition.** With $W_{D,j}=D|A_D(j/D)|^2$ and stars denoting units,
$$
 \sum_{D\in\mathcal D}\sum_{j\bmod D}^* W_{D,j}
      |N_D(j/D)-M_D|
 \lesssim XhT^2 R^\kappa\sqrt{hB/X}. \tag{1}
$$
The weighted main term $\sum_{D,j}^*W_{D,j}M_D$ is
$\gg XhT^2/(\log R)^4$. Thus the relative error saves a power
since $\sqrt{hB/X}\ll R^{1/2-\beta}$. This is a mean statement
about one square. It does not evaluate the signed product of the
two coefficients.

## 2. Two divisibility conditions

Write $\Psi_s(x)=\sum_{n\in\mathbb Z}\psi((x-n)/s)$ and $\mu$ for
the Möbius function. With $\langle F\rangle$ the circle mean, set
$$
 F_a(\theta)=\sum_{\substack{E\in\mathcal D\\a\mid E}}m_E
    \sum_{b\mid E}\mu(b)\Psi_{\delta/b}((E/b)\theta),
 \qquad G_a=F_a-\langle F_a\rangle .
$$
Then $N_D-M_D=\sum_{a\mid D}\mu(a)G_a$ by inversion on $(D,E)$
and $(n,E)$ separately. The mean uses
$\sum_{b\mid E}\mu(b)/b=\varphi(E)/E$.
We claim
$$
 \sum_a\int_{\mathbb R/\mathbb Z}
       (|G_a|^2+L^{-2}|G'_a|^2)\lesssim \delta T^2/B. \tag{2}
$$
Split $b$ into dyadic ranges $P\le b<2P$. At fixed $a$ a nonzero
frequency $r=tE/b$ has at most $2P\tau(|r|)$ representations,
since $E/b$ divides $|r|$ and $b$ determines $E$ once $E/b$ is fixed.
The coefficient of each is $m_E\mu(b)(\delta/b)\widehat\psi(\delta t/b)$
and $|r|/L\ll\delta|t|/b$. By Cauchy within a frequency and Parseval,
the cost for each $a,E,b$, summed over $t\ne0$, is
$\lesssim m_E^2 P\delta/b$. Indeed rapid decay absorbs the divisor
factor using $\tau(|r|)\ll_\epsilon L^\epsilon(1+|r|/L)^\epsilon$.
Both $a,b$ divide $E$, so summing and recombining the dyadic ranges
costs only subpowers beyond $\delta\sum_E m_E^2\lesssim\delta T^2/B$.
This proves (2).

## 3. Sampling, including crowded windows

At each reduced source point let $K$ count the integer pairs
$|u|\le C B$, $|v|\le C X$, $v\equiv uj\bmod D$, with fixed $C$
large enough to include all partners via $(u,v)=(E-D,Ej-Dn)$
and all sources within distance $1/L$. Call a sample good if
$K\le C_0 BX/R^2$ with $C_0$ sufficiently large. Any interval of
length $1/L$ contains $O(BX/R^2)$ good samples, by centering at
one of them. By the [local sampling inequality](partner-windows-v21.md#3-one-periodic-function-for-all-source-grids),
Cauchy over $a\mid D$, and (2),
$$
 \sum_{\rm good}|N_D(j/D)-M_D|^2
 \lesssim (BX/R^2)L\delta T^2/B\ll XT^2. \tag{3}
$$

For the other samples fix $K\asymp J$ dyadically.
The [shortest-vector argument](partner-windows-v21.md#2-removing-crowded-sampling-points)
gives integers $q,r$ with
$1\le q\ll B/J$ and $0<|qj-rD|\ll X/J$.
Every partner inherits the bound
$$
 |qn-rE|\le (E/D)|qj-rD|+q|Ej-Dn|/D\ll X/J.
$$
It cannot vanish since $q<E$ and $(n,E)=1$. Thus for each $E$
there are $O(BX/J^2)$ possible $n$. Indeed for fixed $q$ the
nonzero difference is divisible by $(q,E)$ and has at most $(q,E)$
preimages modulo $E$. The same count holds for $j$ at each $D$.
For large $R$ the partner integers lie in $[0,E)$ since the support
is positive and $\delta=o(1)$.

Each fixed $n/E$ has $O(J)$ incident sources in this class.
They lie within $O(1/L)$ of $n/E$, and each subinterval of length
$1/L$ contains $O(J)$ by centering at one such source.
Cauchy over the $O(J)$ partners per source now gives
$$
 \sum_{K\asymp J} N_D(j/D)^2
 \ll J\sum_E m_E^2 (BX/J^2)J\lesssim XT^2.
$$
The means cost $O(B^2X J^{-2}(\delta T)^2)\ll XT^2$
since $J\gg B\delta$. Thus (3) holds for all samples.
By [the fourth moment](partner-windows-v21.md#1-statement-and-inputs),
$\sum W_{D,j}^2\lesssim R^2h^2\sum_{\mathcal D}m_D^4
\lesssim R^{2+2\kappa}h^2 T R^{3\gamma}$.
Cauchy and $R^{3\gamma/2}/\sqrt T\asymp h$ prove (1).

Finally the [rough subset](partner-windows-v21.md#1-statement-and-inputs)
with prime factors at least $R^\rho$ for sufficiently small fixed
$\rho>0$ and a multiplicity cutoff exponent below $\kappa$ carries
$\gg R^2Th/(\log R)^2$ source weight and $\gg T/(\log R)^2$
partner blocks. On this subset $\varphi(E)/E=1-o(1)$ uniformly.
A prime $p\mid D$ excluding a rough partner must be at least
$R^\rho$ and removes $O(T(1/U+1/p))$ blocks, by the two possible
roots of the off-diagonal square modulo $p$ at fixed diagonals.
There are $O_\rho(1)$ such primes, proving the main-term lower bound.

The partner cutoff alone may be omitted throughout, since the
partner estimates used only $\sum_E m_E^2\lesssim T^2/B$ and
$\sum_E m_E\ll T$. The source cutoff was used for the fourth moment.

## 4. All multiplicities and the critical scale

Here is a second version of (1), now **without either cutoff** and
for $1/2<\beta\le6/7$. Define $M_D,N_D$ as before, using every
occurring determinant. Write $S_i=\sum_D m_D^i$. Then
$$
 \frac{\sum_{D,j}^* W_{D,j}|N_D(j/D)-M_D|}{XhT^2}
 \lesssim \frac{R\sqrt{B S_2 S_4}}{\sqrt X\,T^2}
 \lesssim
 \begin{cases}
  \sqrt{B/X}, & 1/2<\beta\le2/3,\\
  R^{\beta/4-\eta/2}, & 2/3\le\beta\le6/7,
 \end{cases}
 \qquad X=R^{1+\eta}.
 \tag{4}
$$
At $\beta=6/7$, $X\asymp R/h$, this gives $R^{-3/14+o(1)}$.
The [individual grid argument](short-partners-v21.md) improves this
rate further and reaches shorter windows. The advantage of (4) is
the unweighted second moment for the discrepancy over all grids.

Indeed (2) holds with $\delta S_2$ on the right. In (3) this gives
$XB S_2$ for good samples. For a crowded class the same argument
gives $XB S_2$ for the counts and $XT^2\lesssim XB S_2$ for the
means, since there are $O(B)$ possible determinants and
$\sum m_E\asymp T$ up to subpowers. Thus
$$
 \sum_{D,j}^* |N_D(j/D)-M_D|^2 \lesssim XB S_2 . \tag{5}
$$
The geometric and sampling arguments only require $B,X=o(R^2)$
and $BX/R^2\to\infty$ in this range. The fourth moment gives
$\sum_{D,j}^* W_{D,j}^2\lesssim R^2h^2 S_4$, proving the first
bound of (4).

To see the gain in $S_4$, fix $D$ and the trace $t=a+b$. There
are $O(H)$ possible traces. The nonzero positive integer
$t^2-4D=(a-b)^2+(2u)^2$ has at most a divisor number of signed
representations up to a constant, by the sum of two squares
formula. Thus $m_D\lesssim H$. Separate the ordered pairs at $D$
into equal and unequal values of $ab$. For each block there are
at most $R^{o(1)}$ partners of the first kind by factoring $ab$
and taking the two signs of $u$. Write $o_D$ for the other count.
Fixing four diagonals, the nonzero difference $ab-a'b'$ has only
a divisor number of factorizations $(u-u')(u+u')$. Hence
$\sum o_D\lesssim H^4$. From $m_D^2\le r m_D+o_D$ with
$r=R^{o(1)}$, split at $m_D=2r$ to get
$$
 S_2\lesssim T+H^4,\qquad
 S_4\le(2r)^3\sum_D m_D+2(\max_D m_D)^2\sum_D o_D
 \lesssim T+H^6\ll H^6 .
$$
The last comparison uses $H^6/T\asymp Th\gg1$.
Substituting these bounds gives (4). The trace injection and the
finite fourth-moment split are proved in
[PartnerTrace](../../lean/GrossCrossings/Directional/PartnerTrace.lean).
The divisor estimates and summation over the boxes are on paper.

The main-term lower bound still holds. For $\beta\le2/3$ it
increases on restoring the omitted terms. Above that range use the
[rough full-denominator mass](absolute-v21.md#3-the-absolute-mass-of-the-coefficients)
and the same two-root exclusion as in Section 3.
