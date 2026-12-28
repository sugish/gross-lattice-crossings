# The smallest frequency differences

We work in the [denominator reduction](diagonal-v20.md), with its fixed
supports, parity and smooth test, and use the
[equal-minor estimate](equal-minors-v20.md). Thus
$h\asymp R^{-\beta}$, $H=Rh$, $U=R\sqrt h$, $B=U^2$,
$T=H^2U$, $N=RB$ and $Q=BH^\tau$ with the stated choice of $\tau$.
Constants can depend on these fixed data. A factor $R^{o(1)}$ is
allowed in $\lesssim$. Write $\gamma=\max(0,1-3\beta/2)$.

Let $\mathcal L$ be the labels $l=(D,d,j)$ with $D$ an occurring
minor, $d\mid D$, $d>Q$, $0\le j<d$ and $(j,d)=1$. Write
$\theta_l=j/d$, $c_l=A_D(j/d)$. Define the **absolute** sum
$$
 S(Y)=\sum_{\substack{l,l'\in\mathcal L\\
 0<\|\theta_l-\theta_{l'}\|\le Y/R^3}} |c_l c_{l'}|
$$
with distance on the circle. We take $Y=R^\eta$ for a fixed
$0\le\eta<\beta$. This is only an inner part of the remaining
[correlation (8)](diagonal-v20.md#6-what-remains).
The full cutoff there has $Y=1/(8h)$.

**Result.** For $1/2<\beta<3/4$ and all sufficiently small fixed
$\eta\ge0$ there is a $\delta>0$ such that
$S(Y)\ll (Th)^2 R^{-\delta}$, uniformly in the local interval.
Sections 1–2 alone give this for $\beta<5/7$. Section 3 uses a
second completion at a rational approximation to the label. Neither
estimate uses cancellation between the two labels.

## 1. A large local multiplicity forces a short relation

Let $K_l$ count the labels $l'$ in the indicated neighborhood. Since
$D'=R^2+O(B)$, the grid of denominator $D'$ has spacing much
larger than $Y/R^3$. Each $D'$ therefore contributes at most one
neighbor. At fixed $D'$ the reduction of a fraction is unique. Since
$D\theta_l$ is integral, $k=D'-D$ satisfies
$$
 |k|\ll B,\qquad \|k j/d\|\ll Y/R.
$$
Thus $K_l$ is bounded by the number of points in a fixed box of the
lattice of pairs $(k/B,mR/(Yd))$ with $kj\equiv m\bmod d$.
Its covolume is $R/(BY)=1/(HY)$. With $\lambda_1$ its first minimum,
the [two-dimensional lattice estimate](equal-minors-v20.md#1-a-covering-by-four-dimensional-lattices)
gives $K_l\ll 1+HY+1/\lambda_1$.

In particular, when $K_l\ge L$ for $L$ above a sufficiently large
constant times $HY$, there are integers $q,a,m$ with
$$
 qj-ad=m,\qquad 1\le q\ll B/L,\qquad 0<|m|\ll Yd/(RL),
 \qquad (a,q)=1. \tag{1}
$$
Indeed take a shortest vector and reverse its sign if needed. Neither
coordinate can vanish since $Y/R=o(1)$ and $d/B\to\infty$.
Divide $q,a,m$ by the gcd of $q,a$ if necessary. This also gives
$K_l\ll Yd/R\ll YR$ in this range.

For fixed $d,q$, the number of pairs $(j,m)$ with $j\bmod d$,
$qj\equiv m\bmod d$ and $0<|m|\le M$ is at most $2M$. Only
multiples of $(q,d)$ occur and each has exactly $(q,d)$ preimages.
Thus for each fixed $D,d$,
$$
 \#\{j:K_l\ge L\}\ll dHY/L^2 . \tag{2}
$$
No condition on square divisors is used.

## 2. A first bound

We use
$$
 \sum_D m_D^2\lesssim TR^\gamma,\qquad
 \sum_l|c_l|^2\ll Th,\qquad
 |A_D(j/d)|\ll m_D/\sqrt d . \tag{3}
$$
The first two follow from the [block second moment](diagonal-v20.md#1-parameters-and-coefficients)
and the [signed graph sum](equal-minors-v20.md#4-consequence-for-the-high-frequency-diagonal),
since each block and vector has at most eight images.

For clarity, the pointwise bound in (3) extends to every primitive
block, including nonsquarefree $D$. Take $F=\operatorname{adj}C$,
$A=e^tFe$ a unit modulo $D$, and $s(v)=e^t Fv$. On residues modulo
$D$, the Fourier coefficients of $s\mapsto e_d(j\overline{2A}s^2)$
are bounded by $d^{-1/2}$ by reduction to the odd modulus $d$ and
the quadratic Gauss sum. It suffices to bound
$$
 \sum_{r\bmod D}\left|D^{-1}\sum_{v\equiv\epsilon\bmod 2}
        \phi(v/U)e_D(-rs(v))\right|\ll1 .
$$
By [Poisson summation on a parity class](return-haar-v19.md#3-the-high-frequencies-including-nonsquarefree-minors)
the frequencies before scaling are $D\ell+2rFe$, $\ell\in\mathbb Z^2$.
They belong to $F\mathbb Z^2$ since $D I=FC$ and are distinct as
$(r,\ell)$ vary, by the unit property of $2A$. The absolute sum is
at most a constant times
$(U^2/D)\sum_w(1+U|Fw|/(2D))^{-4}\ll1$ since $|Fw|\gg R|w|$.
Only the pointwise estimate is needed, not a bound on the number
of representations of a dual norm.

By symmetry $S(Y)\le\sum_l K_l |c_l|^2$. For $L_0\gg HY$ with a
sufficiently large constant, apply (3) directly up to $L_0$. For
$L\le K_l<2L$, $L\ge L_0$, apply (2) and the pointwise estimate.
Sum over divisors $d\mid D$ and dyadic $L$ to get
$$
 S(Y)\lesssim L_0 Th + TR^\gamma HY/L_0 .
$$
Choose $L_0=R^{(1+\gamma+\eta)/2}$. Its exponent exceeds that of
$HY$ when $\eta<2\beta+\gamma-1$. Since $Th\asymp R^{3-7\beta/2}$,
we obtain a power saving if also $\eta<5-7\beta-\gamma$.
Both conditions allow a positive $\eta$ for $1/2<\beta<5/7$.

## 3. Completion at the short relation

For a label satisfying (1) put
$$
 \sigma=\frac{RU^2}{d},\qquad P=q+\sigma|m|.
$$
We have $\sigma\gg H$. For each block $C$ of determinant $D$,
$$
 |A_C(j/d)|\ll h\sqrt{(q,D)}\left(\frac1P+\frac{P}{U^2}\right).
 \tag{4}
$$
To prove this, $P_C(v)=Q_C(v)/2$ is an integral polynomial since $a_C,b_C$
are even, so $e_d(j\overline 2 Q_C(v))=e((j/d)P_C(v))$.
Use $j/d=a/q+m/(qd)$, keeping the second term in the smooth weight.
Poisson summation on the classes $v=\epsilon+2z\bmod 2q$, $z\bmod q$,
gives a sum over $n\in\mathbb Z^2$ with prefactor $U^2/(4Dq^2)$.
Up to unit phases its summands are
$$
 \left(\sum_{z\bmod q} e_q(a P_C(\epsilon+2z)+n\cdot z)\right)
 \widehat{\Phi}\big(Un/(2q)\big),\qquad
 \Phi(v)=\phi(v)e\left(t\,P_C(v)/R\right),\quad
 t=\frac{mRU^2}{qd}.
$$
Here $z$ runs through two coordinates. Squaring the complete sum and
differencing in $z$ bounds its square by $q^2$ times the size of the
kernel of $4aF$ modulo $q$. The Smith factors of $F$ are $1,D$ by
primitivity. Hence that size is at most $16(q,D)$, including even $q$.

Write $W=1+|t|=P/q$. Uniformly in these parameters,
$$
 |\widehat{\Phi}(\xi)|\ll W^{-1}(1+|\xi|/W)^{-4}.
$$
For the first factor expand the squared absolute integral using the
difference variable $z$. At fixed $z$ the inner integral has a smooth
amplitude $\phi(v+z)\overline{\phi(v)}$ and frequency $tFz/R$,
apart from a constant phase. Repeated integration by parts bounds it
by $O((1+|t||z|)^{-4})$ since $F/R$ is uniformly positive definite.
The possible $z$ are bounded, so its integral is $O(W^{-2})$. For
$|\xi|$ larger than a sufficiently large fixed multiple of $W$, the
phase divided by $|\xi|$ has gradient bounded away from zero on the
fixed support and uniformly bounded higher derivatives. Four
integrations by parts give $O(|\xi|^{-4})$, which suffices.
Summing over $n$ costs $O(W^{-1}(1+qW/U)^2)$, proving (4).

For fixed $D,d$, choose one relation (1) per label. In $P\le Z$
the sum of $(q,D)$ over the chosen labels is
$$
 \ll \frac Z\sigma\sum_{q\le Z}(q,D)
 \lesssim Z^2/\sigma
$$
by the fixed-$q$ count from Section 1 and the divisor bound.
On $L\le K_l<2L$, (1) gives $P\ll YB/L$. Thus (4), squaring after
summing the $m_D$ blocks and then summing over dyadic $P$, gives
$$
 \sum_{j:\, L\le K_l<2L}|A_D(j/d)|^2
 \lesssim \frac{m_D^2 h^2}{\sigma}
      \left(1+\frac{Y^4 B^2}{L^4}\right).
$$
Multiplying by $2L$, summing over dyadic $L_0\le L\ll YR$, and using
(3) for $K_l<L_0$ now gives
$$
 S(Y)\lesssim Th\left(L_0+R^\gamma Y+
                  \frac{R^\gamma Y^4 B^2}{R L_0^3}\right).
 \tag{5}
$$
Choose $L_0=Y R^{(3-2\beta+\gamma)/4}$. This exceeds $HY$ by a power
since $2\beta+\gamma>1$. The other terms in parentheses are $O(L_0)$.
The sufficient condition is now
$$
 0\le\eta<\min\left(\beta,\frac{9-12\beta-\gamma}{4}\right),
$$
which proves the result.

## 4. What this leaves

The remaining differences have sizes between $Y/R^3$ and $1/(8N)$.
The estimate does not control their signed sum. At $\beta=3/4$ the
last choice of $L_0$ already has the order of $Th$ when $Y=1$.
Moreover, if $\beta\ge4/5$ then $H\gtrsim Th$, so bounding all the
labels up to multiplicity $H$ by the total energy alone cannot give
the desired saving. This is a limitation of this proof. It gives no
lower bound on the actual contribution of those labels.

Smooth averaging of the center over a window of width $N$ does not by
itself eliminate the smallest differences. A normalized average with
density $\rho$ sends $e(n_0\xi)$ to
$e(n_0\xi)\widehat\rho(-N\xi)$ under $n_0\mapsto n_0+Nt$.
If $\rho$ is nonnegative and supported on $[-1,1]$, the multiplier
has real part at least $1/\sqrt2$ throughout $|\xi|\le1/(8N)$.
