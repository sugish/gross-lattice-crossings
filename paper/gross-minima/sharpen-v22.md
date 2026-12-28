# A stronger diagonal bound for the weighted shifts

We refine the [weighted shift estimate](shift-v22.md#1-weighted-reduction)
by keeping the common divisor in two places. It affects how many
partners can lie in a short arc and which frequencies survive a
finite quadratic Gauss sum. The improvement holds before and after
[removing the signed permutations](sharp-shift-v22.md).

## 1. Result

Use the [primitive blocks and prescribed parity](diagonal-v20.md#1-parameters-and-coefficients),
a fixed real smooth compactly supported test and the notation
of the weighted estimate. Fix $0<\tau<1/3$. In particular
$$
 4/7\le\beta\le6/7,\quad h\asymp R^{-\beta},\quad H=Rh,\quad
 U=R\sqrt h,\quad B=U^2,\quad T=H^2U,\quad X=R/h .
$$
A pair $i=(C,C')$ has $D=\det C\ne E=\det C'$ in $R^2+O(B)$,
$A=\gcd(D,E)$ and physical gap $p=DE\,\xi$, where $\xi$ is the
centered difference of the fractions. Retain reduced denominators greater
than $BH^\tau$ and the same weights $\omega_i$. We write $\lesssim$ for a bound
allowing $R^{o(1)}$ and put
$$
 K=\min\{H^{1/3},R^{(7-8\beta)/6}\},\qquad
 \kappa=\min\{(1-\beta)/3,(7-8\beta)/6\}.
$$

**Proposition.** For $F=Y$ or $F=Y^\circ=Y-Y^{\mathcal P}$,
$$
 D(F):=\sum_{i,p}|F_i(p)|^2
 \lesssim K^{-1}R^2h^2T^2 .                                      \tag{S1}
$$
Here $K\asymp R^\kappa$ with $\kappa\ge1/42$.
The proof below uses no squarefreeness or primality of the minors.

For the existing length $J=\lceil R^{-1/4000}X/H^2\rceil$,
one can therefore discard up to
$R^{\kappa-1/4000-\epsilon}$ nonzero shifts **per block pair**
in (Gw), with a power saving against $J R^{9-10\beta}$, for each
fixed $0<\epsilon<\kappa-1/4000$. At $\beta=6/7$ the exponent
before $\epsilon$ is $1/42-1/4000$, compared with $1/8000$
in the earlier estimate. Section 5 also covers shifts of the
reciprocal gaps. This does not control all nonzero shifts.

## 2. Counting short arcs with a common divisor

The [fourth-moment reduction](shift-v22.md#5-the-shift-diagonal)
bounds $D(Y)$ by
$$
 \sum_C\sum_{j\bmod D\ {\rm retained}}
    |R A_C(j/D)|^4
    \sum_{\substack{C':\,E\ne D\\\|E j/D\|\le c_1/H}}\sqrt{(D,E)}
 \tag{S2}
$$
for a fixed constant $c_1$ depending on the support. The double bars
inside the sum indicate distance to the nearest integer.
For each $C$ the fourth-power sum alone is $\lesssim H^2$.
The [common-divisor tail argument](shift-v22.md#2-divisibility-and-multiplicities)
with threshold $K^2$ gives
$\sum_{i:A\ge K^2}\sqrt A\lesssim T^2/K$.
Indeed in the first range $K^2\le A\le U^{3/2}$ the relative costs
are bounded by $U^{-1/4}+1/K+1/H$, and in the second by
$U^{-3/4}(1+U/H^2)\ll U^{-1/4}$. Here $K\le H^{1/3}\ll U^{1/4}$
throughout the stated range. These pairs satisfy (S1).

Fix $C,j$, write $\theta=j/D$, and let $\mathcal N(\theta)$ be the
inner sum in (S2) restricted to $A<K^2$. Define the approximation size
$$
 W=\min_{q\in\mathbb Z_{\ge1},\ c\in\mathbb Z}
       \max(q,BH|q\theta-c|).
$$
A minimum exists. Choose a minimizing pair, necessarily coprime.
Put $s=qj-cD$ and $r=(q,D)=(q,s)$. We will use
$$
 \frac{\mathcal N(\theta)}{T}
 \lesssim \frac1K+
 \mathbf1_{\{W\le K^2,\ r\ge(W/K)^2\}}\frac{\sqrt r}{W}.
 \tag{S3}
$$

**Obtaining an approximation.** If there are at most $T/K^2$
unweighted partners in this restricted sum, the first term suffices.
Otherwise some pair of diagonals $a',b'$ gives
$\gg U/K^2$ integers $|x|\le c_2 U$ such that
$\|\theta x^2-a'b'\theta\|\le c_1/H$.
The constants are fixed independently of $C,j$.
Take $L=\lfloor c_3 H\rfloor$ with $0<c_3<1/(10(1+c_1))$.
On this arc the square of the absolute value of the normalized
geometric sum of length $L$ is bounded below by a positive constant.
Expanding that square, its constant term costs $O(U/H)=o(U/K^2)$.
Consequently $L^{-1}\sum_{1\le t<L}|S_t|\gg U/K^2$, where
$S_t=\sum_{|x|\le c_2U} e(t\theta x^2)$ and $e(y)=\exp(2\pi i y)$.
Cauchy, then grouping the square by the difference of the two
integers, gives
$$
 U^2/K^4
 \lesssim U+\frac1H\sum_{1\le m\le c_4 HU}
                   \min(U,\|m\theta\|^{-1}).
$$
Here a zero distance contributes $U$. Indeed each nonzero difference
gives a geometric sum with frequency $2t(x-x')\theta$, and each
absolute product $m=2t|x-x'|$ occurs with divisor multiplicity.

For any sufficiently small fixed $\eta>0$ apply Dirichlet approximation
with integer cutoff $\lfloor HB/(K^4R^\eta)\rfloor$. In lowest terms
we get $a_0/q_0$ with
$q_0\le HB/(K^4 R^\eta)$ and
$|q_0\theta-a_0|\le\min(1/q_0,2K^4 R^\eta/(HB))$.
For $q_0\ge2$ split the $m$ range into blocks of length
$\lfloor q_0/2\rfloor$. The samples on each block are separated
by at least $1/(2q_0)$, by comparison with the rational progression.
Thus the last sum is $\lesssim(1+HU/q_0)(U+q_0)$, also valid for
$q_0=1$. After division by $U^2$ the upper bound becomes
$\lesssim 1/U+1/q_0+q_0/(HB)$. Since $K^4/U$ decays by a power
and $q_0/(HB)\le K^{-4}R^{-\eta}$, we get $q_0\lesssim K^4$.
The subpower losses can be taken smaller than $\eta/2$ here.
Letting $\eta$ be arbitrarily small gives $W\lesssim K^4$.

**Using both restrictions on the partner.** We now have $s\ne0$
because the reduced denominator of $\theta$ exceeds $BH^\tau$
and $K^4\ll U$. Every partner satisfies
$$
 |cE+s+s(E-D)/D-nq|\ll q/H
$$
for an integer $n$. Thus $z=cE+s-nq$ is an integer of size
$O(W/H)$ since $|E-D|\ll B$ and $|s|\le WD/(BH)$.
There are $O(1+W/H)$ choices for $z$. For a fixed $z$ and
$l=A\mid D$, the congruences
$cE\equiv z-s\bmod q$ and $E\equiv0\bmod l$ give at most one
class modulo $d=\operatorname{lcm}(q,l)$.
For fixed $a',x=u'$ the variable $b'$ is in an interval of length
$O(Hq/W)$. Indeed $E=a'b'-x^2$ and $a'\asymp R$ give length
$O(qD/(RH|s|))$ from the inequality with fixed $z$, and the
original box gives $O(H)$. The minimum is $O(Hq/W)$ by $B=RH$.

There are $O(1+(Hq/W)(a',d)/d)$ choices for $b'$.
Use $\sum_{a'}(a',d)\lesssim H+d$, obtained by summing over divisors.
After weighting by $\sqrt l$ and dividing by $T$, the cost per $z,l$
is therefore
$$
 \lesssim\frac{\sqrt l}{H}+\frac{(q,l)}{\sqrt l\,W}
 \le\frac K H+\frac{\sqrt r}{W}.
$$
We used $q\le W$, $l<K^2$ and $(q,l)\mid r$.
Sum over $l\mid D$ and the possible $z$.
For $W>K^2$, the result is
$\lesssim (1+W/H)(K/H+1/\sqrt W)\lesssim1/K$ by
$W\lesssim K^4$ and $K^3\le H$. For $W\le K^2$ the $z$ count
is bounded, and $\sqrt r/W\le1/K$ unless $r\ge(W/K)^2$.
This proves (S3).

## 3. The Fourier support of the finite sum

For $W\le K^2$ we prove
$$
 |R A_C(j/D)|\ll
   \sqrt r\left(\frac1{|s|}+\sqrt h+\frac{|s|h}{r}\right).
 \tag{S4}
$$
Write $F_C=\operatorname{adj}C$, $q_C(v)=v^t F_C v/2$ and let
$\varepsilon$ denote the prescribed parity vector. The diagonal
entries of $C$ are even, so the quadratic form is integral.
In the primal sum split $v$ into residue classes
$\varepsilon+2u\bmod 2q$ and use $\theta=c/q+s/(qD)$.
Poisson summation gives
$$
 \begin{aligned}
 A_C(\theta)&=\frac{U^2}{4q^2D}
    \sum_{m\in\mathbb Z^2}G(m) I(Um/(2q)),\\
 G(m)&=\sum_{u\bmod q}
   e\left(\frac{c q_C(\varepsilon+2u)}q+
           \frac{m\cdot(\varepsilon+2u)}{2q}\right),\\
 I(y)&=\int_{\mathbb R^2}\phi(x)
   e\left(\operatorname{sgn}(s)\lambda x^t (F_C/R)x/2-y\cdot x\right)\,dx,
 \qquad \lambda=\frac{|s|RU^2}{qD}\asymp\frac{|s|H}{q}.
 \end{aligned}
$$
Here $\lambda\gg H^{1/3}$ since $s\ne0$ and $q\le K^2\le H^{2/3}$.

On translating $u$ by $z$, the part of the change depending on $u$
is $4c\,u^t F_C z/q$. Let $\mathcal L$ be the kernel of $4cF_C$
on $(\mathbb Z/q)^2$. Primitivity of the block gives Smith factors
$1,D$ for $F_C$. Thus
$$
 r\le|\mathcal L|=(4,q)(4D,q)\le16r.
$$
In $|G(m)|^2$ summing over $u$ at fixed difference kills every
$z\notin\mathcal L$, so $|G(m)|\le q\sqrt{|\mathcal L|}$.
For $z\in\mathcal L$ translation multiplies the sum by a constant,
which must equal one if $G(m)\ne0$. Comparing two nonzero frequencies
$m,m'$ shows $(m-m')\cdot z\equiv0\bmod q$ for every such $z$.
The support is therefore empty or contained in a single coset of
the lift of $\mathcal L^\perp$ to $\mathbb Z^2$. Its lattice index
is $|\mathcal L|$ by finite character orthogonality. This covers
$q=1$, even $q$ and $q\mid D$ without dividing by $2$ modulo $q$.

A disk of radius $t$ contains $O(1+t+t^2/r)$ points of this coset.
If there are two points, the shortest nonzero lattice length
$\ell$ satisfies $1\le\ell\le2t$. The shortest vector is primitive
in the lattice. The lines parallel to it are spaced
$|\mathcal L|/\ell$ apart, giving
$O((1+t/\ell)(1+t\ell/|\mathcal L|))$ points, as claimed.

Uniformly $|I(y)|\ll1/\lambda$. Indeed, in the square of its modulus
fix the difference $z$ and integrate by parts in the other variable
with frequency $\lambda (F_C/R)z$. Its length is $\asymp\lambda|z|$
by the uniform eigenvalue bounds. Integrating
$O((1+\lambda|z|)^{-3})$ over $z$ gives $O(\lambda^{-2})$.
For $|y|>c_5\lambda$ with $c_5$ sufficiently large, integration by
parts in the direction of $y$ gives $O_L(|y|^{-L})$ for any fixed
$L$. The disk bound and a dyadic sum outside the disk therefore give
$$
 |R A_C(\theta)|\ll \frac{H\sqrt r}{q\lambda}
 \left(1+\frac{\lambda q}{U}+\frac{(\lambda q/U)^2}{r}\right).
$$
Since $\lambda q/U\asymp |s|\sqrt h$, this proves (S4).

## 4. Summing the exceptional contribution

Fix $C$. Split the exceptional term of (S3) into dyadic bands
$Y_0\le W<2Y_0$ with $1\le Y_0\le K^2$, and put
$Z=D/(BH)\asymp R^{2\beta-1}$. For fixed $r\mid D$ in this band,
$$
 (Y_0/K)^2\le r\le 2Y_0,\qquad
 r\mid q,\quad q\le 2Y_0,\qquad r\mid s,\quad 0<|s|\le 2Y_0Z .
$$
There are $O(Y_0/r)$ possible $q$. For each such $q$ with
$(q,D)=r$ and each $s$, the congruence $qj\equiv s\bmod D$ has
at most $r$ solutions. Choosing $0\le j<D$ also determines $c$.
Thus the weighted sum of fourth powers from this band and divisor
is bounded, by (S4), by a constant times
$$
 \begin{aligned}
 &\frac{\sqrt r}{Y_0}\frac{Y_0}{r}\, r\, r^2
 \sum_{\substack{0<|s|\le 2Y_0 Z\\r\mid s}}
       \left(|s|^{-4}+h^2+|s|^4 h^4/r^4\right)\\
 &\qquad\ll r^{-3/2}+r^{3/2}h^2 Y_0 Z+
                   r^{-5/2}h^4(Y_0 Z)^5 .
 \end{aligned}
$$
The first term is bounded. The second is $O(K^5/R)$ since
$h^2 Z\asymp R^{-1}$ and $r\le 2Y_0\le 2K^2$.
Here $K\ll R^{1/7}$, so both terms are $O(H^2/K)$.
The third is $O(K^5h^4 Z^5)$ by the lower bound on $r$, and
$$
 K^5h^4 Z^5/H^2\ll K^5 R^{8\beta-7}\le 1/K .
$$
This last inequality uses the second restriction defining $K$.
Summing over the divisors and bands costs only a subpower.

Consequently both terms of (S3) cost $\lesssim H^2 T/K$
in (S2) for a fixed $C$. Summing over the $O(T)$ blocks and
including the large common divisors proves (S1) for $Y$.
The [permutation upper bound](sharp-shift-v22.md#2-upper-bounds)
$D(Y^{\mathcal P})\lesssim T^2/(RH^2)$ and the triangle inequality
give the same estimate for $Y^\circ$.

## 5. Sparse sets of shifts

For each $i$ select directed edges $p\to p'$ on the support with
$1\le p'-p<J$. Suppose each vertex has at most $L$ incoming and
$L$ outgoing edges. By $2|xy|\le |x|^2+|y|^2$ the total absolute
cost in $V_J(F)$, including the weights $1-(p'-p)/J$, is at most
$L D(F)$. Ordinary shifts taken from any list of at most $L$ values
per pair satisfy this degree condition. In particular one can omit
all pairs with $A\ge J/L$, since the shifts are then multiples of $A$.

The same argument applies to differences of **reciprocal labels**.
Write $p/(DE)=u/v$ in lowest terms, $v>1$, and set
$\iota_i(p)=\bar u/v\bmod 1$, where $u\bar u\equiv1\bmod v$.
This map is injective. The label determines $v$ and $u\bmod v$
because it too is reduced, and the centered support fixes $p$.
Thus restricting $\iota_i(p')-\iota_i(p)\bmod1$ to any $L$ choices
per pair also suffices, including when the two reduced denominators
differ. For units modulo $DE$ this is the usual inverse shift
divided by $DE$. Any bounded union of these selections costs
$O(LD(F))$.

Finally $J R^{9-10\beta}\asymp R^{-1/4000} H^2 T^2$. Taking
$L\le R^{\kappa-1/4000-\epsilon}$ gives the asserted power saving
by (S1). The full residual estimate for the other edges remains open.
