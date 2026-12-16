# A sharp lower bound for different minima

For the [unequal-minimum problem](unequal-delay.md), write $h_X$ for the
first squared norm where $X$ has more primitive vectors than $Y$. Count
both signs. Put

$$
 A=\frac{4}{\sqrt3},\qquad R=(A-A^{-1})^{-1/2},\qquad
 C=AR=\sqrt{\frac{64}{13\sqrt3}}.
$$

Write $h_F$ for the class number of $\mathbb Q(\sqrt{-p})$ at its
fundamental discriminant.

**Theorem.** For every fixed $0<c<C$ and every sufficiently large prime
$p$, there are

$$
 \gg_c h_F\,\frac{p^{1/8}}{\log p}
 \tag{1}
$$

distinct ordered pairs of maximal-order types with $d_Y<d_X<h_X$ and
$h_X>c p^{3/4}$. In particular, together with the
[geometric upper bound](unequal-sharp.md), the maximum over unequal
minima divided by $p^{3/4}$ **tends to $C$**. For $4/\sqrt6<c<C$ the
order of magnitude in (1) is sharp.

The mechanism is a plane which has index $r$ in its saturation after
transfer to $Y$. Here $r$ is prime and has size $p^{1/8}$. This makes
loss of primitivity in the transferred plane compete with the appearance
of the first vector outside the plane. Section 2 uses a fixed-level
equidistribution input and the additive large sieve. Section 3 gives
a second proof of attainment along infinitely many primes, requiring
only a mean-square theorem for primes in progressions.

## 1. The two lattices

Take a positive definite integral binary Gram matrix

$$
 J'=\begin{pmatrix}d&u\\u&e\end{pmatrix},\qquad de-u^2=4p,\qquad
 s=\min_{v\in\mathbb Z^2\setminus\{0\}}J'(v)<d.
$$

We use either $d\equiv3\pmod4$ or $4\mid d,e$ and $2\mid u$. Let $r$
be an odd prime not dividing $pd$, let $k=r^2$, and choose $0<W<k$
with $W^2\equiv-d\bmod 4k$. The two plane matrices will be $J'$ in $Y$
and

$$
 J=\begin{pmatrix}d&ru\\ru&ke\end{pmatrix}
$$

in $X$. Thus the latter plane maps into the former by
$(a,b)\mapsto(a,rb)$. We now realize both as saturated planes in their
own Gross lattices.

For a binary matrix $F$ of determinant $4mp$ and a two-entry column $q$,
put

$$
 M=\begin{pmatrix}(\operatorname{adj} F+qq^t)/(2m)&q\\q^t&2m\end{pmatrix}.
$$

The [completion identity](fixed-planes.md#1-completion-labels) makes
$M$ positive definite of determinant $2p$. For even integral $M$, the
[even Clifford correspondence](../limits/README.md#1-matrices-short-norms-and-a-common-plane)
gives a maximal order of reduced discriminant $p$ in $B_{p,\infty}$
and the Gross lattice with norm

$$
 G(v,z)=F\left(v-\frac{zq}{2m}\right)+\frac pm z^2,
 \qquad (v,z)\in\mathbb Z^2\times\mathbb Z.
 \tag{2}
$$

In particular the indicated plane is the kernel of the last coordinate.

* For $Y$ take $F=J',m=1$. When $d\equiv3\bmod4$ take $q=(u,1)^t$,
  since $e\equiv-u^2\bmod4$. In the other case take $q=0$.
* For $X$ take $F=J,m=k$ and $q=(x,W)^t$. We need
  $xW\equiv ru\bmod 2k$ and $x^2\equiv-ke\bmod 4k$.
  When $d\equiv3\bmod4$, $W$ is a unit modulo $4k$.
  Solve the first congruence for $x$. Squaring modulo $4k$ gives
  $x^2 W^2\equiv k u^2\equiv kde\bmod4k$, as required.
  In the other case write $W=2V,\ u=2b,\ x=2a$ and solve
  $2aV\equiv rb\bmod k$. Here $V$ is prime to $r$, hence $r\mid a$.
  Both $x^2$ and $ke$ are multiples of $4k$.

For $X$ at $z=\pm1$, complete the square in the first coordinate of $J$.
The cost from the second coordinate alone is at least
$(4kp/d)(W/(2k))^2$. Thus the least norm $L$ of a vector outside its
plane satisfies

$$
 \min\left(\frac{4p}{k},\frac pk+\frac{kp}d\left(\frac Wk\right)^2\right)
 \le L \le \frac pk+\frac{kp}d\left(\frac Wk\right)^2+\frac d4 .
 \tag{3}
$$

For the upper bound choose $z=1$, second coordinate zero and center the
first coordinate. The $4p/k$ alternative covers $|z|\ge2$. Within the
plane, any vector independent of the first basis vector has norm at
least $4kp/d$. Centering a lift of the second basis vector attains
some $g$ between $4kp/d$ and $4kp/d+d/4$.

Fix a sufficiently small $\eta>0$ and require

$$
 \left|\frac{s}{\sqrt p}-A\right|<\eta,\quad
 \left|\frac{d}{\sqrt p}-A\right|<\eta,\quad
 \left|\frac{k}{p^{1/4}}-R\right|<\eta,\quad
 1-\eta<\frac Wk<1 .
 \tag{4}
$$

At the central parameters the three quantities $ks,\ p/k+kp/d$ and
$4kp/d$ divided by $p^{3/4}$ are respectively
$AR=C,\ 1/R+R/A=C$ and $4R/A=3C/4$. Also $4/R>C$. By continuity,
for any fixed $c<C$ we may take $\eta$ small enough that for all large
$p$ in (4),

$$
 d<g<\min(ks,L),\qquad
 c p^{3/4}<\min(ks,L)<p.
$$

We have $d_X=d$ and $d_Y=s$ by (2), since vectors of $Y$ outside
its plane have norm at least $p$. In particular the types are distinct.
Every primitive vector of $X$ of norm below $\min(ks,L)$ lies in the
plane and maps to a primitive vector of $Y$. Indeed if $\gcd(a,b)=1$
and $\gcd(a,rb)>1$, then $r\mid a$, so its image is $r$ times a
nonzero plane vector of $Y$ and has norm at least $ks$.
This norm-preserving injection already proves $h_X\ge\min(ks,L)$.

In fact $h_X=\min(ks,L)$. If $ks\le L$, let $w$ be a shortest
vector of $Y$. It lies outside the image of the plane of $X$ because
$s<d$. Its class modulo the image has order $r$, so $rw$ is primitive
in that image and imprimitive in $Y$. At norm $ks<p$ there can be
no other sign pair in $Y$, by [short-shell uniqueness](../limits/README.md#1-matrices-short-norms-and-a-common-plane).
If $L<ks$, then $L<4p/k$ by (4), so a minimizing lift has $|z|=1$.
It gives a basis together with the two centered plane vectors of norms
$d,g$. Since $Y$ represents both $d$ and $g$, representation of $L$
would contradict [three-norm rigidity](../limits/README.md#1-matrices-short-norms-and-a-common-plane).
This proves the equality.

Finally the plane in $X$ is intrinsic. A shortest vector and a
shortest independent one span it over the reals since $g<L$.
Intersecting with $X$ recovers the plane of determinant $4r^2p$.
Thus the ordered pair determines $Y$, $d$ and $r$.

## 2. Varying the index at a fixed prime

By [the near-hexagonal plane lemma](hexagon.md), for fixed $\eta$
and all sufficiently large $p$ there are $\gg_\eta h_F$ distinct
choices of $Y$ with a plane $J'$ as above satisfying the first two
conditions of (4). Select one for each $Y$. We recall the multiplicity
bound for $d$. Replace the second basis vector by a translate so that
$2|u|\le d$. Then $u^2\equiv-4p\bmod d$ has $p^{o(1)}$ solutions
because $0<d<p$ and $\gcd(4p,d)\le4$. Each choice determines the
binary matrix. The saturated completion at $m=1$ is unique, by the
parities in the [completion identity](fixed-planes.md#1-completion-labels).
Hence the list has multiplicities at most $p^{o(1)}$. Also
$h_F=p^{1/2+o(1)}$ by the class number bounds used in
[the plane count](fixed-planes.md).

Take one residue $i=0$ or $3$ modulo four giving at least half the
list and write $d=4n+i$. Let $a_n$ count its occurrences. Thus

$$
 \sum_n a_n\gg_\eta h_F,\qquad
 \sum_n a_n^2\le p^{1/2+o(1)},\qquad
 \operatorname{supp}(a_n)\subset[1,O(\sqrt p)].
$$

Let $\mathcal R$ consist of the odd primes $r$ with
$|r^2/p^{1/4}-R|<\eta$. The prime number theorem gives
$|\mathcal R|\asymp_\eta p^{1/8}/\log p$. For $r\in\mathcal R$ and
$k=r^2$, let $f_r(n)$ indicate the residue classes modulo $k$ such that

$$
 4n+i\equiv-W^2\bmod 4k,\qquad
 (1-\eta)k<W<k,\qquad r\nmid W.
$$

Only odd $W$ occur if $i=3$ and only even $W$ if $i=0$.
For each $W$ of the required parity there is one residue class of $n$.
These classes are distinct. Two unit square roots modulo $r^2$
agree up to sign, and two integers in this interval cannot add to $k$
or to $2k$. In particular $r\nmid d$ on the support of $f_r$.
The mean of $f_r$ is $\eta/2+O(1/r)$.

Expand $f_r$ in additive characters, with coefficients
$\widehat f_r(j)=k^{-1}\sum_{n\bmod k}f_r(n)\exp(-2\pi i j n/k)$.
Parseval gives $\sum_j|\widehat f_r(j)|^2\le1$.
The frequencies $j/r^2$ with $r\in\mathcal R$ and $0<j<r^2$
are all distinct modulo one. Even after cancellation of a factor
$r$, each reduced denominator is $r$ or $r^2$. Their circular spacing
is $\gg_\eta p^{-1/2}$ by the product of any two denominators.
[Montgomery and Vaughan, Theorem 1](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=1)
therefore gives

$$
 \sum_{r\in\mathcal R}\sum_{0<j<r^2}
 \left|\sum_n a_n\exp(2\pi i jn/r^2)\right|^2
 \ll_\eta \sqrt p\sum_n a_n^2 .
$$

By Cauchy–Schwarz the total contribution of nonconstant terms to
$\sum_{r\in\mathcal R}\sum_n a_n f_r(n)$ is at most

$$
 O_\eta\left(|\mathcal R|^{1/2}p^{1/4}\Big(\sum_n a_n^2\Big)^{1/2}\right)
 \le p^{9/16+o(1)}.
$$

The constant terms contribute $\gg_\eta h_F|\mathcal R|=p^{5/8+o(1)}$.
Every success gives a pair from Section 1, with no duplication by
recovery of $(Y,d,r)$. This proves (1). The argument chooses the index
after fixing the characteristic. It uses no equidistribution theorem at
a growing level.

## 3. An independent construction with the characteristic varying

Here we give a second route to the lower bound for the **upper limit**.
Only Section 1 is needed from the geometric argument. Fix $\eta$ in
(4), take a sufficiently small fixed $0<\delta<\eta$ and let $r$
run through large odd primes. Set

$$
 k=r^2,\qquad D=\frac{13}3 k^2,\qquad x=\frac{3D^2}{16}.
$$

Choose odd $W$ with $(1-\delta)k<W<k$ and $r\nmid W$.
For each such $W$ take all

$$
 D<d\le(1+\delta)D,\qquad d\equiv-W^2\bmod4k.
$$

The residues are distinct by the same square-root argument. They give
$\gg_\delta D$ distinct odd $d$, all $3\bmod4$ and prime to $r$.
We seek

$$
 (1-2\delta)x<p\le(1-\delta)x,\qquad
 (1/2-\delta)d<u<d/2,\qquad (u,d)=1,\qquad
 p\equiv-u^2/4\bmod d .
 \tag{5}
$$

Then $e=(4p+u^2)/d$ is integral, $e<d$, and $J'$ is positive definite
of determinant $4p$. The minimum $s$ is less than $d$ since $s\le e$.
Moreover $e/d=1+O(\delta)$, $u/d=1/2+O(\delta)$, so the binary
form divided by $d$ lies between $1\pm O(\delta)$ times
$v_1^2+v_1v_2+v_2^2$ as a quadratic form. In particular $s/d=1+O(\delta)$.
Since $D/\sqrt x=A$ and $k/x^{1/4}=R$, (4) follows for small enough
$\delta$. This verifies all the conditions on the two lattices.

To prove that (5) can be met, retain $\gg_\delta D$ of the moduli with
$2^{\omega(d)}\le\tau(d)\ll_\delta\log D$, using
$\sum_{d\le2D}\tau(d)\ll D\log D$. Here $\omega$ counts distinct prime
divisors and $\tau$ counts positive divisors. By inclusion-exclusion
there are $\delta\varphi(d)+O(\tau(d))$ allowed $u$, and
$\varphi(d)\ge d/2^{\omega(d)}$. Each class of $-u^2/4$ has at most
$2^{\omega(d)}$ preimages in this interval, since $d$ is odd.
The resulting set $\mathcal A_d$ of reduced residues has size
$\gg_\delta\varphi(d)/\log D$.

Use [the Barban–Davenport–Halberstam theorem in its prime-weighted form](https://arxiv.org/pdf/1201.6007#page=1)
at each of the two endpoints $t$ of (5). For $Q=x/(\log x)^6$ we
have $t/(\log t)^7\le Q\le t$ for large $x$ and $2D<Q$. With
$\theta(t;d,a)=\sum_{p\le t,\ p\equiv a\bmod d}\log p$ over primes,

$$
 \sum_{d\le Q}\sum_{a\bmod d}^{*}
 \left|\theta(t;d,a)-\frac{t}{\varphi(d)}\right|^2
 \ll \frac{x^2}{(\log x)^5}.
$$

The star denotes reduced classes. Our selected $(d,a)$ number
$O(D^2)=O(x)$. Restricting to these classes, subtracting the endpoint
formulas and summing, the main term is

$$
 \delta x\sum_d\frac{|\mathcal A_d|}{\varphi(d)}
 \gg_\delta \frac{x^{3/2}}{\log x}.
$$

The error is $O(x^{3/2}/(\log x)^{5/2})$ by Cauchy–Schwarz.
Thus a prime in (5) exists for each sufficiently large $r$. Letting
$\eta$ tend to zero gives a sequence attaining the sharp constant,
independently of the CM input in Section 2.

## 4. A numerical witness with a short prime certificate

Run `python -B -O paper/directional/pairs/check_unequal_limit.py`
from the repository root. The [checker](check_unequal_limit.py)
uses $r=100003$, $k=r^2$, $W=k-2$ and

$$
 d=4k(4k+2)/3-W^2,\qquad u=(d-1)/2,\qquad e=d-4\cdot277.
$$

It prints both polar matrices and verifies their determinants and
plane restrictions. For the primality of $p=(de-u^2)/4$, a short
chain of complete factorizations of $n-1$ and elements of order $n-1$
modulo $n$ terminates in primes checked by trial division. Indeed
$\varphi(n)\ge n-1$ forces $n$ to be prime here.

The outputs include

$$
 \begin{aligned}
 p   &=35216784231471853689472719518168688018371,\\
 d_X &=433385335740050800407,\\
 h_Y=d_Y &=433385335740050799299,\\
 h_X &=4334113392502420045130036593691.
 \end{aligned}
$$

To see why the arithmetic checks suffice, $2u<d$ makes $e$ minimal
among vectors of $J'$ with second coordinate $\pm1$. Larger absolute
second coordinates cost at least $16p/d>e$. In $X$ the analogous
projection bound $4kp/d>d$ gives minimum $d$. By (3), $L>ke$, and
$ke<p$. The injection of Section 1 works below $ke$. At $ke$, the
second basis vector in $X$ maps to $r$ times the second vector in $Y$.
Short-shell uniqueness gives primitive counts two and zero there.
Thus $h_X=ke$ without enumerating any large shell. Comparing fourth
powers, using $C^4=4096/507$, proves

$$
 1.68592401558<h_X/p^{3/4}<C<1.68592401572 .
$$
