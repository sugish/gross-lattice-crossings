# Folding the lifted gap with arbitrary common factors

We use the [denominator notation](diagonal-v20.md#6-what-remains), the
[full-denominator argument](folded-v21.md) and the counting principle
of [the proper-denominator note](proper-fold-v21.md). Here both the
proper divisors and the common factors are unrestricted. In particular
no inverse of a nonunit determinant residue is used.

## 1. Result

Write $D=kd$, $E=\ell e$, where $d,e>Q$ are the two reduced
denominators. Keep the original primitive blocks, fixed parity, test
function and centre $n_0\ll R^3$. The notation is
$$
 h\asymp R^{-\beta},\quad H=Rh,\quad U=R\sqrt h,\quad B=U^2,\quad
 T=H^2U,\quad N=RB,\quad Q=BH^\tau,\quad
 \gamma=\max(1-3\beta/2,0).
$$
Here $\tau$ is as in the denominator reduction. Let $\mathcal C_I(Y)$
be [(8)](diagonal-v20.md#6-what-remains) with the additional cutoff
$|\xi|\le Y/R^3$ on the signed circular difference $\xi$. Write
$\lesssim$ for losses $O_\epsilon(R^\epsilon)$ for any $\epsilon>0$.

**Proposition.** If $1/2<\beta<6/7$ and $Y=R^\eta$ with
$0\le\eta<\min(\beta,(3-7\beta/2)/2)$, then
$|\mathcal C_I(Y)|\ll (Th)^2R^{-\delta}$ for some $\delta>0$.
The endpoint $\eta=\beta$ is also allowed when $\beta<6/11$,
including the entire triangular support in that case.
The estimate is for a signed sum. It gives no bound for the
outer part beyond this range.

## 2. Gap parametrization without a coprimality condition

Let $d,e$ be arbitrary odd positive integers greater than one.
For a nonzero signed integer $g$ put $q=4|g|$. Use $e_s(x)=\exp(2\pi i x/s)$
also for negative $s$. Consider pairs of units satisfying
$$
 ej-dj'=g\bmod de .
$$
Write $b=(4j)^{-1}\bmod d$ and $c=(4j')^{-1}\bmod e$.
There is a bijection with
$$
 z\in(\mathbb Z/q)^\times,\qquad e=dz\bmod q,\qquad
 \left(\frac{e-dz}{4g},d\right)=1 .
 \tag{G1}
$$
In fact the two mutually inverse residues are
$$
 z=\frac{e-4gb}{d}\bmod q,\qquad z'=\frac{d+4gc}{e}\bmod q .
$$
These fractions are integral by the gap congruence and independent
of the lifts of $b,c$. Their product differs from one by
$4g(ec-db-4gbc)/(de)$, a multiple of $4g$ since
$4gbc=ec-db\bmod de$.

Conversely take $z$ in (G1), choose a lift $z'$ of its inverse,
and put $b=(e-dz)/(4g)$ and $c=(ez'-d)/(4g)$. Both are integral.
If a prime $p\mid e$ divides $c$, then $p\mid d$, and
$c-bz'=d(zz'-1)/(4g)$ implies $p\mid bz'$. If $p\mid q$ then $z'$
is a unit there, which contradicts (G1). If $p\nmid q$ then $p$
divides $b$ directly from its formula, again impossible. Thus $c$
is a unit modulo $e$. Choose representatives $b,c$ each coprime to
$de$ by adjusting independently by multiples of $d,e$ respectively.
This is possible by CRT at primes of the opposite modulus absent
from the first. The changes only replace $z,z'$ by other lifts.
Now $ec-db-4gbc=0\bmod de$ and division by $4bc$ modulo $de$
gives the required gap. This reverses the two maps.

**Character.** Put $|g|=2^v g_0$, $g_0$ odd, and write
$\epsilon(a)=(a-1)/2\bmod2$ for odd $a$. With $\chi$ denoting the Jacobi
symbol and $\chi_8$ the supplementary character at two, one has
$$
 \chi_d(j)\chi_e(j')
 = \chi_8(z)^v\chi_{g_0}(z)
 (-1)^{\epsilon(z)(\epsilon(e)+\epsilon(g_0)+{\bf1}_{g<0})}.
 \tag{G2}
$$
When $v=0$ the factor at two is one. To see this, choose a large
positive lift $b$ coprime to $de$ with $b=e\bmod4$. Recompute the
integer $z=(e-4gb)/d$. It is coprime to $b$ and to $e$, the latter
since $e=dz+4gb$ and $(z,4g)=(b,e)=1$. Also $cz=b\bmod e$.
Thus the left side equals $\chi_{de}(b)\chi_e(z)$. By reciprocity and
$e=dz\bmod b$, this is
$$
 (-1)^{\epsilon(de)\epsilon(b)}\chi_{be}(z)
 =(-1)^{\epsilon(z)\epsilon(e)}\chi_{|z|}(g).
$$
Here $be=1\bmod4$ and $be=4gb^2\bmod z$. Since
$\operatorname{sgn}(z)=-\operatorname{sgn}(g)$, reciprocity once more
gives (G2). At fixed $z$ only $e\bmod4$ is needed in addition to
the gap.

## 3. The rectangular transform at a fixed lifted gap

Take the centred lift $g=de\,\xi$ and set $G=k\ell|g|$. Then
$G=DE|\xi|\ll RY$. Same-minor terms cannot occur since their nonzero
spacing is at least $1/D$. Use the parity formula of
[the Haar note, §3](return-haar-v19.md#3-the-high-frequencies-including-nonsquarefree-minors).
For a contributing vector $w$, write $m=Q_C(w)/2$ and
$M=A(r_w/k)^2$ with $k\mid r_w$ and $Q_C(w)=4A r_w^2\bmod D$.
In particular $k\mid m$ and
$$
 2kM=m/k+t d
$$
for some integer $t$. A prime denotes the corresponding data on the
second side. The numerator-dependent phases in the product are
$e_d(-2M b)e_e(2M' c)$. Substituting (G1), their product is
$$
 e_{4g}(2M z+2M'z')\,e_{4kg}(-t e)\,e_{4\ell g}(-t'd)
 \exp\left(-2\pi i\left(\frac{mE}{4k\ell gD}+
                          \frac{m'D}{4k\ell gE}\right)\right).
 \tag{G3}
$$
For the real phase, central twist, triangle and sharp cutoff use the
[separation in §3 of the full-denominator proof](folded-v21.md#3-reciprocity-and-separation-of-the-real-phase)
with physical gap $G$. In particular, for $X\le G<2X$ partition into
$J=\lceil1+R/X\rceil$ bins of length $O(B/J)$.
The truncation is $|w|,|w'|\le V_1=h^{-1/2}R^\nu$, for arbitrarily
small fixed $\nu>0$. The cost of separation is $\lesssim R^{12\nu}$.

In (G1) use Möbius inversion for the last restriction, with variable
$r\mid d,b$. Equivalently
$$
 r\mid d,e,\qquad e/r=(d/r)z\bmod q .
$$
Use (G2)–(G3) as the extension to this larger set before summing
with $\mu(r)$. This step does not assign inverse numerators to
the nonunit cases.

Put $k_0=k/(k,r)$, $\ell_0=\ell/(\ell,r)$, and let
$T_0=t\bmod k_0$ in $[0,k_0)$. Then
$$
 W=(m/k+T_0 d)/k
$$
is integral, since $r\mid d$ and $t-T_0$ is divisible by $k_0$.
Replacing $(2M,t)$ with $(W,T_0)$ in the finite factors of (G3)
changes the phase by an integer, since $rq\mid e-dz$.
Likewise take $T'_0=t'\bmod\ell_0$ and $W'=(m'/\ell+T'_0e)/\ell$.
At fixed $z$ write
$$
 d/r=\alpha+qi\bmod q\ell_0,\qquad
 e/r=\alpha'+qj_1\bmod qk_0,\qquad \alpha'=\alpha z\bmod q,
$$
where $\alpha,\alpha'$ have standard representatives modulo $q$.
The map $\alpha\mapsto\alpha'$ is a permutation even on nonunits.
Also $e\bmod4$ is determined by $r,\alpha'$. The two phases
$e_{4g}(Wz+W'z')$ may be put into the two input arrays.
Apart from factors of modulus one depending separately on $T_0$
or $T'_0$ for fixed $z,\alpha$, the remaining kernel from
$(i,T_0)$ to $(j_1,T'_0)$ is
$$
 e_k(-\operatorname{sgn}(g) r T_0 j_1)
 \,e_\ell(-\operatorname{sgn}(g) r T'_0 i).
$$
These are complete Fourier matrices of orders $k_0,\ell_0$ with
permuted indices. The norm is $\sqrt{k_0\ell_0}$, including order one.

To make the subsequent Parseval step explicit, fix one bin $I$ and
one separated summand. Let $a_{C,w}$ denote its first-side weights
after removing the factor $O(\sqrt{k}/R)$ from the Gauss normalization.
Thus $|a_{C,w}|\ll h$ on the truncation, and these weights can depend
on $k,\ell,g$ and the two bins, but are independent of $z$.
For each $\alpha,i,T_0$ the input is
$$
 \sum_{C,w}a_{C,w}e_{4g}(Wz)
$$
over the given indices with $D\in I$, $r\mid d$ and $k\mid r_w$.
The extra phase involving $T_0\alpha'$ was already removed by the
matrix norm. Define $Z_{I,r}$ as the sum over $\alpha,i,T_0,W\bmod q$
of the squared total **absolute** weight in each class, using the
uniform majorant $C_\phi h$ instead of $|a_{C,w}|$.
Summing the input squared norms over unit $z$ is bounded by $q Z_{I,r}$
by extending to all $z\bmod q$ and using Parseval. The second array
behaves identically since $z\mapsto z'$ permutes the units.
Cauchy in $z,\alpha$, with the permutation $\alpha\mapsto\alpha'$,
thus costs $q\sqrt{k_0\ell_0}\sqrt{Z_{I,r}Z'_{I',r}}$.
The removed Gauss factors give an additional $O(\sqrt{k\ell}/R^2)$,
so the product of operator and normalization factors is $O(X/R^2)$.

## 4. Checking the collision hypotheses

On the first side, two contributions in a single class have
$d_1-d$ divisible by $rq\ell_0$, hence
$$
 G\mid D_1-D,\qquad
 D_1=D\ \Longrightarrow\ g\mid m_1-m .
$$
Indeed $\ell\mid r\ell_0$, and when $D_1=D$ the formula for $W$
gives $m_1-m=k^2(W_1-W)$ since $T_0$ is fixed. The other side is
symmetric. Dropping the class conditions except for these congruences
and Cauchy over bins and $r$ costs a factor $J$ and at most a
divisor loss, since $r\mid d$ for each contributing first-side block.
The truncation is still subject to the intrinsic condition
$(\operatorname{adj}C)w=0\bmod k$.

For clarity, use dyadic $k\asymp K$, $\ell\asymp L$ and
$X\le k\ell|g|<2X$. These are exactly the collision conditions in
[the counting argument for proper denominators](proper-fold-v21.md#3-counting-folded-collisions).
The sum of the first-side squared majorants over bins, divisors $r$
and these $k,\ell,g$ is bounded by
$$
 \lesssim R^{O(\nu)}\frac{L}{K}
   \left\{ Th\big(X+\min(B,T)\big)
             +TR^\gamma\big(1+B/(JX)\big)\right\}.
 \tag{G4}
$$
The second side has $K/L$ in place of $L/K$.
Cauchy over $k,\ell,g$ cancels these two ratios.
Combining the operator bound with (G4), and dividing by $(Th)^2$,
gives the following bound on a normalized dyadic piece
$$
 \lesssim R^{O(\nu)}
 \left(\frac{XJ(X+\min(B,T))}{R^2 Th}
       +\frac{(XJ+B)R^\gamma}{R^2 T h^2}\right)
 \ll R^{O(\nu)}
 \left(\frac{Y^2}{Th}+\frac{Y}{\sqrt{Th}}
               +\frac{(1+Y/H)R^\gamma}{Th}\right),
$$
up to subpowers, since $XJ\ll RY$ and $BT=R^2Th$.
Each term saves a power by the
[exponent calculation](folded-v21.md#5-exponents-and-limits).
Choosing $\nu$ sufficiently small and summing dyadic ranges proves
the proposition. This does not require a gap to be coprime to either
reduced denominator.
