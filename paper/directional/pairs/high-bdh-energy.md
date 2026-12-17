# A sparse-frequency bound for the high-conductor projection

Write $P^{0.3754}\le U\le\sqrt{2P}$, $V=P/U$ and use the
[rows](strip-balanced-model.md#1-rows-and-weights) and
[character projection](strip-balanced-characters.md#5-a-test-using-only-congruences).
Put $T=P^{0.250125}$, $X=U/T$, $Y=V/T$, $H=P^{0.249875}$.
Thus $X\ll Y$, $X\ge P^{0.125275}$, $H/\sqrt2\le Y\le P^{0.374475}$
and $XY=H^2$. We work with every $g=\operatorname{cond}(\chi^2)>
P^{0.3745}$, including $g=q$ with unrestricted prime powers.

**Proposition.** Complete the short character sum as in
[the interval average, (2)](strip-character-shift.md#2-completing-the-input-at-its-true-conductor).
For each row, conductor, fixed outer quadratic twist, inclusion-exclusion
divisor and rounding frequency, keep **any** at most $P^{0.041}$ integer
frequencies $t$ in that formula, common to all boxes and all characters
$\rho$ at that conductor and twist. The contribution of this selection
in the balanced sum with arbitrary $P^{o(1)}$-bounded coefficients
is $O(P^{1-0.00044+o(1)})$. If selecting separately on each box of
lengths $X,Y$, one may keep $P^{0.030}$ frequencies with the same saving.
In particular the selected part can be dropped in $F_{\rm high}$
at cost $o(B_P)$ after the usual dyadic splits.
The effective frequency range $dg/H$ in the completed sum can be
much longer, so the sign of the remaining contribution is open.

The method uses additive energies of modular square roots, as in
[Kerr–Shkredov–Shparlinski–Zaharescu](https://arxiv.org/abs/2103.09405)
and [Baier](https://arxiv.org/abs/2601.15448). Below we prove an
interval-averaged estimate for arbitrary odd moduli.

## 1. The energy averaged over positions

Let $m>1$ be odd, $m\ll P^{1/2}$ and $m>2\max(X,Y)$.
Partition $[V/2,2V]$ into intervals $J$ of length $Y$, allowing a
shorter end interval. For a fixed unit $\mu\bmod m$ define
$$
 B_J=\{x\bmod m:(x,m)=1,\ \mu x^2\in J\bmod m\},\qquad
 I_J(h)=|\{x\in B_J:x+h\in B_J\}|.
$$
For their additive energies $E(B_J)=\sum_{h\bmod m} I_J(h)^2$,
$$
 \frac1T\sum_J E(B_J)\ll P^{o(1)}(Y^2+Y^4/m).                       \tag{1}
$$

Each integer in $J$ gives at most $2^{\omega(m)}$ unit roots
by simple-root lifting at odd primes. Thus $|B_J|\ll Y P^{o(1)}$.
For $d\mid m$, restrict to shifts with $(h,m)=d$ and put $n=m/d$.
If $d\ge Y$, the integers in $J$ representing $\mu x^2,\mu(x+h)^2$
agree modulo $d$. Each has $O(1)$ possible partners, so
$\sum_{(h,m)=d} I_J(h)\ll YP^{o(1)}$ and the corresponding
second moment is $O(Y^2P^{o(1)})$.

Suppose $d<Y$. Write $h=da$ with $a$ a unit mod $n$.
Count two pairs $x,x+h$ and $x',x'+h$ in a common $B_J$.
The two differences of represented integers are $dz,dz'$
with $|z|,|z'|\le Y/d$. Modulo $n$ we have
$z=\mu(2ax+da^2)$ and hence
$$
 \mu x^2=\overline{4\mu}\,\bar a^2 z^2-\bar2 dz+\bar4\mu d^2a^2.
$$
Bars denote inverses modulo $n$. Subtract the formula with primes.
The result must agree modulo $n$ with an integer $w$ of absolute
value at most $Y$. Put $b=(n,z^2-z'^2)$. There are $O(1+Y/b)$
possible $w$, since its class modulo $b$ is prescribed.
For each $w$ the congruence fixes $\bar a^2$ modulo $n/b$, allowing
at most $b\,2^{\omega(n)}$ choices of $a$, also when $b=n$.

For $L=Y/d\ge1$,
$$
 \sum_{|z|,|z'|\le L} (n,z^2-z'^2)\ll P^{o(1)}(L^2+nL).
$$
The diagonal $z=\pm z'$ costs $O(nL)$. Else bound the gcd by
$(n,z-z')(n,z+z')$ and use
$\sum_{1\le j\le 2L}(n,j)\le 2L\tau(n)$ on each difference and sum.
For fixed $a,z,z'$ there are at most $d^2$ lifts $x,x'$ from
their prescribed classes mod $n$. Temporarily disregarding the
position of $J$ we therefore have at most
$$
 P^{o(1)}d^2(YL^2+nL)\ll P^{o(1)}(Y^3+mY)
$$
possibilities. Each such tuple occurs in $O(1+V/m)=O(V/m)$
intervals, since the integer representing $\mu x^2$ specifies
its interval and $V\gg m$. Divide by $T=V/Y$ and sum over
divisors. This proves (1).

## 2. A bilinear root sum with several frequencies

Let $I$ range over the analogous partition of $[U,2U)$ at scale
$X$, and pair intervals $I,J$ with $O(1)$ partners per interval
on each side. Let $C$ be a fixed unit mod $m$ and $\mathcal L$ a
common set of at most $L=P^{0.041}$ integers prime to $m$,
with distinct residues modulo $m$. We bound the
average, with denominator $T$, of the absolute values of
$$
 S_{I,J}=\sum_{t\in\mathcal L} c_t
 \sum_{\substack{u\in I,v\in J\\(uv,m)=1}}\alpha_u\beta_v
       \sum_{z^2=Cuv\bmod m}e_m(tz),\qquad
 e_m(z)=\exp(2\pi iz/m).
$$
All coefficients have modulus at most one and may depend on
the box. The coefficients $\alpha_u,\beta_v$ are independent of $t$.
We will also use the result for a unit multiple of $\mathcal L$
modulo $m$, since only distinct residues are needed.

At each odd prime power the units have two square classes, so
there are $P^{o(1)}$ compatible pairs of classes. On a pair write
$u=\lambda a^2$, $v=\mu b^2$ modulo $m$ with $C\lambda\mu=w^2$.
Then $z=wab$ gives each root with the same multiplicity
$2^{\omega(m)}$ as $a,b$ vary. This follows from the kernel of
the squaring map. For now suppose $m>2\max(X,Y)$ and put
$A_I=\{a\bmod m:(a,m)=1,\ \lambda a^2\in I\bmod m\}$.
Let $\nu_I(k)$ count $(a,t)\in A_I\times\mathcal L$ with
$w a t=k\bmod m$. Then
$$
 \sum_k\nu_I(k)\ll P^{o(1)} XL,\qquad
 \frac1T\sum_I\sum_k\nu_I(k)^2
 \ll P^{o(1)}\big(XL+X^2L^2/U+X^2L^2/m\big).                       \tag{2}
$$
Indeed the collisions imply $ut^2=u't'^2\bmod m$, with at most
$P^{o(1)}$ lifts per tuple. For fixed $t,t'$ put $b=(m,t^2-t'^2)$.
Then $b\mid u'-u$, and fixing this difference determines $u\bmod m/b$.
Counting over all intervals costs $O((1+X/b)(1+Ub/m))$ per pair.
For fixed unit $t$, $\sum_{t'} b\ll P^{o(1)}m$ even over all unit
residues $t'$, by grouping according to divisors and counting the
roots of $t'^2=t^2$. Use $TX=U$ to get (2).

Write $F_J(k)=\sum_{b\in B_J}\beta_{v(b)} e_m(kb)$ on this pair of
classes, with $v(b)$ the unique representative in $J$.
Fourier orthogonality gives $\sum_k|F_J(k)|^4\le m E(B_J)$.
By Hölder the fourth power of the contribution from this pair is at most
$$
 (\sum_k \nu_I(k)|F_J(k)|)^4
 \le (\sum_k\nu_I(k))^2\sum_k\nu_I(k)^2\,m E(B_J).
$$
Use Cauchy twice to average the fourth roots over the paired boxes,
taking the second and fourth moments separately as in (1) and (2).
After summing over square classes we get
$$
 \left(\frac{\sum_{I,J}|S_{I,J}|}{TXY}\right)^4
 \ll P^{o(1)}\,\frac{L^3}{X}
 \left(1+\frac m{Y^2}\right)
 \left(1+\frac{LX}U+\frac{LX}m\right).                              \tag{3}
$$
If the frequencies vary by box, instead apply the same argument
with $L=1$ to each position on the list and use $\sum_k\nu_I(k)^2
=|A_I|$ pointwise. Thus the bound for a single frequency is valid
even if the unit frequency changes arbitrarily from box to box.

For $P^{0.1}\le m\le 2\max(X,Y)$ use ordinary Fourier orthogonality
on the bilinear kernel $e_m(twab)$ for each $t$. Each $a$ has
at most $1+O(X/m)$ input integers, and the sum of their multiplicities
over $a$ is $\ll XP^{o(1)}$. The analogous bounds hold for $b$.
Consequently
$$
 \frac{|S_{I,J}|}{XY}
 \ll P^{o(1)} L
 \left(\frac m{XY}(1+X/m)(1+Y/m)\right)^{1/2}
 \ll P^{-0.009+o(1)}.
$$

## 3. Retaining the Gauss phase

Fix $g$ in the asserted range and use the decomposition and
completion in [§2 of the interval average](strip-character-shift.md#2-completing-the-input-at-its-true-conductor).
In particular $d$ is the divisor in $j=dm_0$, $(d,g)=1$,
$N=H/d$, and $\rho\bmod g$ runs over all characters with
$\rho^2$ primitive. Absorb the fixed outer quadratic twist and
the unit and modulo four restrictions into the two coefficients,
splitting the latter into two pairs of residue classes. For each
frequency $t$, only $(t,g)=1$ contributes. With $C=(-4d^2)^{-1}\bmod g$,
the character-dependent part after (2) of the linked calculation,
divided by $N$, is exactly
$$
 \frac1g\sum_{\substack{\rho\bmod g\\ \rho^2\ \mathrm{primitive}}}
        \rho(Cuvt^2)\tau(\overline{\rho^2}),\qquad
 \tau(\overline{\rho^2})=\sum_{z\bmod g}^*\overline{\rho^2(z)}e_g(z).
                                                                    \tag{4}
$$
This step requires the full family at fixed conductor and twist.
The smooth transform in that calculation is independent of $\rho$.
Its separated Fourier expansion on each box has summable bounds
uniformly in $t$. The transform also decays rapidly outside the natural range.

For a unit $w=Cuvt^2$ write $g=\prod p^a$ and let
$\gamma_p$ be the inverse of $g/p^a$ modulo $p^a$. Under the
Chinese remainder theorem (4) is
$$
 \frac{\varphi(g)}g
 \prod_{p^a\parallel g}
 \left(
     \sum_{z^2=w\bmod p^a}e_{p^a}(\gamma_p z)
      +\mathbf1_{a=1}\frac{1+(\frac wp)}{p-1}
 \right).                                                          \tag{5}
$$
Indeed extending the local character sum to all characters gives
the root sum by orthogonality. At $a\ge2$, an imprimitive square
has Gauss sum zero by summing over the lifts mod $p^{a-1}$.
At $a=1$, the two characters with principal square have local
Gauss sum $-1$, explaining the plus sign in (5).

Expand the product according to the product $D$ of omitted primes
of exponent one, with $m=g/D$. The correction costs
$P^{o(1)}/D$ and its Legendre symbols separate into factors in
$u$ and $v$. The residual roots combine by CRT into
$$
              \sum_{z^2=Cuv\bmod m} e_m(t\bar D z),
$$
since on the omitted components the additive argument is zero.
If $D>P^{0.05}$, the trivial estimate suffices after summing at
most $P^{0.041}$ frequencies and dividing by $\varphi(D)$.
This includes $m=1$. Otherwise $m>P^{0.3245}$.
Since $dg\mid q$, the natural frequency length $L_0=dg/H$
satisfies
$$
 \frac{L_0}m=\frac{dD}H\ll P^{0.1255+0.05-0.249875}.
$$
Restrict first to $|t-g\alpha|\le P^{0.01} L_0$ with the rounding
frequency $\alpha$ in the completed sum. Outside this interval
the transform and all needed derivatives are smaller than any
fixed inverse power by integration by parts. Inside, distinct
frequencies give distinct residues modulo $m$. Thus (3) applies
with the unit multiplier $\bar D$ in the large-$m$ case.

In the range of (3), $LX/U=L/T=o(1)$.
Its right side, up to $P^{o(1)}$, is at most a constant times
$$
 L^3(1/X + m/(H^2Y)) + L^4(1/m+1/Y^2)
 \ll P^{-0.002275}.
$$
Here $m/(H^2Y)\ll P^{-0.249625}$. For a single frequency that can
vary by box the same fourth power costs $O(P^{-0.125275+o(1)})$,
so the triangle inequality allows $P^{0.030}$ such frequencies.
Both cases save at least $P^{-0.00056875+o(1)}$ relative to
$TXY$, as does the estimate for $m\le2\max(X,Y)$.

Restore $N\le H$ and $1/\varphi(q)$. There are $P^{o(1)}$
divisors and twists, and the additive expansion of the rounding
test has coefficient $1$-norm $O(\log r)$. Since $TXY\asymp qH$,
the total per row before normalization is
$$
 \ll H^2 P^{-0.00056875+o(1)}
 \ll M_r P^{-0.00044375+o(1)}
$$
by $M_r\asymp H^2 P^{-0.000125}$. Sum over rows and multiply by
$P/\mathcal M$ to finish the proof.
