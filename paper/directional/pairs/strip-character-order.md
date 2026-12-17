# Sparse sets of characters, including arbitrary prime-power conductors

Use the [row model](strip-balanced-model.md#1-rows-and-weights) and
the [projection onto characters](strip-balanced-characters.md#1-a-projection-identity).
In particular $R=P^{1/8}$, $H=R^{1.999}$, $q=q(r)\asymp R^4$ is odd
and $c_r\asymp R^{-0.001}$. Write $e(t)=\exp(2\pi i t)$ and
$e_m(t)=e(t/m)$. All intervals in sums are intervals of integers.

**Proposition.** In each row independently, take any subset $\mathcal E_r$
of at most $R^{0.18}$ characters modulo $q$ with
$g=\operatorname{cond}(\chi^2)>P^{0.312}=R^{2.496}$. The contribution
of these sets to $w^{>2}_n$ has total absolute value over $n$ at most
$P R^{-0.003+o(1)}$. The same holds with scalar coefficients of
modulus at most one depending on $r,\chi$. In particular this many
characters per row can be dropped in (B), uniformly in the roughness
exponent. This assertion allows $g$ with unrestricted prime powers.

This also removes small orders. For instance, for fixed $0<\kappa\le1$
and $P^-(q)>R^\kappa$, the number of characters of order at most
$R^{0.03\kappa}$ is at most $R^{0.18}$ for large $R$. Indeed
$\omega(q)\le 5/\kappa$, and there are at most $m^{\omega(q)}$
characters killed by $m$, by cyclicity at each odd prime power.
Sum over $m\le R^{0.03\kappa}$. For $1<g\le P^{0.312}$ one uses the
[small-conductor estimate](strip-balanced-characters.md#4-the-conductor-of-the-square)
instead, which is a bilinear estimate. The proposition does not
control the entire remaining set of characters.

## 1. A mixed short sum

For any primitive character $\psi$ of odd conductor
$R^{2.496}<g\ll R^4$, real $\alpha$ and interval $I\subset[1,5H]$, we prove
$$
 \left|\sum_{n\in I}\psi(n)e(\alpha n)\right|\ll H R^{-0.094}.          \tag{1}
$$
The bound is relative to $H$ even on shorter intervals.
For context, [Kerr, Theorem 1](https://arxiv.org/pdf/1410.3587#page=7)
gives a mixed Burgess estimate for squarefree moduli. We give the
argument here for the full range of moduli, including the additive
twist. If $g\le R^{3.6}$, the Gauss sum formula and a geometric
sum give $O(\sqrt g\log(2g)+H/\sqrt g)$ by completion, as in
[the small-conductor proof](strip-balanced-characters.md#4-the-conductor-of-the-square).
Thus assume $g>R^{3.6}$. Write $c=\prod_{p^a\parallel g,\ a\ge3}p^a$.

### Small cubefull part

Suppose $c\le R^{0.6}$. Put $A=\lfloor R^{1.48}\rfloor$,
$B=\lfloor R^{0.425}\rfloor$. For $z\bmod g$ let
$$
 S(z)=\sup_{\lambda\in\mathbb R}
 \left|\sum_{1\le b\le B}\psi(z+b)e(\lambda b)\right|.
$$
We claim
$$
 \sum_{z\bmod g} S(z)^8\ll R^{o(1)}B\big(gB^4+\sqrt{gc}\, B^8\big).
                                                                    \tag{2}
$$
Indeed on $1\le b\le B$ expand $e(\lambda b)$ in the $B$ characters
$e_B(kb)$, with coefficient $1$-norm $O(\log(2B))$ by the geometric
sum. Bound the maximum of the eighth powers on the grid by their
sum. For a fixed grid point, expand the moment and take absolute
values of the complete $z$ sums. Tuples of eight shifts without
a singleton have at most four distinct entries and cost $O(gB^4)$.

Otherwise pick a singleton $b_i$ and set
$D=\prod_{j\ne i}|b_j-b_i|>0$. At $p^a\parallel g$ with $a\le2$,
$p\nmid D$, the local complete sum is $O(p^{a/2})$. For $a=1$
represent the conjugate factors by exponent $m-1$, where $m>1$ is
the local character order. The monic polynomial has at most eight
distinct roots and has multiplicity $1$ or $m-1$ at $-b_i$.
Apply [Lidl–Niederreiter, Theorem 5.41, reproduced as Theorem 5](https://page.mi.fu-berlin.de/szabo/PDF/SubgraphsPNG.pdf#page=35).
For $a=2$ write $z=x+py$, with $x,y\bmod p$. Ignore forbidden
$x$ where the product vanishes. Primitivity gives
$\psi_p(1+py)=e_p(A_p y)$ for a unit $A_p$. The sum over $y$
vanishes unless
$$
 \sum_{j=1}^8\frac{\epsilon_j}{x+b_j}=0\bmod p,
$$
with four signs $+1$ and four $-1$. The singleton gives a simple
pole so that clearing denominators yields a nonzero polynomial
of degree at most seven. There are at most seven admissible $x$.

Use trivial bounds at all remaining prime powers. By CRT the
cost per tuple is $\ll R^{o(1)}\sqrt{gc}\,(g,D)$, since the extra
factor at a bad prime with $a\le2$ is at most $p$. To sum this loss, replace $(g,D)$ by the product
of the seven gcds and use $\sum_{1\le d\le B}(g,d)\le B\tau(g)$ for each
remaining entry after fixing $b_i$. This proves (2).

Average translations by $ab$, $1\le a\le A$, $(a,g)=1$, $1\le b\le B$.
There are $A R^{o(1)}$ choices of $a$ by inclusion-exclusion.
The endpoint error is $O(AB)=O(HR^{-0.094})$.
After factoring out $\psi(a)$ the inner sum over $b$ is bounded
by $S(z)$, $z=n/a\bmod g$, since the twist has frequency $\alpha a$.
If $m_z$ counts these $(n,a)$, then
$$
 \sum_z m_z\ll HA,\qquad
 \sum_z m_z^2\ll R^{o(1)} HA(1+HA/g).
$$
For the latter count $na'\equiv n'a\bmod g$ by fixing $n,a'$ and
using divisor bounds for each possible positive $n'a\le5HA$.
Hölder gives
$(\sum m_z S(z))^8\le(\sum m_z)^6\sum m_z^2\sum S(z)^8$.
After division by $(HAB)^8$, the bound up to $R^{o(1)}$ is
$$
 ((HA)^{-1}+g^{-1})(g/B^3+\sqrt{gc}\,B)\ll R^{-0.754}.
$$
Indeed $HA\asymp R^{3.479}<g$ and both terms in the second factor
are $O(R^{2.725})$. Taking eighth roots proves (1) in this case.

### Large cubefull part

Let $c>R^{0.6}$. Choose a divisor $D$ with
$$
 \operatorname{rad}(c)\mid D,\qquad D\mid c/\operatorname{rad}(c),
 \qquad R^{0.4}\le D\ll R^{4/3}.
$$
Start with $\operatorname{rad}(c)\le c^{1/3}$. If necessary multiply
successively by available prime factors until first exceeding the
lower threshold. This is possible since $c/\operatorname{rad}(c)
\ge c^{2/3}$. In this latter case each multiplier is below $R^{0.4}$.

Apply van der Corput differencing with step $D$ and
$J=\lfloor R^{0.3}\rfloor$ shifts. Since $DJ=o(H)$, the square of
the left side of (1) divided by $H^2$ is
$$
 \ll J^{-1}+\frac1{JH}\sum_{h=1}^{J-1}
 \left|\sum_{n\in I\cap(I-Dh)}
      \psi(n+Dh)\overline{\psi(n)}\right|.                         \tag{3}
$$
Indeed sum $J$ translates of the zero-extended sequence and use
Cauchy on their common containing interval of length $O(H)$.
The additive phase in the correlation is constant.

Fix $w=Dh$, $F=g/(g,w)$. Thus $R^{1.96}\ll F\ll R^{3.6}$.
At $p^a\parallel g$ put $d=\min(v_p(w),a)$, $k=a-d$. If $k=0$
the local factor is just the restriction $p\nmid n$. For $k>0$
the factor
$$
 G_p(x)=\psi_p(x+w)\overline{\psi_p(x)}
$$
has period $p^k$. On the allowed units the ratio $1+w/x\bmod p^a$
only uses $x\bmod p^k$. We claim
$$
 \left|\sum_{x\bmod p^k}G_p(x)e_{p^k}(tx)\right|\ll p^{k/2}
 \qquad(t\in\mathbb Z).                                             \tag{4}
$$

For $k=1$, $d=0$, the local character is nonprincipal and
$(x+w)/x$ has a simple zero and pole. For $k=1$, $d>0$,
primitivity gives $G_p(x)=e_p(A(w/p^d)/x)$ on units for some
$p\nmid A$. Here the combined additive phase $A(w/p^d)/x+tx$
has a simple pole, precluding Artin–Schreier form. Both bounds
follow from [Mérai–Shparlinski–Winterhof, Lemma 3.1](https://www.ricam.oeaw.ac.at/files/reports/22/rep22-33.pdf#page=9),
with degrees at most two. Omitting zero or a pole costs at most
a constant.

For $k\ge2$ put $m=\lfloor k/2\rfloor$. If $d=0$ then $a=k=2$
by the choice of $D$. Consequently $2(d+m)\ge a$ in every case.
On the subgroup $1+p^{d+m}\mathbb Z\bmod p^a$, multiplication
is additive in the increment, and primitivity gives
$\psi_p(1+z)=e_{p^a}(Az)$ there with $p\nmid A$.
Use $x+p^m y$ with $x\bmod p^m$ admissible, $y\bmod p^{k-m}$.
The multiplicative ratio relative to $x$ has increment
$$
 -\frac{w p^m y}{(x+w)(x+p^m y)}
   \equiv -\frac{w p^m y}{x(x+w)}
          +\frac{w p^{2m} y^2}{x^2(x+w)}\pmod{p^a},
$$
since $d+3m\ge a$. Including the additive twist, the varying phase
is therefore
$$
 e_{p^{k-m}}\left(L(x)y+p^m Q(x)y^2\right),\quad
 L(x)=t-\frac{A(w/p^d)}{x(x+w)},\qquad
 Q(x)=\frac{A(w/p^d)}{x^2(x+w)}.
$$
If $k=2m$, summation forces $L(x)=0\bmod p^m$ and costs $p^m$
per solution. For $k=2m+1$, split $y$ by its residue modulo $p$.
The same condition results, with cost $p^m\sqrt p$ by the quadratic
Gauss sum since $Q(x)$ is a unit and $p$ is odd.
For $d=0$ one has $m=1$ and at most two roots of
$t x(x+w)=A(w/p^d)\bmod p$. For $d>0$ the equation modulo $p$
is $tx^2=A(w/p^d)$ with only simple roots, so there are at most
two lifts modulo $p^m$. This proves (4).

Multiply (4) by CRT and use inclusion-exclusion for the omitted
primes with $k=0$. Each resulting progression has step coprime
to $F$, so the complete Fourier bounds persist under this change
of variables. Ordinary completion, allowing full periods, gives
a correlation bound
$$
 \ll R^{o(1)}\big(\sqrt F+H/\sqrt F\big)\ll H R^{-0.199+o(1)}.
$$
In (3) this gives (1) with room to spare.

## 2. From a single character to sparse sets

For each selected character put
$$
 D_\chi(s)=\sum_j V_{r,j}(s)\overline{\chi(-4j^2)}.
$$
For every fixed $k\ge0$,
$$
 \sup_s |D_\chi^{(k)}(s)|\ll_k H R^{-0.094+o(1)}.                  \tag{5}
$$
Indeed use the primitive inducer of $\overline{\chi^2}$ and remove
the remaining unit conditions by inclusion-exclusion, writing
$j=dm$, $(d,g)=1$. The additive Fourier expansion modulo $r$ of
$C_r(dm)$ has coefficient $1$-norm $O(\log r)$, since the allowed
residues of $2dm$ form an interval and $r\nmid 2d$. The smooth
factors and their $s$ derivatives have bounded total variation in
$m$. Apply (1) and partial summation. The estimate relative to
$H$ suffices for each of the $R^{o(1)}$ divisors $d$.

The functions in (5) have support in a common fixed bounded
interval of $s$. Expand them in a Fourier series on a larger
fixed interval and restrict $n$ to the corresponding window
$s=(n-Z_r)/Y_r$. By (5) the coefficients at frequency $i$ are
$O(H R^{-0.094+o(1)}(1+|i|)^{-2})$. For any fixed coefficients
$z_\chi$, Cauchy and character orthogonality give
$$
 \sum_{n\ \mathrm{in\ window}}
  \left|\sum_{\chi\in\mathcal E_r}z_\chi\chi(n)\right|
 \ll Y_r \left(\sum_{\chi\in\mathcal E_r}|z_\chi|^2\right)^{1/2}.
$$
Indeed cover by $O(Y_r/q)$ complete periods for the second moment.
The Fourier phase is common at each frequency. Sum in $i$ and
divide by $\varphi(q)$, obtaining at most
$$
 R^{o(1)} H^2 R^{-0.094}|\mathcal E_r|^{1/2}
 \ll M_r R^{-0.003+o(1)}
$$
per row. Summing and multiplying by $P/\mathcal M$ proves the
proposition. The additional number of factorizations $n=uv$ and
the allowed coefficients in the balanced test cost only $P^{o(1)}$.
