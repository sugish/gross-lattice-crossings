# Removing whole families with a fixed character at the large factor

Use [the row weights](strip-balanced-model.md#1-rows-and-weights) and
[the high projection](strip-balanced-characters.md#5-a-test-using-only-congruences).
Write
$$
 H=P^{0.249875},\quad T=P^{0.250125},\quad
 P^{0.3754}\le U\le\sqrt{2P},\quad V=P/U,\quad X=U/T,\quad Y=V/T.
$$
Thus $XY=H^2$, $X\ge P^{0.125275}$ and $H/\sqrt2\le Y\le P^{0.374475}$.

**Proposition.** After [removing the rows with a cube factor](strip-cubefree.md),
in any retained row $r$ take a factorization $q=fQ$ with $f\le Y$.
Fix **one** character $\lambda$ modulo $q$. Take any subset of
the $\varphi(f)$ characters
$$
                \chi=\lambda\rho,\quad \rho\bmod f                \tag{1}
$$
on units modulo $q$, keeping only
$\operatorname{cond}(\chi^2)>P^{0.3745}$. Give them any scalar
coefficients of modulus at most one. In the bilinear test with
$U\le u<2U$ and coefficients bounded by $P^{o(1)}$ on each factor,
their contribution before multiplication by $P/\mathcal M$ is
$$
                      \ll M_r P^{-0.0002+o(1)}.                   \tag{2}
$$
For example, when $(f,Q)=1$ this fixes the component at $Q$, which
can be a single large prime. Shared primes are allowed as well.
One can vary the splittings and the fixed characters from row to row.
Unions of up to $P^{0.0001}$ families per row still save a power,
by assigning overlaps to the first family containing a character.
For a choice independent of the factor block take $f\le H/\sqrt2$.
Then the reduction of $F_{\rm high}$ to fixed rectangles permits
this deletion at cost $o(B_P)$, keeping conjugate pairs for reality.
This does not sum over all choices of $\lambda$.

## 1. Two second moments

Use [the same box partition and separated frequencies](strip-character-shift.md#2-completing-the-input-at-its-true-conductor).
The $u$ intervals $I$ and $v$ intervals $J$ have lengths $X,Y$,
respectively, except at endpoints, and have boundedly many partners
on either side. Absorb the fixed character $\lambda$ and the two
possible pairs of classes modulo four into the factor coefficients.
For one frequency write
$$
 A_{\rho,I}=\sum_{u\in I}\alpha_{I,u}\rho(u),\qquad
 B_{\rho,J}=\sum_{v\in J}\beta_{J,v}\rho(v).
$$
The coefficients are bounded by $P^{o(1)}$ independently of $\rho$.
By orthogonality $\sum_{J,\rho}|B_{\rho,J}|^2/(TY^2)
\ll P^{o(1)}(1+f/Y)\ll P^{o(1)}$.
For the other side put
$$
 D_\rho(s)=\sum_{(j,q)=1} V_{r,j}(s)\overline{\lambda^2(j)\rho^2(j)},
 \qquad s=(uv-Z_r)/Y_r.
$$
We shall bound, uniformly for $0\le i\le6$ and fixed $s$,
$$
 \frac{1}{TX^2H^2}\sum_I\sum_{\rho\ {\rm selected}}
           |A_{\rho,I}D_\rho^{(i)}(s)|^2
                 \ll P^{-0.000675+o(1)}.                          \tag{3}
$$
Indeed the derivatives through order five are bounded in sup norm
by $\sum_{i=0}^6\int |D_\rho^{(i)}(s)|\,ds$ by compact support.
This last expression can replace $|D_\rho^{(i)}(s)|$ in (3) by
Minkowski, since the support is fixed. Expansion on a doubled box
after a smooth cutoff costs this bound times a summable factor
$O((1+|a|+|b|)^{-4})$ at frequency $(a,b)$. The arguments of
the exponential factors are independent of $\rho$. Cauchy over
characters and partner boxes now gives (2), since
$HTXY/\varphi(q)\ll P^{o(1)} H^2$ and $M_r\asymp P^{-0.000125}H^2$.

By translating $\rho$ we may take $\lambda$ trivial at all primes
whose full prime power in $q$ divides $f$. At a shared prime
$p\mid(f,Q)$ we have $p\parallel f$ and $p^2\parallel q$. If the
local character factors modulo $p$, also absorb it into $\rho$.
Otherwise it and its square are primitive modulo $p^2$. Let $c$
be the product of these latter primes, and let $m_0$ be the
conductor of the part of $\lambda^2$ at primes outside $f$.
Then $\operatorname{cond}(\lambda^2)=c^2m_0$. Put $m=cm_0$,
so $m\mid Q$.

First suppose $fm\le P^{0.499}$. Group by the conductor $h\mid f/c$
of the square of the component of $\rho$ outside $c$, and by
quadratic twists at primes of $f/c$ outside $h$.
There are only $P^{o(1)}$ groups, by the
[local decomposition](strip-balanced-characters.md#4-the-conductor-of-the-square).
Absorb the fixed twists in $A$. Complete $D_\rho^{(i)}$ at
$g=hc^2m_0\le fm$ exactly as in [the shifted estimate, (2)](strip-character-shift.md#2-completing-the-input-at-its-true-conductor).
After dividing by $H$
and removing scalar phases, the sum at each divisor $d$ and additive
frequency is a sum over $t$ with prefactor $1/(d\sqrt g)$, in a
common interval of scale $L_0=dg/H>1$, with rapid decay outside.
The fixed character at $c^2m_0$ enters only as a bounded coefficient
of $t$. The variable part is $\rho_{ch}^2(t)$ with $\rho_{ch}$
modulo $ch$, including the freely varying reductions at $c$.
Apply [the shifted estimate, (1)](strip-character-shift.md#1-a-mean-square-over-the-positions-of-the-short-intervals)
at modulus $ch$ instead of $g$, extending the nonnegative moment to
all characters modulo $ch$. The case $ch=1$ follows by the trivial
bound. The prefactor squared introduces the additional ratio $ch/g$.
Summing the dyadic tails by the triangle inequality as there, we get
$$
 \ll P^{o(1)}\frac {ch}{gd^2}
       \left(\frac{L_0^2}{ch}+\frac{L_0}{X}\right)
 \ll P^{o(1)}\left(\frac g{H^2}+\frac f{HX}\right).
$$
The additive coefficients and divisors cost $P^{o(1)}$ in total.
The exponents here are at most $-0.00075$ and $-0.000675$,
respectively.

## 2. Reduction to a family of plane sums

Assume henceforth $fm>P^{0.499}$. In particular
$m>P^{0.124525}$ and $Q/m\ll P^{0.001}$. Write $\psi$ for the
primitive character modulo $c^2m_0$ inducing $\overline{\lambda^2}$.
For a unit $a\bmod f$ define
$$
 \Lambda_a=\{(j,j')\in\mathbb Z^2:j\equiv a j'\bmod f\},
 \quad
 R_a=\sum_{\substack{(j,j')\in\Lambda_a\\(jj',q)=1}}
 V_{r,j}^{(i)}(s)\overline{V_{r,j'}^{(i)}(s)}
                    \psi(j)\overline{\psi(j')}.
$$
We prove
$$
                         \sum_a^* |R_a|\ll H^2 P^{-0.001+o(1)}.     \tag{4}
$$
To see why it suffices, extend (3) to all $\rho\bmod f$ before
expanding. Orthogonality requires $u\equiv a^2u'\bmod f$.
For fixed $a$ the number of pairs over all intervals $I$ is
$O(U(X+(a^2-1,f))/f)$ by the difference argument in
[the shifted estimate, §1](strip-character-shift.md#1-a-mean-square-over-the-positions-of-the-short-intervals),
since $f\le Y<U$. The term with $X$ gives (4) divided by $H^2$.
For the other term use
$$
 \sum_a^* (a^2-1,f)|R_a|
 \ll \sum_{\substack{4H<j,j'<5H\\(jj',f)=1}}
              (j^2-j'^2,f)\ll P^{o(1)}(H^2+fH).
$$
The last bound follows by counting the at most $2^{\omega(l)}$
square roots of $j^2$ modulo each $l\mid f$ for fixed unit $j$.
After division by $XH^2$ this suffices for (3).

## 3. Short directions and unit conditions

The shortest sup length $l_a$ in $\Lambda_a$ is at most $\sqrt f$
by pigeonholing, and the determinant is $f$. For $Z\ge1$,
$$
 \#\{a:l_a\le Z\}\ll Z^2P^{o(1)},\qquad
 |\Lambda_a\cap[-Z,Z]^2|\ll1+Z/l_a+Z^2/f.                         \tag{5}
$$
For the first bound write a shortest vector as $d(b,c)$ with
$(b,c)=1$. Then $d=f/(f,b-ac)$ by minimality, so $d\mid f$ and
$(c,f/d)=1$. There are at most $d$ choices of $a$ per direction,
and $O((Z/d)^2)$ directions. For the second bound a shortest vector
is primitive in the lattice, and determinants against it lie in
$f\mathbb Z$ in an interval of length $O(Zl_a)$. On each line the
spacing is at least $l_a$, giving (5).
Discard $l_a<\sqrt f P^{-0.001}$ at total cost
$O(P^{o(1)}(H^2P^{-0.002}+H\sqrt f))$ by dyadic summation in (5).

For every remaining $a$ complete a shortest vector to a lattice basis.
Reducing the second vector along the first gives both lengths
$O(f/l_a)$. There is a vector $(b_1,b_2)$ of length
$O_\kappa(\sqrt f P^{0.001})$ with $(b_1b_2,m)=1$. Indeed add an
integer multiple of the second basis vector to the first. At each
prime divisor of $m$ at most two multipliers are forbidden. Neither
coordinate vanishes identically on the lattice modulo that prime
since $a$ is a unit modulo $f$ and $(a,1),(f,0)$ are in the lattice.
Use $2\omega(m)+1$ consecutive
multipliers, fewer than every prime in question by roughness.

Remove $(j,f/c)=1$ by inclusion-exclusion, which handles both
coordinates by the congruence. Terms with divisor $d>P^{0.002}$
cost at most $H^2P^{-0.002+o(1)}$ summed over $a$. Indeed $d$
divides both coordinates, and for fixed $j,j'$ there are at most
$(j',f)$ choices of $a$. Sum using
$\sum_{1\le k\le5H/d}(k,f)\ll(H/d)\tau(f)$ and $(dk,f)\le d(k,f)$.
Remove unit restrictions at primes of $Q$ outside $m$ separately
in both coordinates. We are left with divisibility restrictions
preserved by translation by multiples of some $D\ll P^{0.003}$
coprime to $m$, since one can take $D=d\operatorname{rad}(Q/m)$
with primes dividing $m$ omitted. The character handles primes of
$m$. All divisor counts are $P^{o(1)}$.

## 4. A two-variable Burgess shift

Write $M=H^2/f$, $B=\lfloor m^{1/8}\rfloor$ and
$A=\lfloor \sqrt m\,P^{-0.008}/B\rfloor$. In each remaining sum
translate by $D(b_1,b_2)vw$ with $1\le v\le A$, $(v,q)=1$,
$1\le w\le B$, and average. There are $AP^{o(1)}$ admissible $v$
by inclusion-exclusion. The translation length is
$O_\kappa(\sqrt{fm}\,P^{-0.004})=o(H)$. Thus all translated points
can be taken in $[1,6H]^2$. Expand the two rounding indicators in
additive characters at $O(\log^2 r)$ cost and use ordinary Fourier
inversion of the smooth factors, whose transforms have bounded
$L^1$ norms. This procedure gives no endpoint error, as in
[the smooth one-variable shift](high-right-gram.md#1-a-smooth-burgess-shift).
For each translated point $(n,n')$ and $v$, the sum over $w$
is bounded by the following function. Write $\psi_0$ for the
primitive factor modulo $m_0$, and at $p\mid c$ write
$\psi_p(1+pt)=e_p(A_pt)$ with $A_p$ a unit and $e_p(t)=e(t/p)$.
Define $z=n/(Db_1v)$ and $z'=n'/(Db_2v)$ modulo $c^2m_0$.
Since $\mathbf n=(n,n')$ and $(b_1,b_2)$ both belong to $\Lambda_a$,
$z=z'\bmod p$ at each $p\mid c$. Put $z_p=z'\bmod p$ and
$\Delta_p=(z-z')/p\bmod p$. Use the combined parameter
$\mathbf z=((z,z')\bmod m_0,(z_p,\Delta_p)_{p\mid c})$.
Up to a factor of modulus one the local ratio at $p$ is
$e_p(A_p\Delta_p/(z_p-w))$ if $z_p\ne w$ and zero otherwise.
Thus the function needed is
$$
 S(\mathbf z)=\sup_{\beta\in\mathbb R}\left|\sum_{w=1}^B
       \psi_0(z-w)\overline{\psi_0(z'-w)}e(\beta w)
       \prod_{p\mid c} e_p(A_p\Delta_p/(z_p-w))\right|,
$$
with that zero convention and $e(x)=\exp(2\pi i x)$.

Let $m_{\mathbf z}$ count these points and $v$, dropping the extra
divisibility conditions. Then
$$
  \sum m_{\mathbf z}\ll AM,\qquad \sum m_{\mathbf z}^2\ll AMP^{o(1)}. \tag{6}
$$
Indeed (5) gives the first bound. In a collision of two points
$\mathbf n,\mathbf n'$ with multipliers $v,v'$, the difference
$\mathbf u=v'\mathbf n-v\mathbf n'$ belongs to $m\Lambda_a$.
Indeed the two coordinates are zero modulo $m_0$ and
$(m_0,f)=1$. At $p\mid c$ equality of $z_p$ gives $p\mid u_2$,
hence also $p\mid u_1$. Equality of $\Delta_p$ gives
$b_2 u_1-b_1 u_2=0\bmod p^2$. As $b_1=ab_2\bmod p$ with $b_2$
a unit, this implies $u_1-au_2=0\bmod p^2$. Since $p\parallel f$,
we have $\mathbf u\in p\Lambda_a$ for each such $p$, as required.
Its length is $O(HA)=o(ml_a)$, so it vanishes. If
$v/v'=e_1/e_2$ in lowest terms, the points are $e_1\mathbf t$,
$e_2\mathbf t$ with $\mathbf t\in\Lambda_a$, as $(e_1,f)=1$.
For $k=\max(e_1,e_2)$ there are $O(k)$ such ratios, $O(A/k)$
common multipliers and $O(1+H/(kl_a)+M/k^2)$ choices of $\mathbf t$
by (5). Summing for $k\le A$ proves (6), since $A\ll M$ and
$H/l_a\ll M$.

We have the complete moment
$$
 \sum_{\mathbf z} S(\mathbf z)^{16}
       \ll P^{o(1)}B\left(m^2B^8+mB^{16}\right).                   \tag{7}
$$
As in [the one-variable moment](strip-character-order.md#small-cubefull-part)
use the grid of $B$ frequencies at logarithmic cost, then sum over
the grid. For a fixed frequency expand the moment. Each tuple of
shifts contributes the product of local complete correlations.
The $O(B^8)$ tuples without a singleton cost at most $m^2$ each.
Otherwise fix a singleton $w_i$ and put $D_i=\prod_{j\ne i}|w_j-w_i|$.
The component modulo $m_0$ is the squared absolute value of a
one-variable complete sum. It costs $O(P^{o(1)}m_0(m_0,D_i))$ by
[the square-root gcd bound](high-right-gram.md#1-a-smooth-burgess-shift).
That proof applies verbatim to sixteen shifts, with at most fifteen
roots after clearing denominators and $p>16$ by roughness.
At $p\mid c$ sum over $\Delta_p$ first. This costs $p$ times the
number of admissible $z_p$ with
$\sum_{j=1}^{16}\epsilon_j/(z_p-w_j)=0\bmod p$, where eight signs
are positive and eight negative. If $p\nmid D_i$ the singleton
gives a simple pole, hence at most fifteen solutions. Otherwise use
the trivial bound $p^2$. Multiplying over the primes, the cost is
$$
 \ll P^{o(1)}m\prod_{j\ne i}(m,w_j-w_i).
$$
Summation over each other shift costs $O(B\tau(m))$, giving (7).

Finally apply Hölder with exponents $8/7,16,16$ to
$m_{\mathbf z}^{7/8},m_{\mathbf z}^{1/8},S(\mathbf z)$. By (6) and (7) the
sixteenth power of the bound relative to $M$, after division by
$AB$, is at most
$$
 P^{o(1)}\frac{mB}{AM}
       \ll P^{0.00825+o(1)}m^{-1/4},
$$
since $m/M\ll P^{0.00025}$. This is below $P^{-0.022}$ for
large $P$. Summing over the at most $f$ remaining classes proves (4).
