# Removing the degenerate quadratic slices

Matching two ternary determinants gives a quadratic equation in two
remaining edges. Here we remove all the slices on which its constant
term after completing the squares vanishes. Such a slice can contain
a line of matches, including the [signed permutations](harmonics-v22.md#3-extracting-the-permutation-contribution).
After those permutations are subtracted the other matches on these
slices save a power in both shift tests. The nondegenerate slices
remain open.

## 1. Statement and the two squares

Use the [local box and test](diagonal-v20.md#1-parameters-and-coefficients)
with $4/7\le\beta\le6/7$ and
$$
 h\asymp R^{-\beta},\quad H=Rh,\quad U=R\sqrt h,\quad
 T=H^2U,\quad X=R/h,\quad N=RU^2,\quad
 \gamma=\max(1-3\beta/2,0).
$$
Write $\lesssim$ for bounds allowing $R^{o(1)}$ losses.
For distinct leading minors $D,E$, take two local completions
$$
 M=\begin{pmatrix}a&u&x\\u&b&y\\x&y&\ell\end{pmatrix},
 \qquad
 M'=\begin{pmatrix}a'&u'&x'\\u'&b'&y'\\x'&y'&\ell'\end{pmatrix}.
$$
Here $C,C'$ are the leading blocks, $u,u'$ are odd, all edges
are $O(U)$ and all diagonals, **including the two even last
diagonals**, are $R+O(H)$ with fixed constants. Write
$$
 D=ab-u^2,\quad E=a'b'-u'^2,\quad W=a\ell-x^2,\quad W'=a'\ell'-x'^2 .
$$
The identities
$$
 a\det M=DW-(ay-ux)^2,\qquad
 a'\det M'=EW'-(a'y'-u'x')^2
$$
show that for equal ternary determinants the equation in $y,y'$ is
$$
 a'(ay-ux)^2-a(a'y'-u'x')^2=a'DW-aEW'. \tag{L1}
$$

Mark an ordered tuple $(C,v,C',v')$, $v=(x,y)^t$, $v'=(x',y')^t$,
if it admits such completions with equal determinant and **both sides
of (L1) zero**, excluding all the signed permutation tuples.
Allow either order of the first two coordinates in each matrix in
testing the condition, counting the union only once.
The last entries are unique for a given tuple by the
[period argument](harmonics-v22.md#3-extracting-the-permutation-contribution).
Indeed the common half-determinant lies in $R^3/2+O(N)$ and is fixed
modulo $\operatorname{lcm}(D,E)\gg R^4/U^2\gg N R^{2\beta-1}$.

In either [gap array](sharp-shift-v22.md#1-statement) $Z_b$ or $Y_i$,
expand both coefficients in their primal vector sums and retain just
these marked tuples or any subset of them. Denote the resulting array
by $F_i(t)$, using a generic index $i$ and gap $t$ for either array.
The original normalizations, cutoffs and phases are unchanged.

**Proposition.** Uniformly for every integer $J\ge1$,
$$
 \begin{aligned}
 \sum_{i,t}|F_i(t)|^2 &\lesssim R^{9-9\beta},\\
 \frac1J\sum_i\sum_{1\le r<J}\sum_t |F_i(t+r)F_i(t)|
 &\lesssim R^{9-10\beta-\sigma},\\
 \sigma&=\min(2-2\beta-\gamma,\ 7/2-4\beta)\ \ge 1/14 .
 \end{aligned} \tag{L2}
$$
In particular for $J\ge R^{-1/4000}X/H^2$ the first line divided
by $J$ is $\lesssim R^{10-12\beta+1/4000}$, saving at least
$1/7-1/4000$ in the exponent against $R^{9-10\beta}$.
This includes the lengths of (G) and (Gw).

## 2. The cost of a set of vector pairs

Let $n_{CC'}$ count the marked vector pairs and put $A=(D,E)$.
For brevity write
$$
 \mathscr S(f)=\sum_{C,C':\,D\ne E}
         \frac{m_D}{m_E}\,f(A)n_{CC'}^2 ,
$$
where $m_D$ counts all primitive blocks at $D$.
For the array $Z$ the two quantities in (L2) are at most, respectively,
$$
 \lesssim \frac X{R^4}\mathscr S(\sqrt A),\qquad
 \lesssim \frac X{R^4}\mathscr S(1/\sqrt A). \tag{L3}
$$
Here $\mathscr S(\sqrt A)$ denotes the choice $f(t)=\sqrt t$.
Indeed, write $D=kd$, $E=le$, $a_b=(d,e)$ for reduced denominators
$d,e$. Each gap has at most $a_b$ lifts and each vector pair has
coefficient bounded by $O(1/(DE))$ before normalization. Thus
$$
 |F_b(g)|\ll \frac{a_b^{3/4}}{R^2m_E}
             \sum_{\det C=D,\ \det C'=E}n_{CC'} .
$$
The number of nonzero gaps is $O(X/(kl a_b))$ by their actual
support $0<|g|<de/(8N)$ and divisibility by $a_b$. Each gap
allows at most $J/a_b$ positive shifts below $J$. On squaring,
Cauchy over block pairs costs $m_Dm_E$. For the diagonal use
$\sqrt{a_b}/(kl)\le\sqrt A$. For the positive shifts use
$1/(kl\sqrt{a_b})\le1/\sqrt A$, since $A\mid kl a_b$ by prime
valuations. This last step needs the narrower support at proper
denominators. Sum over divisor choices to obtain (L3).

For $Y$ the same bounds hold **without** the multiplier $m_D/m_E$:
use $k=l=1$, the full grid fibre bound $A$ and
$\omega_i^{-1}\le1$, with no grouping of block pairs.
Below both estimates follow using the common upper bound $m_D$ for
either multiplier. In the zero-shift estimate for $Z$ we retain the
denominator $m_E$.

## 3. Counting the degenerate slices

We may fix one order of the two coordinates on each side.
Squaring after summing over the four choices costs at most a
constant. We use the estimates
$$
 m_D\lesssim H,\qquad
 \sum_C m_D=\sum_Dm_D^2\lesssim T+H^4\ll TR^\gamma .
 \tag{L4}
$$
The first follows by fixing $(a+b)/2$ and using the two-squares
divisor bound on $((a-b)/2)^2+u^2=((a+b)/2)^2-D>0$.
The second is [the multiplicity estimate](diagonal-v20.md#1-parameters-and-coefficients).
The same estimates hold after reordering coordinates.

**Different first diagonals.** If both squared expressions in
(L1) are nonzero and the left side vanishes, then $a/a'$ is a
rational square. Two distinct positive integers comparable to $R$
with the same squarefree part differ by $\gg\sqrt R$, whereas
$|a-a'|\ll H=o(\sqrt R)$. Thus for $a\ne a'$ one must have
$ay=ux$ and $a'y'=u'x'$. There are $O(1+U(a,u)/a)=O(H)$ choices
of $x$ since $0<|u|\ll U$, and $y$ is determined. The same holds
on the other side. Hence $n_{CC'}\ll H^2$. Using (L4), this part
of the positive-shift estimate costs at most
$$
 \lesssim (X/R^4)H^4 T^2R^\gamma\asymp R^{7-8\beta+\gamma}
$$
up to subpowers.

**A common first diagonal.** Now $a=a'$ and $DW=EW'$. For some
integer $s$ we have
$$
 W=E+sE/A,\qquad W'=D+sD/A,\qquad |s|\ll Ah . \tag{L5}
$$
For each given $s$, $x^2\equiv-W\bmod a$ and
$x'^2\equiv-W'\bmod a$. Once $x,x'$ are fixed, (L1) permits
$O(U)$ pairs $y,y'$.

Let $r_a(c)$ count $|z|\le c_0 U$ with $z^2\equiv c\bmod a$,
using a fixed sufficiently large $c_0$. We need
$$
 \max_c r_a(c)\lesssim \sqrt H,\qquad
 \sum_{c\bmod a} r_a(c)(r_a(c)-2)_+\lesssim H . \tag{L6}
$$
In fact the number of ordered pairs $z,z'$ with equal squares
modulo $a$ but $z'\ne\pm z$ is $\lesssim H$. Factor
$(z-z')(z+z')=aj$ for $0<|j|\ll U^2/R=H$ and use the divisor
bound. This gives both claims, including even $a$.

**Nonzero $s$.** There are $O(Ah)$ choices in (L5), so (L6)
gives $n_{CC'}\lesssim UHAh$ for this part. Another bound is
$n_{CC'}\lesssim UH^2$. Indeed $A\ll U^2$ gives $Ah\ll H^2$.
The progression $-(A+s)E/A\bmod a$ repeats each residue at most
$$
 O(1+Ah\,(a,E/A)/a)\ll H
$$
times, using $E\asymp R^2$. Thus $\sum_{s\ne0}r_a(-W)^2\lesssim H^2$:
use the trivial constant for $r_a\le2$ and charge larger counts
to (L6). The same holds for $W'$, so Cauchy over $s$ proves the
second bound. Together they give
$$
 n_{CC'}^2\lesssim U^2H^2\min(Ah,H)^2\le U^2H^3 Ah.
$$
For fixed $C$ and $A\mid D$, the number of partners with first
diagonal $a$ and gcd $A$ is $\lesssim HU/\sqrt A$, by
[the fixed-diagonal root count](sharp-shift-v22.md#2-upper-bounds).
Hence the positive-shift cost, using (L4) and summing over $A\mid D$,
is at most
$$
 \lesssim \frac X{R^4}\sum_C m_D\, H^4 U^3 h
 \lesssim R^{7-8\beta+\gamma}.
$$

**Zero $s$.** Here $x^2\equiv u'^2$ and $x'^2\equiv u^2\bmod a$.
If $x=\zeta u'$ and $x'=\zeta'u$ for signs $\zeta,\zeta'$, then
$\ell=b'$ and $\ell'=b$ by (L5). Write
$ay-ux=\xi(ay'-u'x')$ with $\xi=\pm1$.
If $\zeta=\xi\zeta'$, then $y'=\xi y$ and the pair is the signed
swap of the last two coordinates, with signs $(1,\zeta,\zeta')$
on the new coordinates. Otherwise $a\mid 2uu'$. There are
$\lesssim H$ such exceptional ordered pairs $u,u'$ for fixed $a$:
factor $2uu'=aj$ with $0<|j|\ll H$. They cost $\lesssim HU^2$
in the sum of $n_{CC'}^2$ at fixed $a,b,b'$.

For the other solutions let $r_*(u)$ count roots $z^2\equiv u^2$
in the indicated interval with $z\ne\pm u$. By (L6) and its proof,
$$
 \sum_u r_*(u)^2\lesssim H^{3/2},\qquad
 \sum_u r_a(u^2)^2\lesssim U+H^{3/2}\ll U
$$
since $H^{3/2}/U\asymp R^{1/2-\beta}$. At least one of the two
root choices must use $r_*$. Summing the squares of the counts,
including the $O(U)$ free choices for the second edges, gives
$$
 \sum_{C,C'} n_{CC'}^2\lesssim H^3 U^2 H^{3/2}U=H^{9/2}U^3
$$
for $s=0$. With $\sup m_D\lesssim H$, the positive-shift cost is
$\lesssim (X/R^4) H^{11/2}U^3\asymp R^{11/2-6\beta}$ up to
subpowers. This finishes the second line of (L2).

## 4. The zero shift and the return estimate

All cases give $n_{CC'}\lesssim H^2U$. For $Z$ use the first bound
of (L3) and
$$
 \sum_{C,C'}\sqrt A\,m_D/m_E
 = \sum_{D\ne E}\sqrt{(D,E)}\,m_D^2\lesssim T^2 .
$$
For $Y$ instead use $\sum_{C,C'}\sqrt A\lesssim T^2$.
These are the [common-factor estimate](gap-covariance-v21.md#2-two-unconditional-bounds)
at full denominators and the [weighted estimate](shift-v22.md#1-weighted-reduction).
Thus the zero shift costs $\lesssim X H^4U^2T^2/R^4
=H^4T^2/R$ up to constants. This proves (L2).

For the prescribed lengths in (G) and (Gw), the normalized squared
norm of the moving averages is the zero shift divided by $J$ plus
twice the signed, triangularly weighted positive-shift sum divided
by $J$. Hence it saves a power by (L2). The triangle inequality
in this norm and the known zero-shift bounds, including the
[permutation bounds (1)](sharp-shift-v22.md#1-statement), show that deleting the
marked tuples preserves the existence of a power saving in either
residual shift condition, in both directions.

More directly, [Cauchy over the moving sums](gap-covariance-v21.md#3-subtracting-the-shift-diagonal)
bounds the square of their contribution to (8), divided by $(Th)^4$,
by the normalized squared norm divided by $R^{9-10\beta}$ up to
subpowers. Take $J=\lceil X/H^2\rceil$ for these tuples alone.
Their contribution divided by $(Th)^2$ is therefore
$\lesssim R^{-1/28}$ uniformly, including $\beta=6/7$.
Summing with the interval lengths gives $O(P^{1-\kappa})$ in
[(9)](diagonal-v20.md#6-what-remains) for every fixed $\kappa<1/84$.
This does not control tuples outside the local completions or
the nonzero right-hand sides of (L1).
