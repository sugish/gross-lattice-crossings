# Equal minors and signed permutations

We use the primitive blocks, notation and fixed supports of
[the denominator reduction](diagonal-v20.md). In particular $R$ is the
local radius, $h\asymp R^{-\beta}$, $H=Rh$, $U=R\sqrt h$, $T=H^2U$.
All implicit constants may depend on the supports. This is a paper
argument for a more precise diagonal estimate.

**Theorem.** Fix $1/2<\beta<1$. Consider ordered pairs $(C,v),(C',v')$
with $\det C=\det C'=D$ and $v,v'$ in a fixed box of radius $O(U)$.
Among those satisfying
$$
 Q_C(v)\equiv Q_{C'}(v')\pmod D ,
$$
all but $O(T U^2 R^{-\delta})$ for some $\delta>0$ satisfy
$$
 C'=SCS^t,\qquad v'=Sv
 \tag{1}
$$
for a signed permutation matrix $S$ of size two. This includes
non-squarefree minors. All pairs satisfying (1) are indeed collisions.
Among the pairs satisfying (1), if $C=C'$ and $a\ne b$, the only
choices are $v'=\pm v$ because $u\ne0$. The exceptional set can
contain other collisions even for a single block.

## 1. A covering by four-dimensional lattices

For a fixed pair $C,C'$ of the same minor use the linear coordinates
$s,s'$ and unit values $A,A'$ from §2 of the denominator reduction.
The collision is equivalent to
$s(v)^2\equiv(A/A')s'(v')^2\bmod D$, with division by the unit $A'$.
The map to $(s,s')$ modulo $D$ is surjective. We cover these residues
by $R^{o(1)}$ subgroups, each of index at least $D$ and each consisting
entirely of solutions.

Indeed, at an odd prime power $q^l\Vert D$, write $x=s(v)$, $y=s'(v')$.
If both are multiples of $q^{\lceil l/2\rceil}$ take that subgroup.
Otherwise their valuations are equal to some $k<l/2$. After division,
there are at most two roots $r$ of $r^2\equiv A/A'\bmod q^{l-2k}$
by unique lifting of each simple root. Each gives the subgroup
$$
 q^k\mid y,\qquad x\equiv r y\pmod {q^{l-k}}
$$
of index $q^l$. A lift of $r$ can be chosen arbitrarily. The first
subgroup has index $q^{2\lceil l/2\rceil}$. Multiplying the $O(l+1)$
choices by CRT costs only a divisor bound. Each preimage lattice
$\Lambda\subset\mathbb Z^4$ contains $C\mathbb Z^2\oplus C'\mathbb Z^2$.

Write $\lambda_i$ for its successive Euclidean minima. Then
$\lambda_4\ll R$ and $\prod_i\lambda_i\ge\det\Lambda\ge D$ by
Hadamard's inequality applied to four independent vectors. Its number
of points of length $O(U)$ is
$$
 \ll \prod_{i=1}^4(1+U/\lambda_i)
 \ll 1+U+\frac{U^2}{\lambda_1\lambda_2}
               +\frac{U^3}{R}+\frac{U^4}{R^2}.
 \tag{2}
$$
For the first inequality project away a shortest primitive vector.
Each fibre contributes $O(1+U/\lambda_1)$. The $i$-th minimum of the
projected lattice is at least $\sqrt3\,\lambda_{i+1}/2$, since lifts
can be adjusted to have component in the first direction at most
$\lambda_1/2$ in absolute value. Together with the first vector those
lifts are independent, and every nonzero lift has length at least
$\lambda_1$. Induction gives the bound.

Put $\gamma=\max(0,1-3\beta/2)$, choose
$\gamma<\theta<\beta/2$ and write $L=R^\theta$. By (1) of the
denominator reduction there are $\lesssim TR^\gamma$ block pairs.
Thus the lattices with $\lambda_1\lambda_2>L$ contribute
$$
 \lesssim T U^2 R^\gamma (U^{-1}+L^{-1}+U/R+U^2/R^2),
$$
which saves a power. Here $\beta>1/2$ is exactly what allows the
strict choice of $\theta$ in the denser range.

## 2. Two short vectors force an orthogonal graph

Suppose $\lambda_1\lambda_2\le L$. Take two independent vectors
$(x_1,y_1),(x_2,y_2)$ realizing these minima, with $x_i,y_i\in\mathbb Z^2$,
and write $X=(x_1,x_2)$, $Y=(y_1,y_2)$, $F=\operatorname{adj} C$ and
$F'=\operatorname{adj} C'$. Applying the congruence to both vectors
and their sum gives
$$
 X^t F X=Y^t F' Y .
 \tag{3}
$$
Indeed the differences of the quadratic values are multiples of $D$
and are $O(RL^2)=o(D)$ since $2\theta<\beta<1$. Polarize the exact
equalities. Both matrices $X,Y$ are invertible. Otherwise positive
definiteness and (3) would give a common nonzero vector in their
kernels, contradicting independence.

The first diagonal and mixed entries of $X^tX-Y^tY$ are
$O(\sqrt h\,\lambda_1^2)$ and $O(\sqrt h\,\lambda_1\lambda_2)$ by
(3) and $F/R,F'/R=I+O(\sqrt h)$ entrywise. Both are integers of
size $o(1)$. For the last entry use $\det F=\det F'=D$ in (3), which
gives $(\det X)^2=(\det Y)^2$. The standard Gram determinants agree,
and the common first diagonal is positive. Hence the last entries
agree as well. This avoids any requirement that $\sqrt h\,L^2=o(1)$.

It follows that $S=YX^{-1}$ is rational orthogonal, with common
denominator at most $|\det X|\le L$. Also $F'=SFS^t$, so $C'=SCS^t$
and $a+b=a'+b'$ exactly. Since $\lambda_3\gg R/L\gg U$, every point
of $\Lambda$ in the box is in the span of the two chosen vectors,
hence is of the form $(v,Sv)$.

## 3. Exceptional block pairs

If $S$ is a signed permutation, every such point satisfies (1).
Otherwise write its first row as $(x,y)$. Both entries are nonzero,
one has absolute value at least $1/\sqrt2$ and the other at least
$1/L$. Subtracting the two diagonals of $SCS^t$ gives
$$
 a'-b'=(a-b)(x^2-y^2)+4uxy.
$$
In particular $|u|\ll HL$. Count all possibly exceptional block pairs
as follows.

* If $ab\ne a'b'$, the equal traces leave $O(H^3)$ diagonal quadruples.
  Then $(u-u')(u+u')=ab-a'b'$ allows $R^{o(1)}$ choices.
* If $ab=a'b'$, equal traces force the two diagonal pairs to agree
  up to exchange. We have $u'=\pm u$ and $O(H^3 L)$ possibilities.

The total is $\lesssim T H L/U\ll T R^{\theta-\beta/2+o(1)}$.
By (2) even the full count per such pair is $\lesssim U^2$. This
proves the theorem, with no restriction on parity or sign in the
collision bound on $v,v'$. The primitive and parity conditions on the
blocks are unchanged.

## 4. Consequence for the high-frequency diagonal

Write $w(v)=1_{v\equiv\epsilon\ (2)}\phi(v/U)$. For
$Q=U^2 H^\tau$ as in [§5](diagonal-v20.md#5-removing-every-repeated-fraction),
the conclusion is
$$
 \sum_D\sum_{\substack{d\mid D\\d>Q}}\sum_{j\bmod d}^{*}
       |A_D(j/d)|^2
 = \sum_D \frac1D\sum_{\substack{C,C',v,v'\\
            \det C=\det C'=D\\ \text{condition (1)}}}
         w(v)\overline{w(v')}+O(Th R^{-\delta}).
 \tag{4}
$$
Each pair is counted once, even if more than one $S$ works. Indeed,
orthogonality on the full $D$ grid, including zero, gives the same sum
over all collisions. The theorem and $D\asymp R^2$ bound the error.

To remove $d\le Q$ in this **per-minor** calculation one more estimate
is useful. Let $\Lambda_r=\ker(s\bmod r)$ for $r\mid D$. Its determinant
is $r$ and it contains $C\mathbb Z^2$. Its second minimum is therefore
$O(R)$ and the first is $\gg r/R$. The two-dimensional form of (2)
yields $L(r)\ll1+UR/r$ in the notation of the denominator reduction.
For $r s_1=d$, if $r\le U$, combine $L(r)\ll U^2/r$ with this last
estimate at $s_1$ to get
$$
 L(r)L(s_1)\ll U^2+U^3 R/d .
$$
Exchange the factors if needed. When both exceed $U$ the product is
$O(U^2)$ by (2) of the denominator reduction. By (3) there and orthogonality, the
energy at any one denominator $d$ for a single block is
$\lesssim h(d/R^2+U/R)$. This holds for $d=1$ as well. Summing
by the divisor bound and applying Cauchy–Schwarz within each minor,
the discarded energy is
$$
 \lesssim (T+H^4)h(Q/R^2+U/R)
 \lesssim Th (R^{-\beta/2}+R^{1-2\beta}),
$$
since $\tau(1-\beta)<\beta/2$. This saves a power and proves (4).
The correlations of distinct minors in (8) of the denominator reduction
are a separate question.

## 5. Formal scope

[DiagonalGram](../../lean/GrossCrossings/Directional/DiagonalGram.lean)
checks the recovery of the standard integral Gram matrix in §2 from
(3), equal nonzero determinants, and the first diagonal and mixed
entries, with the first diagonal nonzero.
[DiagonalRefined](../../lean/GrossCrossings/Directional/DiagonalRefined.lean)
checks the real inequalities in §4 for dropping small denominators,
given the two subkernel estimates.
[MatchedRoots](../../lean/GrossCrossings/Directional/MatchedRoots.lean)
proves the prime-power covering and the paired congruences for the
actual block forms. The [trace calculation](../../lean/GrossCrossings/Directional/TraceGram.lean),
[rational conjugacy](../../lean/GrossCrossings/Directional/TraceGramConjugacy.lean),
[small off-diagonal alternative](../../lean/GrossCrossings/Directional/TraceGramBoth.lean)
and [divisor count at equal trace](../../lean/GrossCrossings/Directional/DiagonalTrace.lean)
are separate Lean theorems. The global lattice covering, successive
minima, rounding and asymptotic summation are paper arguments.
The [explicit coefficient](coefficient-v20.md) keeps the support
intersections and parity factors.
