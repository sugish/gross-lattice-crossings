# Rational conjugacies with perpendicular omitted directions

In the [weighted shift problem](shift-v22.md#1-weighted-reduction)
we can remove a whole family of local repetitions without bounding
the number or the heights of the rational transformations. The key
restriction here is that the two omitted directions are perpendicular.

## 1. Statement

Use the [local boxes and coefficients](diagonal-v20.md#1-parameters-and-coefficients)
with $4/7\le\beta\le6/7$, any fixed vector parity and real smooth
compactly supported test. Thus
$$
 h\asymp R^{-\beta},\quad H=Rh,\quad U=R\sqrt h,\quad
 T=H^2U,\quad N=RU^2,\quad X=R/h .
$$
Write $\lesssim$ for bounds up to $R^{o(1)}$. For a leading block
$C=\left(\begin{smallmatrix}a&u\\u&b\end{smallmatrix}\right)$,
$a,b$ are even integers in $R+O(H)$, $u$ is odd and $O(U)$, and
$v\in\mathbb Z^2$ in the support has length $O(U)$. Use the same
conditions on $C',v'$. Write $D=\det C$, $E=\det C'$ and require
$D\ne E$. Set
$$
 M(C,v,\ell)=\begin{pmatrix} C&v\\v^t&\ell\end{pmatrix}.
$$
Consider the ordered tuples $(C,v,C',v')$ admitting even integers
$\ell,\ell'=R+O(H)$, both with fixed implied constant, and a matrix
$g\in O_3(\mathbb Q)$ such that
$$
 M(C',v',\ell')=g M(C,v,\ell) g^t,\qquad g_{33}=0,
 \qquad g\ \text{is not a signed permutation}.
$$
The matrix may depend on the tuple. Count each tuple once, also if
it has several witnesses. Let $\mathcal R$ be **any subset** of
these tuples, for instance those left after deleting the
[signed permutations](harmonics-v22.md#3-extracting-the-permutation-contribution).
Let $n_i$ count its vector pairs at $i=(C,C')$.

**Proposition.** The first two counts satisfy
$$
 \sum_i n_i\lesssim H^4U^2,\qquad
 \sum_i n_i^2\lesssim H^4U^3. \tag{Rat1}
$$
Consequently their contribution to the [signed sum (8)](diagonal-v20.md#6-what-remains)
has absolute value $\lesssim Th\sqrt h$, saving a power even
relative to $Th$. For the [weighted array](shift-v22.md#1-weighted-reduction)
let $Y_i^{\mathcal R}(p)$ keep just these tuples after expanding
the two vector sums. At the prescribed
$J=\lceil R^{-1/4000}X/H^2\rceil$,
$$
 \begin{aligned}
 \frac1J\sum_i\sum_{1\le r<J}\sum_p
   |Y_i^{\mathcal R}(p+r)Y_i^{\mathcal R}(p)|
    &\lesssim R^{4-9\beta/2},\\
 \frac1J\sum_{i,p}|Y_i^{\mathcal R}(p)|^2
    &\lesssim R^{6-8\beta+1/4000}.
 \end{aligned} \tag{Rat2}
$$
Both bounds save a power against $R^{9-10\beta}$. They imply that
deleting these tuples preserves the existence of a power saving
in (Gw), including for the residual after the signed permutations.

## 2. An integral intermediate block

Write $e=(0,0,1)^t$, $k=g^te$, $k'=ge$. Both $k$ and $k'$ are
horizontal unit vectors by $g_{33}=0$. Take $w=e\times k$ and
$w'=gw$. Then $w'$ is horizontal since $w$ is orthogonal to $k$.
The transformation carries the orthonormal frame $(w,k,e)$ to
$(w',e,k')$. Identify horizontal vectors with their first two
coordinates. In the bases $(w,k)$ and $(w',k')$ the leading blocks are
$$
 \begin{pmatrix}z&B\\B&\ell'\end{pmatrix},
 \qquad
 \begin{pmatrix}z&B'\\B'&\ell\end{pmatrix},
 \qquad B'=w^t v .
$$
In particular $z=a+b-\ell'$ is an integer in $R+O(H)$.
Both $B$ and $B'$ are rational because the frames are rational.
Their squares $z\ell'-D$ and $z\ell-E$ are integers, so the entries
themselves are integers. Each is $O(U)$ by the original bounds
on $C-RI$ and $C'-RI$.

For fixed $C$, there are $\lesssim1$ possible $(z,B,\ell')$ since
$$
 (2z-\operatorname{tr} C)^2+(2B)^2
   =(\operatorname{tr} C)^2-4D=(a-b)^2+4u^2>0 .
$$
Use the two-squares divisor bound and the trace. Each choice gives
only $O(1)$ frames $(w,k)$, since a real symmetric matrix with
distinct eigenvalues has at most four orthogonal automorphisms.
For fixed $z$, choose $\ell,B'$ in $O(HU)$ ways. These fix the
trace and determinant of $C'$. The same positive two-squares identity
for $(a'-b',2u')$ gives $\lesssim1$ possibilities for $C'$ and then
$O(1)$ target frames. Thus there are $\lesssim HU$ partners per
source. For a fixed pair of blocks the frame choices are
$\lesssim1$, by the two-squares count applied to each block
separately. Once the frames are fixed so is $g$.

## 3. Spacing on the free line

If both $w,w'$ are signed coordinate vectors, the frame correspondence
makes $g$ a signed permutation. By symmetry it suffices to count
witnesses where $w$ has two nonzero coordinates. For witnesses with
only $w'$ of this kind reverse the pair and use $g^t$. We may add the
two bounds, using $(x+y)^2\le2x^2+2y^2$ for the second moment.

Write $w=(m,n)/d$ with minimal positive denominator. Then
$m^2+n^2=d^2$ and $(m,n)=1$, since a common prime would also divide
$d$. In particular $|w_1 w_2|\ge1/(\sqrt2 d)$. The equality
$$
 z=a w_1^2+2u w_1 w_2+b w_2^2=R+O(H)
$$
gives $d\gg |u|/H$. The line $w^t v=B'$ has integer points spaced
by $d$ when nonempty, since its primitive direction is $(n,-m)$.
Hence there are at most
$$
 O(1+U/d)\ll U\min(1,H/|u|)
$$
possible $v$. Each fixes $v'$ by conjugation since $\ell$ and $g$
are fixed. For the oriented count the $j$-th moment, $j=1,2$, is
therefore at most, up to subpowers,
$$
 H^2\,(HU)\,U^j
 \sum_{0<|u|\ll U}\min(1,H/|u|)^j
 \lesssim H^4 U^{j+1}.
$$
The logarithm for $j=1$ is harmless. This proves (Rat1).

## 4. From the counts to the signed sums

For (8) expand at a fixed tuple. The coefficient prefactor is
$O(1/(DE))$. The full fraction grids map to centered differences
with multiplicity $A=(D,E)$ and spacing $A/(DE)$.
Thus $0<|\xi|<1/(8N)$ leaves $O(DE/N)$ numerator pairs, also
after restricting to high denominators. Equal fractions are absent
since a common retained denominator would divide $D-E$.
The cost per tuple is $O(1/N)$ in absolute value. By (Rat1)
the total is $\lesssim H^4 U^2/N=Th\sqrt h$. This argument requires
no sign assertion for the retained terms.

For $Y_i^{\mathcal R}$ a physical gap $p=DE\,\xi$ has at most $A$
lifts, and $\omega_i\ge1$. Consequently
$$
 |Y_i^{\mathcal R}(p)|\ll \frac{n_i A^{3/4}}{R^2\sqrt{\omega_i}}.
$$
There are $O(X/A)$ nonzero gaps since $A\mid p$. Each has at most
$J/A$ positive shifts below $J$ landing on another such gap.
Thus the first quantity in (Rat2) is
$$
 \ll \frac X{R^4}\sum_i\frac{n_i^2}{\sqrt A\,\omega_i}
 \lesssim XH^4U^3/R^4 .
$$
The second is at most $O(X/(JR^4))\sum_i\sqrt A\,n_i^2$.
Use $A\le |D-E|\ll U^2$ and $X/J\le R^{1/4000}H^2$.
These are the stated powers. The first exponent is below the
target by $5-11\beta/2\ge2/7$ and the second by
$3-2\beta-1/4000>0$.

Finally use the [moving-square identity](sharp-shift-v22.md#1-statement)
$B_J(F)=(D(F)+2V_J(F))/J$. Its square root is a norm on finitely
supported arrays by the moving-sum formula. The diagonal $D(F)/J$
already saves a power for $F=Y$ by the
[weighted diagonal estimate](shift-v22.md#1-weighted-reduction),
and also for the residual by the
[permutation bound](sharp-shift-v22.md#2-upper-bounds). The same
holds after deleting $\mathcal R$ by (Rat2). Thus (Gw) is equivalent
to a power saving for $B_J$ in each case. The triangle inequality
and (Rat2) prove the deletion assertion in both directions.

These bounds do not decide (Gw) for the remaining tuples. They cover
all rational orthogonal witnesses with perpendicular omitted directions
apart from signed permutations, including those giving equal traces
of the leading blocks. They do not treat arbitrary nonperpendicular
witnesses or an entire equal-trace family without this geometric
condition.
