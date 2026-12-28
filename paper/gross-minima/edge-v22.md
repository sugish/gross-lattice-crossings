# Repeated scalar translates and a short difference of edges

For a pair of symmetric ternary matrices the difference of the two
determinants after the same scalar translation is a polynomial of
degree at most two. Equality at three distinct translates therefore
forces equality of the characteristic polynomials. Here we bound
several families of these repeated matches, including all the
degenerate quadratic slices defined below. We give separate applications
to the distinct-minor sum and to the scalar-translate pair count.

## 1. A count of ordered pairs

Let $H=Rh$, $U^2=RH$, $h\asymp R^{-\beta}$,
$1/2<\beta\le6/7$. In this note write
$$
 X=H^3U^3,\qquad N=RU^2,\qquad M=X/N=H^4/U.
$$
Thus $X$ is the box volume, as in the
[scalar-translate count](circle-v20.md#1-the-polynomial-sampled-in-three-frequencies).
Write $\lesssim$ for an upper bound allowing $R^{o(1)}$ losses.

Consider **ordered** pairs of integral symmetric matrices $A,A'$
with all diagonal entries $O(H)$ and all off-diagonal entries $O(U)$.
Require that their characteristic polynomials agree. Put
$$
 Y=A+A',\qquad Z=A-A'=
 \begin{pmatrix}d&u&x\\u&e&y\\x&y&g\end{pmatrix},
 \qquad d+e+g=0.
$$
Define $w=(u,x,y)^t$ and
$$
 B_Z=\begin{pmatrix}-g&y&x\\y&-e&u\\x&u&-d\end{pmatrix},
 \qquad P_Z=-w^t\operatorname{adj}(B_Z)w.
$$

**Proposition.** For $0\le L\ll U$ the number of these pairs
satisfying **any** of the following conditions is
$$
 \lesssim X+H^5U^2(1+L). \tag{E1}
$$

* $Z$ is singular.
* $P_Z$ is an integer square, including zero.
* At least one of $|u|,|x|,|y|$ is at most $L$.

One may test membership after conjugating $A'$ by any signed
permutation, taking the union over all such choices. In particular
the edge condition allows any edge on one side to be within $L$ of
either sign of any edge on the other side. These transformations
preserve the characteristic polynomial and the bounds on the entries.
There are only constantly many choices. We prove the bound in each
fixed orientation. For the first two conditions alone the bound is
$\lesssim X+H^5U^2$.

## 2. Quadratic slices

As in [the simultaneous reduction](circle-v20.md#5-the-exact-pair-count-and-its-quadratic-slices),
equality of the characteristic polynomials is equivalent to
$$
 \operatorname{tr}Z=0,\quad \operatorname{tr}(YZ)=0,\quad
 q_Z(Y):=\operatorname{tr}((\operatorname{adj}Y)Z)=-\det Z. \tag{E2}
$$
Indeed the first two equations give equal traces and equal second
elementary symmetric functions. The difference of the determinants
of $(Y+Z)/2$ and $(Y-Z)/2$ is $(q_Z(Y)+\det Z)/4$.
The change from ordered pairs to $(Z,Y)$ is injective, so dropping
the integrality conditions on the *halves* can only increase the count.

First dispose of the singular differences. The argument in
[Sections 9.1 and 9.2](circle-v20.md#9-removing-all-singular-differences)
gives $\lesssim H^2 U+U^2$ choices of singular $Z$ before comparing
$H^2$ with $U$. For each nonzero such $Z$ one of two lines determined
by $Z$ must be an eigenline of $Y$. The ordinary lines cost $O(H^3 U)$
choices per $Z$. For lines in directions given by permutations of
$(1,\pm1,0)$ the same argument counts $O(HU)$ possible $Z$ and
$O(H^2 U^2)$ choices of $Y$ per $Z$. Adding $Z=0$ gives
$\lesssim X+H^5 U^2$ in the present range. This uses only the
equal-polynomial part of that argument.

Henceforth $\det Z\ne0$. On the rational vector space
$$
 \mathcal W=\{Y:\operatorname{tr}(YZ)=0\}/\mathbb Q I_3
$$
the form $q_Z$ is nondegenerate of dimension four. Indeed its rank
on the six symmetric entries is six by diagonalizing $Z$ over the
reals, and $q_Z(Y+tI_3)=q_Z(Y)-t\operatorname{tr}(YZ)$. Hence
the indicated hyperplane is the polar orthogonal of the isotropic
line $\mathbb Q I_3$ and has exactly that radical.
When $w=0$ there are $O(H^2)$ choices of $Z$ and $O(H^2)$
diagonal triples of $Y$ by the trace equation. A nonconstant
quadratic in the three remaining entries gives $O(U^2)$ choices
by the elementary polynomial zero bound.

Take $w\ne0$. At fixed diagonal of $Y$ its edge vector
$v=(Y_{12},Y_{13},Y_{23})^t$ lies on the affine plane
$$
 2w^t v=-dY_{11}-eY_{22}-gY_{33}.
$$
In $\mathcal W$ the parallel plane $V$ is the two-dimensional
subspace of classes represented by zero diagonal and $w^t v=0$.
It is precisely the kernel of the map to the two diagonal differences
$(Y_{11}-Y_{33},Y_{22}-Y_{33})$. The quadratic part in $v$ is
$v^t B_Z v$. For any rational basis $v_1,v_2$ of $w^\perp$,
$v_1\times v_2=\lambda w$ with $\lambda\ne0$. The determinant of
the restricted binary matrix is $-\lambda^2 P_Z$, by the cofactor
identity. Thus the restriction is singular exactly at $P_Z=0$.
When it is nonsingular its zero cone has rational lines exactly
when $P_Z$ is a square.
[EdgeDiscriminant](../../lean/GrossCrossings/Directional/EdgeDiscriminant.lean)
checks the integer cofactor computation, the Gram determinant in
this plane and the factorization (E3) below.

We use the uniform binary norm bound from
[Section 9.1](circle-v20.md#91-counting-the-differences).
A nonsingular binary rational quadratic form equal to a nonzero
constant has $\lesssim1$ integer solutions in polynomially bounded
ranges when the rational data have polynomial height in $R$.
After clearing denominators and completing a square it is enough
to count $z^2-k t^2=m$ with $km\ne0$, using the divisor bound for
square $k$ and the ideal and unit argument there otherwise.
A fixed integral shear makes a diagonal coefficient nonzero if
necessary. Affine translations of polynomial height are harmless
after clearing denominators. All changes of coordinates here
involve systems of bounded dimension with polynomially bounded
integral inputs. In an edge plane one may keep two integer entries
and solve for the third. In a quotient by scalars one may take
the last diagonal to be zero.

## 3. Counting the exceptional differences

Expansion, using $d+e+g=0$, gives
$$
 4P_Z=(2u^2-2x^2-2y^2-de)^2-(4x^2-e^2)(4y^2-d^2). \tag{E3}
$$
The definition of $P_Z$ is invariant under simultaneous permutation
of the matrix coordinates, since this also permutes the edge coordinates.

**Zero discriminant.** There are $\lesssim H^2 U+U^2$ differences
with $P_Z=0$. For zero diagonal, fix $x,y$ and solve (E3) for $u$.
Otherwise permute so that $d,e\ne0$, possible by trace zero.
For each fixed diagonal, if either factor in the product vanishes
there are $O(U)$ choices for $x,y$ in total and $O(1)$ choices
of $u$ per pair. Otherwise fix $x$ and let $k$ be the signed
squarefree part of $4x^2-e^2$. The product in (E3) is a square, so
$4y^2-d^2=kz^2$ for an integer $z$. The binary norm bound applies
since $d\ne0$, leaving $\lesssim1$ choices of $y$ and then $O(1)$
of $u$.

For each fixed diagonal of $Y$, the polynomial $q_Z(Y)+\det Z$
on the edge plane is not identically zero. Indeed if it were,
$V$ would be totally isotropic and the translating vector would
lie in $V^\perp=V$ in $\mathcal W$. The constant value of $q_Z$
would then be zero, contradicting $\det Z\ne0$. Hence there are
$O(U)$ solutions on the plane, by counting zeros in the two free
coordinates. The total cost is $\lesssim (H^2 U+U^2)H^3 U$.

**Nonzero square discriminant.** In fact the number of $Z$ with
any square $P_Z$ is $\lesssim H^2 U^2$. Fix $d,e,x,y$ in (E3).
When the product on the right is nonzero, factor the difference
of the two squares with terms $2u^2-2x^2-2y^2-de$ and $2\sqrt{P_Z}$.
The divisor bound gives $\lesssim1$ possibilities for $u$.
If the product is zero, one of $x,y$ has $O(1)$ choices and we
may take all $u$.

For every $P_Z\ne0$ we have $\mathcal W=V\perp V^\perp$,
with both summands nondegenerate. The coordinate in $V^\perp$
is fixed by the diagonal differences, which give rational linear
coordinates there. Write this component as $b$. At nonzero
level $-\det Z-q_Z(b)$ the binary norm bound on the translated
edge plane gives $\lesssim1$ solutions. At level zero, a nonsquare
$P_Z$ gives only the origin in $V$. For a square $P_Z$, the
degenerate level may contain two lines, costing $O(U)$ edge
choices. But the possible diagonal differences then satisfy
$$
 q_Z(b)=-\det Z\ne0.
$$
This is itself a nonsingular binary norm equation, so we have
$\lesssim1$ choices of the integer diagonal differences, hence
$\lesssim H$ choices of the full diagonal of $Y$. The total over
nonzero square discriminants is therefore
$\lesssim H^2 U^2(H^3+HU)=H^5 U^2+X$ up to subpowers.

**Short edge difference.** Only nonsquare $P_Z$ remains.
There are $O(H^2 U^2(1+L))$ choices of $Z$ with one short edge.
Each has $O(H^3)$ diagonal triples of $Y$ and $\lesssim1$ edge
choices per triple by the preceding argument. This proves (E1).

## 4. Application to the distinct-minor sum

In [the distinct-minor sum (8)](diagonal-v20.md#6-what-remains)
expand the primal vector coefficients. Mark ordered tuples
$(C,v,C',v')$ admitting local completions
$$
 \mathcal A=\begin{pmatrix}C&v\\v^t&\ell\end{pmatrix},\qquad
 \mathcal A'=\begin{pmatrix}C'&v'\\v'^t&\ell'\end{pmatrix}
$$
with even $\ell,\ell'=R+O(H)$, equal characteristic polynomials
and satisfying one of the conditions of (E1). Here the difference
conditions concern $\mathcal A-S\mathcal A'S^t$ with any one
of the signed permutations $S$ allowed in the test. Shift both
matrices by the same integer scalar nearest to $R$ subtracted
from the diagonal to apply (E1). This changes neither the
difference nor equality of the characteristic polynomials.

Equal determinants fix the common half-determinant modulo each
minor. Since the minors are distinct, the
[period argument](harmonics-v22.md#3-extracting-the-permutation-contribution)
gives uniqueness in the local window. As there, each tuple has
absolute contribution $O(1/N)$ after summing its numerator pairs.
For this bound alone it suffices that the full difference grid
of step $\gcd(D,E)/(DE)$ has at most $2DE\Delta$ ordered pairs
at nonzero distance below $\Delta=1/(8N)$, with multiplicities
included, and the coefficient per pair is $O(1/(DE))$.

Therefore any subset of the marked tuples contributes to (8),
after division by $(Th)^2=M^2$ with $T=H^2U$, at most
$$
 \lesssim M^{-1}+(1+L)/H^2. \tag{E4}
$$
Here $XM=H^7 U^2$. For $1/2<\beta<6/7$ and $L\le H^{2-\eta}$
with fixed $\eta>0$, (E4) gives a power saving in each interval
and hence in the weighted sum (9) of the same reference.
For $\beta<2/3$ we can take $L$ a sufficiently large multiple
of $U$, since $U/H^2\asymp R^{-1+3\beta/2}$. Thus **all** local
pairs with equal characteristic polynomials save a power in that
range. At $\beta=6/7$ the term $M^{-1}$ no longer saves a power.

At $\beta<6/7$ cancellation between signed interval totals alone
cannot change whether (9) saves a power. Indeed by the squared
norm identity and the equal-frequency bound there,
$\mathcal C_I\ge-B_{G,I}$ with
$B_{G,I}/(T_Ih_I)^2\lesssim R^{-\delta}$ for some $\delta>0$.
Thus replacing $\mathcal C_I$ by $|\mathcal C_I|$ in (9) changes
the sum by at most a power-saving error. This observation does
not bound the positive part of the unmarked sum.

## 5. Application to the scalar-translate identity

In [the scalar-translate identity (9)](circle-v20.md#5-the-exact-pair-count-and-its-quadratic-slices)
the pairs considered here have $\Delta e=\Delta f=0$ and equal
traces. The coefficient for each such pair is bounded in that
note's range $4/5\le\beta<6/7$. Hence their contribution under
the conditions of (E1) is $\lesssim X+H^5U^2(1+L)$, saving a
power against $XM$ for $L\le H^{2-\eta}$. This use of the bounded
coefficient concerns only that identity. In particular the
different-polynomial terms with $k\ne0$ and the major-arc
subtraction in the scalar-translate problem remain separate.
Neither application proves a bound for the entire residual.
