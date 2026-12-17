# Moving rows near rational additive frequencies

Use the original, untranslated rows and the notation of
[the repeated-neighbour calculation](high-delay-rectangles.md).
The present reduction concerns its signed off-diagonal term (3).
Put $R=P^{1/8}$, $K=|\mathcal R|=R^{1-o(1)}$, $Q=P^{1/2}$,
$T=P^{0.250125}$, $H=Q/T$, $J_0=P^{0.24975}$ and
$X=U/T$, $Y=V/T$. Thus $XY=H^2$ and $X\ll Y$.

For $|\alpha_u|\le 1$, set
$$
 Z_{r,v}=\sum_{U\le u<2U}\alpha_u G_r(u,v),\qquad
 E(Z)=\frac{V}{\mathcal M^2}\sum_v\left|\sum_r Z_{r,v}\right|^2,
 \qquad C(Z)=\frac{V}{\mathcal M^2}\sum_{r\ne s,v}
                              Z_{r,v}\overline{Z_{s,v}} .
$$
Here $G_r=A_r-B_r$ includes the unit restriction on $A_r$.
For $D,L\ge1$ consider any subset of the nonzero frequencies
$|b|\le(q-1)/2$ in each row $q=q(r)$ such that
$$
  1\le d\le D,\quad (a,d)=1,\qquad
  0<|p|=|db-aq|\le L                                         \tag{1}
$$
for some integers $a,d$ depending on $r,b$. The letter $p$ here
denotes a signed integer, with no primality condition. Choose
one witness per selected frequency. With the quadratic transform
$D_{r,b}(s)$ of [the additive expansion](high-delay-additive.md),
let
$$
 S_{r,v}=\sum_{U\le u<2U}\alpha_u \mathbf1_{uv\equiv3\bmod4}
      \frac1q\sum_{b\ {\rm selected}}
        e(buv/q)\, D_{r,b}((uv-Z_r)/Y_r).
$$
There is no unit restriction in this explicit expression for $S$.
We subtract it from $Z$ exactly. In particular any correction
for the nonunit part remains in $Z-S$.

**Proposition.** Suppose $P^{0.24}\le D$ and $DL^2\le P^{0.249625}$.
Then, uniformly in all the choices above,
$$
 E(S)\ll P^{0.00025+o(1)}\frac{L^2}{K}
                            \left(L^2+\frac{DR}{H}\right)=:\mathcal B,
 \qquad
 |C(Z)-C(Z-S)|\ll
     \sqrt{\mathcal B E(Z)}+\mathcal B+
                   P^{0.000125+o(1)}\frac{L\sqrt D}{K}.          \tag{2}
$$
For example $D=P^{0.24}, L=P^{0.001}$ give
$E(S)\ll P^{-0.007625+o(1)}$ and
$$
            |C(Z)-C(Z-S)|\ll P^{-0.0038}(1+E(Z)).
$$
Another choice is $D=P^{0.248},L=P^{0.0001}$.
These bounds allow an absorption in the full squared column estimate.
They do not assume that its remaining signed terms have either sign.
They also give a direct power saving in the original bilinear form for
the selected frequencies by Cauchy in $v$. This goes beyond a cutoff
in $|b|$, since (1) includes frequencies close to nonzero rationals,
for instance $b=(q-1)/2$. It leaves the other frequencies open.

**Overlap with earlier cutoffs.** For $d>1$ in (1),
$|b|\ge(q-L)/D>P^{0.2492}$ and $q/(q,b)\ge q/L>P^{0.3745}$.
Thus these frequencies all lie in the
[previous remaining set](high-delay-additive.md#4-what-remains).
There are $DL P^{o(1)}$ such frequencies per row, with two-sided
estimates up to subpower factors. For the lower bound choose
$1\le p\le L$ and $D/2<d\le D$ with $(d,pq)=1$. There are
$D P^{o(1)}$ choices per $p$ by inclusion-exclusion. The unique
centred $b\equiv p\bar d\bmod q$ supplies a witness, since
$a=(db-p)/q$ is coprime to $d$. Equal frequencies would imply
$pd'\equiv p'd\bmod q$ and hence $pd'=p'd$ as $DL=o(q)$.
The reduced pairs are therefore identical. For the upper bound
sum $(p,d)$ over the allowed nonzero $p$ and $d\le D$ as in (4).

## 1. Size of the input coefficients

For every fixed derivative order $k$,
$$
             \|D_{r,b}^{(k)}\|_\infty\ll P^{o(1)} H/\sqrt d .     \tag{3}
$$
Indeed first expand the rounding indicator at cost $O(\log r)$
in absolute Fourier coefficients. Expand $e(4a j^2/d)$ on residue
classes in the additive characters modulo $d$. Each coefficient
is $O(d^{-1/2})$, since squaring the complete sum and differencing
leaves only shifts $z$ with $d\mid 8az$, of which there are at most
eight. For a fixed rounding frequency $\theta$ the remaining sums
have smooth weights of bounded variation and phase
$$
           (\theta+h/d)j+4p j^2/(dq),\qquad h\bmod d .
$$
The quadratic term has derivative $O(LH/(dQ))=o(1/d)$.
There are $O(1)$ nearest frequencies costing $O(H)$ each.
For all others the first derivative estimate gives a total
$O(d\log(2d))$ by summing reciprocal distances to integers.
Here one can sum the geometric differences directly by parts,
since consecutive phase increments are monotone and stay away
from integers by those distances up to a constant.
The same argument applies to each fixed $s$ derivative and proves
(3), as $d\le H$.

For fixed $r,d,p$ there are at most $(q,d)=(p,d)$ possible $a\bmod d$
when a witness exists, since $(a,d)=1$. Each determines at most
one representative $b$. Using $\sum_{0<|p|\le L}(p,d)\ll L\tau(d)$
gives, in each row,
$$
        \sum_{b\ {\rm selected}}\frac{H^2}d\ll P^{o(1)}H^2 L,
 \qquad \sum_{b\ {\rm selected}}\frac{H}{\sqrt d}
                              \ll P^{o(1)}H L\sqrt D.           \tag{4}
$$

## 2. Local multiplicity of the frequencies

Fix a block of $v$ of length $Y$ starting at $v_0\asymp V$.
For each row restrict $u$ to $|u-3q^2/v_0|\ll X$, which covers
the support. For any target $\theta$ modulo one the number of
triples $(r,b,u)$ with
$$
                  \|bu/q-\theta\|\le 1/Y
$$
is at most
$$
                  P^{o(1)} X L (L^2+DR/H).                    \tag{5}
$$
First fix $p,d$. Every hit satisfies
$$
        \|3p q(r)/v_0-d\theta\|\ll d/Y+|p|X/Q .
$$
The function on the left before reduction has derivative of
magnitude $\asymp |p|Q/(RV)$ and span $O(|p|Q/V)$.
The allowed error is bounded and is $O(|p|Q/V)$, since
$dT/Q\le1$ and $XV/Q^2=1/T$. Thus there are
$O(1+|p|Q/V)$ intervals of possible $r$, each of length
$$
       O\left(\frac{dR}{H|p|}+\frac R T\right).
$$
Moreover $g=(p,d)$ must divide $q(r)$. If this occurs $g$ has
boundedly many prime factors, all exceeding $R^\kappa$ by the row
selection. The polynomial $13r^4+2r^2-3$ has at most four simple
roots at each such prime, since
$13(13r^4+2r^2-3)=(13r^2+1)^2-40$. Thus simple lifting and CRT
restrict $r$ to $O_\kappa(1)$ classes modulo $g$. Including the
at most $g$ choices of $a\bmod d$, the total number of pairs
$(r,a\bmod d)$ is
$$
 \ll (1+|p|Q/V)\left(g+\frac{dR}{H|p|}+\frac R T\right)
 \ll L^2+DR/H .                                                \tag{6}
$$
We used $Q/V\ll1$ and $g\le |p|$.

Take a dyadic block $d\asymp D_1$ with $D_1\le D$.
If $D_1\le X$, for fixed $r,a,d,p$ we have
$$
          \|a u/d + 3p q/(d v_0)-\theta\|
                                \ll 1/Y+|p|X/(dQ).
$$
This restricts $u$ to $O(1)$ classes modulo $d$, since
$d/Y+LX/Q\ll1$. Each has $O(X/D_1)$ choices. Summing (6)
over $d$ therefore costs $O(X(L^2+DR/H))$ per $p$.

If $D_1>X$, the reduced fraction $a u/d\bmod1$ must belong to
an arc about $\theta$ of radius
$$
                 W\ll 1/Y+ L U/(D_1Q),
$$
where we take the right side times a fixed sufficient constant
as $W$. Its reduced denominator is $e=d/(d,u)$.
For a dyadic range $e\asymp E_1>W^{-1/2}$ there are $O(E_1^2 W)$
possible fractions by spacing. Each admits $O(D_1/E_1)$ possible
$d$, since $e\mid d$. For each choice use (6), and then at most
$O(1)$ choices of $u$ because $u$ is fixed modulo $d$ by the
fraction. After dyadic summation this suffices, as
$$
        D_1^2 W\ll D^2/Y+L D U/Q\ll X
$$
by $DL\le H$, $H^2=XY$, and $HU/Q=X$.

## 3. The few fractions with small reduced denominator

There are $O(1)$ fractions with $e\le W^{-1/2}$. Fix one $c/e$
in lowest terms, allowing $0/1$. Here the centres of the $u$
intervals depend on $r$, so a single interval of length $O(X)$
cannot be used for all rows. Fix $r$ for the moment and write
$$
           d=e k,\qquad u=m k,\qquad u_0=3q^2/v_0\asymp U.
$$
Then
$$
          p m\equiv -c q\bmod e,\quad m\asymp e U/D_1,\quad
          |k m-u_0|\ll X,\qquad
          \left\|\theta-\frac ce-\frac{p m}{e q}\right\|\le1/Y.
$$
The congruence follows from $a m\equiv c\bmod e$.
The last condition puts $m$ in $O(1)$ intervals of length
$O(e Q/(|p|Y))$, since $|p| U/(D_1 Q)\ll L/H=o(1)$.
On each such interval the possible $k$ occupy an interval of
length
$$
       O\left(\frac{D_1}{eT}+\frac{D_1^2}{e|p|H}\right),
$$
by varying $u_0/m$ and using $Q/(UY)=1/H$.
For each $k$ and each compatible $a\bmod d$, the condition
$a m\equiv c\bmod e$ determines $m\bmod e$.
In fact there are $O(1)$ possible $m$ per $a$, as
$|mk-u_0|\ll X$ and $k\asymp D_1/e$ with $D_1>X$.
Allow a factor $(p,q)$ in the row for the number of choices of
$a$ at a given $k$. Thus when $D_1^2\le eXD$ we have
$O((p,q)XD/H)$ hits, using $XD/H\gg1$.

Otherwise set $g_0=(e,p)$. Within each interval, $m$ is in a
single progression of step $e/g_0$ if the congruence is soluble.
On its progression index the function $f=u_0/m$ has
$$
     |f''|\asymp \lambda:=\frac{D_1^3}{e g_0^2 U^2},\qquad
     \lambda\ll P^{3\cdot0.249625-2\cdot0.3754}=o(1).
$$
The number of candidate indices is $O(N)$ with $N=Q/Y=XT/H$,
since $g_0\le |p|$. They need $\|f\|\ll D_1/(e T)=o(1)$,
which also leaves only one possible $k$. The second derivative
bound gives at most
$$
    O\left(\frac{N D_1}{e T}+N\lambda^{1/3}
                                    +\lambda^{-1/2}\right)      \tag{7}
$$
such indices. For clarity, if the target half-width is $\delta$,
majorize its indicator by a constant times
$|B^{-1}\sum_{b=1}^B e(bf)|^2$ with
$B\asymp\min(\delta^{-1},\lambda^{-1/3})$ sufficiently small on
that scale. For nonzero $h\le B$, the sum of $e(hf)$ is
$O(N\sqrt{h\lambda}+1/\sqrt{h\lambda})$. Indeed the derivative
of $hf$ crosses $O(1+Nh\lambda)$ unit strips, with
$O(1/\sqrt{h\lambda})$ indices per strip within $\sqrt{h\lambda}$
of its integer edges. On the rest of each strip use monotonicity
and the first derivative estimate. Summing against the coefficients
of the majorant proves (7).

The first term of (7) is $O(XD/H)$. The second is too, since
$$
        N\lambda^{1/3}\le\frac{XT}{H}\frac D{U^{2/3}},
                    \qquad T\le U^{2/3}.
$$
For the last one $e<D_1^2/(XD)$ and $D_1>\sqrt{XD}$ give
$$
 \frac{\lambda^{-1/2}}{XD/H}
   \le\frac{L Q}{D\sqrt{D_1 X D}}
   \le\frac{L Q}{D(XD)^{3/4}}=o(1).
$$
Here $L\le P^{0.0048125}$, $D\ge P^{0.24}$ and $X\ge P^{0.125275}$.
We again allow $(p,q)$ choices of $a\bmod d$.
The sum of $(p,q(r))$ over all rows is $\ll RP^{o(1)}$
by summing over divisors of $p$ and using the same root count
as in (6), since $|p|\le L<R$.
This gives $O(X D R P^{o(1)}/H)$ per $p$, finishing (5)
after summation over $p$ and the dyadic blocks.

## 4. Signed mixed terms

On a block in $v$ of length $Y$, the smooth Fourier decomposition
of [the additive cutoff](high-delay-additive.md#1-the-quadratic-transform-and-short-intervals)
represents the sum over $r$ by sums at frequencies $bu/q$ with
a common translation per Fourier index $k$. Split the two residue
cases modulo four separately. By (3) and (4) the squared norm of
the coefficient vector for index $k$ is
$\ll P^{o(1)} K X H^2 L Q^{-2}(1+|k|)^{-4}$. Indeed the derivatives
in the local coordinate are bounded at the same scale by
$uY/Y_r\ll1$. By (5) the Gram matrix of the exponentials on the
block has operator norm $\ll P^{o(1)}Y X L (L^2+DR/H)$, by summing
the geometric-series bound in arcs of length $1/Y$. Sum the
Fourier series in norm, then sum squares over $O(T)$ blocks.
We obtain
$$
 E(S)\ll P^{o(1)}\frac{V}{\mathcal M^2}
    T Y X L (L^2+DR/H)\frac{K X H^2 L}{Q^2}
 \ll P^{o(1)}\frac{H^2 L^2}{J_0^2 K}(L^2+DR/H),
$$
as $\mathcal M\asymp K H J_0$ and $VX=QH$.

To pass from $E$ to $C$, write
$D_0(Z)=E(Z)-C(Z)=V\mathcal M^{-2}\sum_{r,v}|Z_{r,v}|^2$.
Arbitrary row signs in the large sieve argument preserve the
frequency counts and the squared coefficient norms.
The same estimate $D_0(S)\ll\mathcal B$ follows by inserting
independent row signs into the uniform bound for $E(S)$ and
averaging. For the mixed term, (4) gives
$\sup_{r,v}|S_{r,v}|\ll P^{o(1)}XHL\sqrt D/Q$,
while $\sum_{r,v}|Z_{r,v}|\ll P^{o(1)}\mathcal M$ by the
divisor bound and the comparison mass. Thus
$$
 \frac V{\mathcal M^2}\sum_{r,v}|Z_{r,v} S_{r,v}|
 \ll P^{o(1)}\frac{H L\sqrt D}{K J_0}.
$$
Apply Cauchy to $E(Z)-E(Z-S)$ and the last two estimates to
$D_0(Z)-D_0(Z-S)$. This proves (2). In particular for the first
numerical choice, $E(Z)=D_0(Z)+C(Z-S)+O(P^{-0.0038}(1+E(Z)))$.
The isolated same-row neighbours and the signed off-diagonal
sum on the remaining frequencies have not been estimated here.

## 5. Lean verification

[CrossFrequency.lean](../../../lean/GrossCrossings/Directional/CrossFrequency.lean)
checks uniqueness of the reduced positive pairs after cross multiplication,
the signed progression identity in Section 3, the scale comparisons in both
denominator ranges and the normalization of (2). In particular,
`derivative_branch` gives margins of $17/120000$ and $0.00914375$ in the
exponents of the last two terms of (7), relative to $XD/H$.
The finite lemma `diagonal` deduces the same-row bound from a bound
uniform in the row signs, using the parallelogram identity and induction.
The analytic estimates (3), (5), (7), the large-sieve bound and the
passage from scale exponents to asymptotic estimates remain paper arguments.
