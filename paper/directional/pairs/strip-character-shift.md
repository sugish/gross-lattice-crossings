# Averaging the shorter factor against the completed character sum

Let $P^{0.3754}\le U\le\sqrt{2P}$ and $V=P/U$. Use
[the character projection](strip-balanced-characters.md#1-a-projection-identity)
and [the row weights](strip-balanced-model.md#1-rows-and-weights).
At each row the relevant conductor is $g=\operatorname{cond}(\chi^2)$,
even when $\chi$ has larger conductor.

**Proposition.** Fix $b<0.3746875$. In the balanced sum with
$U\le u<2U$ and $|\xi_u|,|\kappa_v|\le P^{o(1)}$, the contribution
to $w^{>2}_{uv}$ of
$$
                 P^{0.312}<g\le P^b
$$
is $O(P^{1-\delta})$ for some $\delta>0$, uniformly in $U$.
One may select any subset of these characters in each row and
multiply them by arbitrary scalars of modulus at most one.
In particular $b=0.3745$ gives a saving of
$P^{-0.0001875+o(1)}$ relative to $P$.

Together with [the small-conductor estimate](strip-balanced-characters.md#4-the-conductor-of-the-square)
and the quadratic projection, this leaves the part with
$g>P^b$ in [(B)](strip-balanced.md#1-the-two-tests). No assumption
of squarefreeness is needed. This is a bilinear estimate for short
factor intervals covering a whole block. It does not give a
pointwise bound for each interval separately.

See the [fixed-pair collision bound in Lean](../../../lean/GrossCrossings/Directional/HighCollision.lean)
and the [separate estimate for selected divisors](high-count.md#3-deleting-factors-from-the-actual-large-conductor-sum).

## 1. A mean square over the positions of the short intervals

Set
$$
 H=P^{0.249875},\quad T=P^{0.250125},\quad
 X=U/T,\quad Y=V/T.
$$
Thus $XY=H^2$, $X\ge P^{0.125275}$ and $Y\ge H/\sqrt 2$.
Partition $[U,2U)$ into intervals $I$ of length $X$, allowing a
shorter last interval. Let $g$ be odd with $1<g\le U$. For
characters $\rho\bmod g$ extended by zero on nonunits consider
$$
 A_{\rho,I}=\sum_{u\in I}\alpha_{I,u}\rho(u),\qquad
 D_{\rho,I}=\frac{1}{d\sqrt g}
        \sum_{t\in\mathcal J} c_{I,t}\rho^2(t)
$$
where $d\ge1$, $\mathcal J$ is a **common** interval of length
$L\ge1$ anywhere on the real line, and the coefficients are
bounded by one independently of $\rho$. Then
$$
 \frac{1}{T X^2}\sum_I\sum_{\rho\bmod g}|A_{\rho,I}D_{\rho,I}|^2
 \ll \frac{P^{o(1)}}{d^2}
             \left(\frac{L^2}{g}+\frac L X\right).             \tag{1}
$$

Indeed orthogonality costs $\varphi(g)/(d^2g)\le1/d^2$ times the
number of solutions in units of
$$
              u t^2\equiv u't'^2\bmod g,\qquad u,u'\in I .
$$
For fixed $t,t'$ use all the intervals at once. Write
$h=u'-u$, so $|h|\le X$ and
$$
       (t^2-t'^2)u\equiv ht'^2\bmod g .
$$
With $a=(g,t^2-t'^2)$ one needs $a\mid h$. For each such $h$, $u$
lies in one class modulo $g/a$ and occurs at most
$O(1+Ua/g)=O(Ua/g)$ times in the whole block, since $U\ge g$.
A value of $u$ determines its interval and $u'=u+h$. The cost is
therefore $O(U(X+a)/g)$ including $a=g$.

For any unit $t$ and any $m\mid g$ the congruence
$t'^2\equiv t^2\bmod m$ has at most $2^{\omega(m)}$ classes, by
the two simple roots at each odd prime and lifting. Hence
$$
 \sum_{\substack{t,t'\in\mathcal J\\(tt',g)=1}}(g,t^2-t'^2)
 \ll L\sum_{m\mid g}m\,2^{\omega(m)}(1+L/m)
 \ll P^{o(1)}(L^2+gL).
$$
Summing the cost for $t,t'$ and using $TX=U$ proves (1).

## 2. Completing the input at its true conductor

Fix a row $r$ with $q=q(r)\asymp P^{1/2}$ and
$Y_r=4qH\asymp P/T$. For a fixed $g$ in the indicated range,
write $\chi$ on units as $\rho\bmod g$ times a fixed quadratic
twist at primes outside $g$, with $\rho^2$ primitive modulo $g$.
This is the [local decomposition](strip-balanced-characters.md#4-the-conductor-of-the-square)
for odd $q$. There are only $P^{o(1)}$ choices of $g$ and twists.
Absorb the twist, the restriction $(uv,q)=1$ and the two possible
pairs of residues with $uv\equiv3\bmod4$ into the factor coefficients.
The scalar from $\overline{\chi(-4)}$ has modulus one.

Put $s=(uv-Z_r)/Y_r$. Remove the remaining unit restrictions
on $j$ by inclusion-exclusion at the primes of $q$ outside $g$.
For each term $j=dm$ one has $(d,g)=1$, $dg\mid q$, and
$N=H/d\gg P^{0.061875}$. The indicator $C_r(dm)$ has a Fourier
expansion in $e(\alpha m)$ of coefficient $1$-norm $O(\log r)$
by the interval of allowed residues and $(2d,r)=1$. Here
$e(x)=\exp(2\pi i x)$. Apart from fixed scalars of modulus one
we are left with
$$
 \sum_m \overline{\rho^2(m)} e(\alpha m) F_s(m/N),\qquad
 F_s(z)=W_1(z)W_2(z-s-(H/q)z^2).
$$
The support in $z$ is fixed, and all derivatives in $s,z$ are
bounded uniformly. With the negative Fourier transform in $z$,
Poisson summation modulo $g$ gives exactly
$$
 \frac{N\tau(\overline{\rho^2})}{g}
     \sum_{t\in\mathbb Z}\rho^2(t)
               \widehat F_s\left(\frac{t-g\alpha}{L_0}\right),
       \qquad L_0=g/N=dg/H .                               \tag{2}
$$
Here $\tau(\overline{\rho^2})$ is the Gauss sum at frequency one.
Primitivity gives modulus $\sqrt g$ and the formula also at
nonunit frequencies, where the coefficient vanishes. Thus after
dividing by $H$ the prefactor has modulus $1/(d\sqrt g)$.
We will extend to all $\rho$ in (1) only after removing its phase.

Partition $v\in[V/2,2V]$ into intervals $J$ of length $Y$, again
allowing shorter end intervals. For fixed $r$ use only boxes $I,J$
meeting the support of $F_s$ for some $z$. Each $I$ has $O(1)$
partners $J$ and conversely, since the product varies on scale
$P/T\asymp Y_r$. There are $O(T)$ boxes. In their local coordinates
of scales $X,Y$, every positive order derivative of $s$ is bounded.
Multiply the weight $\widehat F_s((t-g\alpha)/L_0)$ by a fixed
smooth cutoff equal to one on the box, and expand on a larger box
by Fourier series in these two coordinates. At frequency
$(i,j)\in\mathbb Z^2$ its coefficient is
$$
 \ll (1+|i|+|j|)^{-4}\left(1+|t-g\alpha|/L_0\right)^{-4} .
$$
This follows by integration by parts in the local coordinates and
in $z$. The frequency factors in $u,v$ have modulus one and are
independent of $\rho,t$. For a given dyadic shell
$|t-g\alpha|\le 2^k L_0$, taking the outer half for $k\ge1$,
use the common containing interval of length $L=2^{k+1}L_0$.
In particular $L_0>1$ and its centre does not depend on the box.
After extracting the displayed decay, the coefficients have the
form in (1), possibly depending on both $I,J$. Partition the boxes
by the ordinal number of the partner $J$ of each $I$. There are
$O(1)$ parts, each using $I$ at most once, so (1) applies in each.

## 3. The two factors and the saving

For fixed shell, frequency and part, use Cauchy over the boxes
and the selected characters, pairing the completed sum with the
$u$ factor. The normalized second moment of the $v$ factor is
$$
 \frac{1}{T Y^2}\sum_{I,J}\sum_{\rho\bmod g}
      \left|\sum_{v\in J}\beta_{J,v}\rho(v)\right|^2
 \ll P^{o(1)}(1+g/Y)
$$
by ordinary orthogonality and counting pairs congruent modulo $g$.
The original coefficients bounded by $P^{o(1)}$ cause at most
such a loss in (1) as well. Nonnegative second moments allow both
extensions to all characters. The normalized bound from (1)
is, apart from the summable decay and $P^{o(1)}$,
$$
 \frac1{d^2}\left(\frac{L^2}{g}+\frac{L}{X}\right)
 \ll 2^{2k}\left(\frac{g}{H^2}+\frac{g}{HX}\right).
$$
Since $L_0=dg/H$, the first term is independent of $d$ and the
second even gains $1/d$. Summing the resulting Cauchy bounds in
$k,i,j$ therefore costs a constant. Restoring the factor $H$ from
(2), the window counts and $1/\varphi(q)$ costs
$H T X Y/\varphi(q)\ll P^{o(1)}H^2$. Relative to the row mass
$M_r\asymp c_r H^2$ with $c_r\asymp P^{-0.000125}$, we obtain
$$
 P^{0.000125+o(1)}
 \left[\left(\frac{g}{H^2}+\frac{g}{HX}\right)
            \left(1+\frac gY\right)\right]^{1/2}.             \tag{3}
$$
This includes the sums over the twists, divisors and additive
frequencies. Since $XY=H^2$ and $Y\gg H$, the expression in
brackets is at most a constant times
$$
         P^{b-0.37515}+P^{2b-0.749625}.
$$
For $b<0.3746875$ both exponents are strictly below $-0.00025$.
At $b=0.3745$ they are $-0.00065$ and $-0.000625$.
Summing over the rows and multiplying by $P/\mathcal M$ proves
the proposition.
