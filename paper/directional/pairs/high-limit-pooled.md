# A fourth moment using the multiplicative convolution of the coefficients

Use the [pooled multiplier estimate](high-lower-rotations.md),
including its notation $R=P^{1/8}$, $K=|\mathcal R|=R^{1-o(1)}$
and $P^\alpha\le A\le P$. There is a way to estimate the contribution
of points near rationals with small denominator without taking
the maximum number of points in a short arc. It uses the special
form of the polynomial that is sampled on the circle.

**Theorem.** The simultaneous conclusions of (1) there hold for
every fixed $\alpha>0.25025$ in this range with
$$
 s=\min(0.06,16\alpha-4),\qquad
 \delta=(s-0.004)/32,\qquad \delta_1=\min(\delta,\kappa/16).
$$
In particular if $\alpha=0.25025+\varepsilon$ with
$0<\varepsilon\le0.0035$, then $\delta=\varepsilon/2$.
For each fixed $\alpha$ the two estimates
$F(\lambda)=o(B_P)$ and $Q(\lambda)\sim B_P$ hold simultaneously
apart from $O(A P^{-2\delta_1+o(1)})$ positive integers
$\lambda\le A$. This does not exclude $\lambda=1$ from the
exceptional set. For $\alpha>0.2575$ the original pooled estimate
can give a larger saving.

If $A\ge P^{0.2575}$ apply the original result at $\alpha=0.2575$,
where $(16\alpha-4)/2=0.06$. Henceforth
$$
 R^{4+s}\le A^2\le R^{4.12},\qquad \Delta=R^4/A^2\le R^{-s}.
$$
We need to prove [the pooled fourth moment (3)](high-lower-rotations.md#2-a-pooled-fourth-moment-for-an-arbitrary-multiplier-vector)
with this new $s$. The argument for small conductors uses
$A\gg R^2$, and the duality argument uses only the two pooled
moment estimates, so neither needs any other change.

**Endpoint of the fourth moment.** The proof of the sampled
estimate (1) below, hence also of the pooled fourth moment,
includes $s=0.004$ and $P^{0.25025}\le A\le P^{0.2575}$.
For larger $A$ use the original estimate at $\alpha=0.2575$.
At this endpoint $\delta=0$, so that moment alone gives no
power saving in the two conclusions about $F$ and $Q$.

## 1. The sampled polynomial and the two sets of points

For $\sum_{1\le l\le A}|\xi_l|^2\le A$ set
$$
 S(t)=\sum_{1\le l,m\le A}\xi_l\xi_m e(tlm),\qquad
 \mathscr P=\{b/q(r):r\in\mathcal R,\ 0\le b<q(r),\
                           q(r)/(b,q(r))>R\},
$$
where $\mathscr P$ counts multiplicities and $e(x)=\exp(2\pi i x)$.
By the [additive Bessel inequality](high-lower-rotations.md#2-a-pooled-fourth-moment-for-an-arbitrary-multiplier-vector)
it suffices to show
$$
                 \sum_{\zeta\in\mathscr P}|S(\zeta)/A^2|^2
                      \ll K R^{-s+o(1)} .                          \tag{1}
$$
Call a point near if some reduced fraction $a/M$ satisfies
$$
          1\le M\le 26R^{9s},\qquad
          0<|M\zeta-a|\le 2R^{-4+8s}.                             \tag{2}
$$
Since $M<R$ eventually, equality $M\zeta=a$ is impossible.
Fractions may be translated by integers to handle the origin.

For the other points use the
[large-denominator part of the spacing proof](high-lower-rotations.md#1-how-often-can-a-high-additive-frequency-recur).
Indeed, take such a point $\zeta$ in an arc of length $O(A^{-2})$.
The relevant rows satisfy $\|\zeta q(r)\|\ll\Delta\le R^{-s}$.
For every $1\le k\le R^s$, Dirichlet approximation to $26k\zeta$
gives a denominator $d\le R^{4-8s}$ with
$\|26kd\zeta\|\le 2R^{-4+8s}$. If $d\le R^{8s}$, reduction of
the approximating fraction would give (2).
Thus the same quartic Weyl bound $R^{1-s+o(1)}$ holds for
each frequency. In the final squared geometric average use
$D=\lfloor c R^s\rfloor$ with $c>0$ sufficiently small depending
on the arc constant, so the average has modulus bounded below
at each hit even with $\Delta$ as large as $R^{-s}$.
This gives at most $R^{1-s+o(1)}$ such points per arc.
The arc supremum argument for (3) in the linked proof applies,
since the coefficients of $S$ have squared norm at most
$A^2P^{o(1)}$. This proves (1) for all points outside (2).

## 2. Frequencies near small denominators

Put $Y(t)=A^{-1}\sum_{1\le l\le A}\xi_l e(lt)$ and let
$$
 W_u=\sum_{\substack{c\bmod u\\(c,u)=1}}
      \int_{|x|\le R^{0.7}}|Y(c/u+x/A)|^2\,dx
                    \qquad(1\le u\le26R^{9s}).
$$
At $u=1$ include $c=0$. All the arcs in these weights are
disjoint on the circle for large $R$, since their radii are
$\le R^{-1.3}$ and distinct reduced fractions have spacing
$\gg R^{-18s}\ge R^{-1.08}$. By Parseval
$$
                    \sum_u W_u\le A\int_0^1|Y(t)|^2\,dt\le1.       \tag{3}
$$

For $\zeta=a/M+\beta$ as in (2) we claim
$$
 \left|\frac{S(\zeta)}{A^2}\right|^2
 \ll \frac{R^{o(1)}}{1+A^2|\beta|}
       \sum_{u,v\mid M}\frac{(uv,M)}{M^2}W_u W_v+O(R^{-100}).        \tag{4}
$$
To prove this, let $\psi$ be smooth of compact support and equal to one
on $[0,1]$, put $T=A^2\beta$, and
$f(x,y)=\psi(x)\psi(y)e(Txy)$. Use the Fourier transform with negative
sign in both variables. The finite expansion
$$
 e(alm/M)=\frac1M\sum_{c,d\bmod M} e(-\bar a cd/M)
                     e((cl+dm)/M)
$$
holds by orthogonality, with the trivial convention at $M=1$.
Inverting the transform of $f$ gives
$$
 \frac{S(\zeta)}{A^2}
 =\frac1M\sum_{c,d\bmod M}e(-\bar a cd/M)
    \iint_{\mathbb R^2}\widehat f(x,y)
           Y(c/M+x/A)Y(d/M+y/A)\,dx\,dy .
$$
We have $|T|\ll R^{0.12+8s}\le R^{0.6}$. Restrict both integrals to
$[-R^{0.7},R^{0.7}]$ with error $O(R^{-100})$ by repeated integration
by parts, using $|Y|\le1$. Indeed derivatives of order $j$ of $f$
cost $O_j((1+|T|)^j)$ and the extra factor from the finite sum is
at most $M$.

The integral operator on $L^2(\mathbb R)$ with kernel $\widehat f$
has norm $O((1+|T|)^{-1/2})$. By Plancherel one may instead use
the kernel $f$, which for $|T|\ge1$ applies bounded cutoffs and
a Fourier transform evaluated at $-Tx$. The small $T$ bound follows
by Cauchy. Restricting the domain and range of the operator does
not increase its norm.

Group $c/M,d/M$ by their reduced denominators $u,v\mid M$.
The corresponding finite matrix with entries $e(-\bar a cd/M)$
has norm at most $\sqrt{(uv,M)}$ in counting measure. Indeed,
enlarge the rows to all multiples of $M/u$ and columns to all
multiples of $M/v$. Then the entries are $e(-\bar a M i j/(uv))$
for $i\bmod u$, $j\bmod v$. The reduced denominator
$k=uv/(uv,M)$ divides both $u$ and $v$. This is a $k$-point
Fourier matrix with rows and columns repeated $u/k$ and $v/k$
times, hence has norm $\sqrt{uv/k}$.

Applying these two operator bounds successively to the array
of functions gives a bound for the $(u,v)$ block of
$$
       \frac{\sqrt{(uv,M)}}{M}\,
       \frac{O(1)}{\sqrt{1+|T|}}\sqrt{W_u W_v}.
$$
The number of blocks is at most $\tau(M)^2=R^{o(1)}$.
Cauchy proves (4).

## 3. Summing over the near points

Fix $M$ and split $|M\zeta-a|R^4$ into dyadic ranges
$V\le |M\zeta-a|R^4<2V$. We have $1\ll V\ll R^{8s}$ by the
denominator of $\zeta$. For a fixed row $q=q(r)$ there are
$O(V)$ pairs $(\zeta,a)$ in this range. In fact with
$\zeta=b/q$ we have $0<|Mb-aq|\ll V$. Each such nonzero
integer is divisible by $g=(M,q)$, and for each integer the
congruence in $b\bmod q$ has at most $g$ solutions, each
determining $a$. There are $O(V/g)$ nonzero multiples to count.
The same argument covers multiplicities by summing over the rows.

Now $V/(1+|T|)\le M R^4/A^2=M\Delta$.
Sum (4) over all the near points, allowing repeated coverage.
Apart from negligible errors this is bounded by
$$
 K R^{o(1)}\Delta
 \sum_{u,v} W_u W_v
    \sum_{\substack{M\le26 R^{9s}\\ [u,v]\mid M}}
         \frac{(uv,M)}{M}.
$$
Here $[u,v]$ is the least common multiple. Put $M=[u,v]m$.
Then $(uv,M)/M=((u,v),m)/m$, so the inner sum is at most
$\tau((u,v))(1+\log(26 R^{9s}))=R^{o(1)}$ by summing over
divisors of $(u,v)$. Equation (3) and $\Delta\le R^{-s}$
give (1) for this part too. This completes the proof.
