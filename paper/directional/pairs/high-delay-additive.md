# An additive cutoff for the moving quadratic rows

Use the [comparison model](strip-balanced-model.md), put $Q=P^{1/2}$,
$T=P^{0.250125}$, $H=P^{0.249875}$ and $K=|\mathcal R|=P^{1/8+o(1)}$.
For each row write $q=q(r)\asymp Q$, $Z_r=3q^2$, $Y_r=4qH$.
Let $e(t)=\exp(2\pi i t)$ and use
$V_{r,j}(s)=C_r(j)W_1(j/H)W_2(j/H-s-j^2/(qH))$
as in [the multiplicative expansion](strip-balanced-characters.md).
Here $C_r$ is the rounding indicator of period $r$.
Define

$$
 D_{r,b}(s)=\sum_j V_{r,j}(s)e(4b j^2/q),\qquad
 A_n(\mathcal B)=\frac P{\mathcal M}\mathbf1_{n\equiv3\bmod4}
   \sum_r\frac1q\sum_{b\in\mathcal B_r}
     e(bn/q) D_{r,b}((n-Z_r)/Y_r).
$$

For the complete set of representatives $|b|\le(q-1)/2$, this is
exactly $a_n$ by additive orthogonality. Indeed $n\equiv3\bmod4$
and $n\equiv-4j^2\bmod q$ are equivalent to integrality of the
forced $l=j-(n-Z_r+4j^2)/(4q)$. No unit conditions are needed.

**Proposition.** Let $P^{0.3754}\le U\le\sqrt{2P}$, $V=P/U$.
For any choice in each row of frequencies
$\mathcal B_r\subset\{b:1\le |b|\le P^{0.2492}\}$, and arbitrary
coefficients of size $P^{o(1)}$ common to the rows,

$$
 \left|\sum_{U\le u<2U}\sum_v
      \alpha_u\beta_v A_{uv}(\mathcal B)\right|
 \ll P^{1-0.00008}.                                      \tag{1}
$$

We can also multiply each mode by a scalar of modulus at most one
depending on $r,b$. The estimate uses the movement of the centres,
both across rows and across short intervals of the second factor.

## 1. The quadratic transform and short intervals

Work in a dyadic range $W\le |b|<2W$. For each fixed $k\ge0$,

$$
 \|D_{r,b}^{(k)}\|_\infty\le P^{o(1)}D,\qquad
 D=\min(P^{0.24975},\sqrt{Q/W}).
$$

The first bound counts allowed $j$ by periods. For the second
expand $C_r$ in additive characters, at cost $O(\log r)$ in
absolute coefficient sum by the geometric series and invertibility
of two modulo $r$. The smooth weights and their $s$ derivatives
have bounded variation in $j$, so partial summation leaves interval
sums of $e(4bj^2/q+\lambda j)$. Squaring and grouping by positive
differences $m\le H$ gives $O(H)$ on the diagonal and
$O(\sum_{m\le H}Q/(Wm))$ otherwise by the geometric series,
since $W H/Q=o(1)$. This proves the bound uniformly in $\lambda$.

Split the condition modulo four into two products of residue
restrictions. Put $X=U/T$, $Y=V/T$, so $XY=H^2$.
Partition $[V/2,2V]$ into $O(T)$ intervals $J$ of length $Y$,
with the last one possibly shorter, using left endpoints $v_J$.
For $v\in J$ the support requires

$$
 |u-3q^2/v_J|\ll X.
$$

Retain only these $O(X)$ possible integers $u$ per row and interval.
For each $r,b,u$ there expand
$D_{r,b}((uv-Z_r)/Y_r)$ in a Fourier series in $(v-v_J)/Y$
after multiplication by a fixed smooth cutoff equal to one on
$[0,1]$, supported in $(-1,2)$ and periodized with period four.
The coefficients are $O(P^{o(1)}D(1+|k|)^{-2})$, since
$uY/Y_r\ll1$. At a common Fourier mode $k$, the sum in $v$
is therefore tested at $bu/q$ with common coefficients twisted
by $e(k(v-v_J)/(4Y))$.

Let $\Delta_J$ be the largest number, with multiplicities, of
these frequencies $bu/q\bmod1$ in an arc of length $1/Y$.
For any coefficients $|\beta_v|\le P^{o(1)}$ the sum over these
frequencies of $|\sum_{v\in J}\beta_v e(vt)|^2$ is
$\ll P^{o(1)}Y^2\Delta_J$. Indeed the Gram entries have size
$O(\min(Y,1/\|t-t'\|))$ by a geometric sum, and shells of width
$1/Y$ give absolute row sums $O(Y\Delta_J\log P)$. The squared
coefficient norm is $\ll YP^{o(1)}$.

Apply Cauchy across at most $O(KWX)$ terms per interval, sum
the Fourier series and then use Cauchy over $J$. Since
$\mathcal M\asymp K H P^{0.24975}$ and $TXY=QH$, the square
of the left side of (1) divided by $P^2$ is at most

$$
 P^{o(1)}\left(\frac{D}{P^{0.24975}}\right)^2
      \frac{W}{K X}\frac1T\sum_J\Delta_J.               \tag{2}
$$

## 2. Counting frequencies

The centres of the frequencies within one row are $3bq/v_J$,
with error $O(WX/Q)$. Put $\delta=WX/Q+1/Y=o(1)$.
First suppose $W\le P^{0.001}$. For fixed nonzero $b$ the centres,
before reduction modulo one, have spacing $\gg WQ/(RV)$ and span
$O(WQ/V)$, by the derivative of the quartic $q(r)$ on $r\asymp R$.
Here $R=P^{1/8}$. The spacing dominates $\delta$ since
$RVX/Q^2=R/T$ and $RV/(WQY)=RT/(WQ)$ both tend to zero.
Consequently

$$
 \Delta_J\ll X W(1+WQ/V),
$$

and (2) is $\ll P^{o(1)}W^2(1+WQ/V)/K\ll P^{-0.122+o(1)}$.

Now let $P^{0.001}<W\le P^{0.2492}$. Within each fixed $r,b$
the frequencies have step $|b|/q$ and span $O(WX/Q)=o(1)$.
At most $O(1+Q/(WY))$ of them can lie in the arc. To count
the choices of $b$ within one row, fix any one contributing
frequency index $b_0$. Every other index gives a difference
$m=|b-b_0|$ with

$$
 1\le m\le4W,\qquad \|3m q/v_J\|\ll\delta .
$$

Each positive difference occurs at most twice. This bound no
longer depends on the location of the maximizing arc.
For fixed $r,m$ put $A=mQ/V$. The function $3m q/v$ is of
size $\asymp A$ and has derivative of size $\asymp A/V$
throughout the interval. We have $\delta=o(A)$ because
$\delta V/Q=W/T+T/Q=o(1)$. Thus zero cannot be the nearest
integer in a hit, and there are $O(A)$ possible integers.
Each permits $O(1+T\delta/A)$ starting points $v_J$.
Since $A\ll WQ/V=T WX/Q\le T\delta$, the total is $O(T\delta)$.
It follows that

$$
 \frac1T\sum_J\Delta_J\ll K(1+Q/(WY))(1+W\delta).
$$

In this range $\delta\ll WX/Q$ since $WXY/Q=W P^{-0.00025}>1$.
Hence (2) is bounded by

$$
 P^{0.0005+o(1)}
 \left(\frac1X+\frac Q{WXY}+\frac{W^2}{Q}+\frac W Y\right).
$$

Here $X\ge P^{0.125275}$ and $Y\gg P^{0.249875}$. The four terms
in parentheses are respectively $O(P^{-0.125275})$,
$O(P^{-0.00075})$, $O(P^{-0.0016})$ and $O(P^{-0.000675})$.
This gives (1) after summing dyadic ranges.

## 3. A second cutoff by reduced denominator

The zero mode agrees with $b_n$ up to a power saving in total
absolute error. Indeed the same period estimate as in
[the principal term](strip-balanced-characters.md#1-a-projection-identity),
now without removing any $j$, gives
$D_{r,0}(s)=(M_r/H)(W(s)+O(P^{-c}))$ uniformly for some $c>0$
on a bounded support. Use $Y_r=4qH$.

There is also a removal for **whole** reduced denominators.
For any $1<d\mid q$ group all $b$ with $q/(q,b)=d$. Their
kernel at $n,j$ is the Ramanujan sum
$$
 \frac1q\sum_{a\bmod d}^{*} e_d(a(n+4j^2))
   =\frac1q\sum_{l\mid d}\mu(d/l)l\,
                \mathbf1_{n\equiv-4j^2\bmod l},\qquad e_d(t)=e(t/d).
$$
This follows by inclusion-exclusion. On units put
$t=n(-4j^2)^{-1}\bmod q$. By orthogonality and Möbius inversion,
$$
 \frac1{\varphi(q)}
    \sum_{\substack{\chi\bmod q\\\operatorname{cond}(\chi)=d}}\chi(t)
 =\frac1{\varphi(q)}\sum_{l\mid d}\mu(d/l)\varphi(l)
             \mathbf1_{n\equiv-4j^2\bmod l}.
$$
Use zero for this second kernel off the units. The conductor here
is that of $\chi$ itself. The difference of the two kernels saves
a fixed power in total absolute error after weighting and summing
over rows, $d,j,n$. Indeed for each $l\mid q$ the unsigned summand
$l/q$ times the indicator costs $O(M_r)$ per row before normalization,
since at each $j$ there are $O(Y_r/l)$ choices of $n$ on the support.
On units the relative change is $O_\kappa(R^{-\kappa})$ by roughness.
The $j$ not coprime to $q$ save a power by the same progression
estimate used for the principal term. With $j$ a unit, a prime
$p\mid(n,q)$ must avoid $l$, so the count for $n$ is now
$O(Y_r/(pl))$ by CRT and $pl\mid q$. There are only $P^{o(1)}$
choices of divisors and primes. The number of factorizations
of each $n$ on the support is also $P^{o(1)}$.

Thus one can drop any rowwise selection of whole denominators
$1<d\le P^{0.3745}$ at power-saving cost in the bilinear test.
Indeed $\operatorname{cond}(\chi^2)\mid d$, so the
[character estimates](strip-balanced-characters.md)
and the [interval average](strip-character-shift.md) apply.
For the quadratic terms the Gram estimates in §§2–3 of the former
are unchanged on deleting any indices $(r,d)$. For the other
terms a choice by $d$ is constant at fixed square conductor
and outer quadratic twist. The principal character is absent.

## 4. What remains

Consequently for each of the [fixed rectangles](strip-least-boxes.md),
one can replace $w_{uv}$ by $A_{uv}(\mathcal B)$ with
$$
 \mathcal B_r=\{b:P^{0.2492}<|b|\le(q-1)/2,\quad
                           q/(q,b)>P^{0.3745}\}.
$$
First remove the zero mode and small whole denominators as above,
then use (1) for the remaining low frequencies. Split at
$u=\sqrt{2P}$, interchange factors above that threshold and use
dyadic intervals as in the
[conductor reduction](strip-balanced-characters.md#5-a-test-using-only-congruences).
Thus the weighted sum on these remaining additive modes equals
$F_{\rm high}+o(B_P)$. These are two separate expansions of the
same test. No joint restriction of the additive frequency and
multiplicative conductor is asserted. The desired lower bound
for the remaining sum is open.
