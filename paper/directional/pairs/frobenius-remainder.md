# A divisor term in the critical Frobenius moment

Fix $n\ge2$ and $q\ge2$. Choose an ordered $a\in[1,q]^n\cap\mathbf Z^n$
uniformly subject to $\gcd(a_1,\ldots,a_n,q)=1$. Repeated maxima are
allowed. Let $f=f(a,q)$ be the last integer missing from combinations
of $a_1,\ldots,a_n,q$ with **all coefficients positive**. Write

$$
 Z=\frac{f}{(q\prod_i a_i)^{1/n}},\qquad
 c_n=\frac{n+1}{2\zeta(n)},\qquad D=\log(e\log(3q)).
$$

Write $J_r(k)=k^r\prod_{p\mid k}(1-p^{-r})$ for the Jordan totient,
including $J_r(1)=1$. The sample has size $J_n(q)$. For $k\mid q$ put

$$
 w_k=\frac{\varphi(q/k)}{q},\qquad
 \nu_q(k)=\frac{q^n}{J_n(q)}\,w_k\,\frac{J_{n-1}(k)}{k^{n-1}} .
$$

**Theorem.** As $q$ varies, for fixed $n\ge3$,

$$
 \mathbf E_q Z^n=(n-1)c_n\log q
   +\sum_{k\mid q}\nu_q(k)(\log k)^{n-1}+O_n(D^{n-2}). \tag{1}
$$

For $n=2$ we obtain $\mathbf E_q Z^2=c_2\log q+O(D)$.
For $n\ge3$ the difference from the leading term alone is
$O_n(D^{n-1})$. It is positive and of order $D^{n-1}$ along
$q=(M^2)!$ as the integer $M$ tends to infinity. Thus the error order
after the leading term is sharp in the worst case. For $n\ge4$ the
[remaining error after the divisor term](frobenius-sharp-remainder.md)
also has optimal order.

The source of the extra term is a tuple on which all but one of the
variable entries share a large divisor of $q$. Its contribution can
be computed without any lattice limit theorem.

### Dependencies

The [fixed-modulus estimates](frobenius-tail.md) give the short
relation, the dyadic witness counts and the exponential bound for
$\gcd(t,q)$. The [leading-constant proof](frobenius-critical-constant.md)
gives the width comparison, the distribution of primitive directions
and the independent-pair bound. We recall these inputs below. Its
qualitative convergence alone would give no rate here. Section 2
supplies a quantitative count with a moving cutoff. The
[order-of-growth argument](frobenius-critical.md) is independent of
this note.

## 1. The decomposition and the axis contribution

Let $G=\gcd(t,q)$ with $t$ uniform modulo $q$, including $0$.
Then $w_k=\Pr(G=k)$ and
$\nu_q(k)\le\zeta(n)w_k$. We will use

$$
 \sum_{k\mid q} w_k k^{1/(2D)}\ll1,\qquad
 \sum_{k\mid q} w_k(1+\log k)^s\ll_s D^s\quad(s\ge0). \tag{2}
$$

The first estimate is the exponential bound in the fixed-modulus
argument. The second follows by bounding a power by an exponential.

For $1\le j\le n$ set $h_j=\gcd(q,a_i\ (i\ne j))$. Call the union of
the events $h_j\ge q^{2/3}$ the exceptional set $\mathcal E$.
The $h_j$ are pairwise coprime by joint primitivity. Two of them
cannot both reach $q^{2/3}$ since their product would divide $q$.
The following computation assumes $n\ge3$.

On the event for coordinate $j$, write $h=h_j$, $k=q/h$ and
$z=a_j$. After a permutation the full tuple is $(hx,z,hk)$ with
$r=n-1$ entries in $x$. Its exact parameter conditions are

$$
 k\mid q,\quad k\le q^{1/3},\quad
 1\le x_i\le k,\quad \gcd(x_1,\ldots,x_r,k)=1,\quad
 1\le z\le q,\quad (z,h)=1 .
$$

The positive-coefficient convention gives the exact relation

$$
 f(hx,z,hk)=h f(x,z,k),\qquad
 z\le f(x,z,k)\le z+O_n(k^2). \tag{3}
$$

Indeed, a representation of $h f(x,z,k)$ would have the coefficient
of $z$ divisible by $h$, and division would contradict the definition
of $f(x,z,k)$. Conversely, for any integer $N>h f(x,z,k)$ choose
$0\le s<h$ with $h\mid N+sz$. Represent $(N+sz)/h$, multiply by $h$
and subtract $sz$. The coefficient of $z$ stays positive. For the bounds,
$z$ itself is missing and $f(x,z,k)\le z+f(x,k)$. Each residue modulo
$k$ is reachable by at most $k-1$ additions of the entries of $x$
along a simple path from $0$. Shifting all coefficients to be positive
gives $f(x,k)\ll_n k^2$, including $k=1$.

Define
$X_r(k)=\sum_{x\in[1,k]^r,\ \gcd(x_1,\ldots,x_r,k)=1}(\prod_i x_i)^{-1}$
over integer $x$. On our exceptional set $Z^n=f(x,z,k)^n/(kz\prod_i x_i)$.
Consequently

$$
 \mathbf E_q[Z^n\mathbf 1_{\mathcal E}]
 =\frac{n}{J_n(q)}
   \sum_{\substack{k\mid q\\k\le q^{1/3}}}\frac{X_r(k)}{k}
     \sum_{\substack{z\le q\\(z,q/k)=1}} z^{n-1}+O_n(1). \tag{4}
$$

To verify the error, for any fixed $x,k$ the sum over $z$ of
$(f(x,z,k)^n-z^n)/z$ is
$O_n(k^2q^{n-1}+k^{2n}\log(2q))$ by (3).
This is $O_n(q^{n-1/3})$ in the stated range.
Use $X_r(k)\le(1+\log k)^r$, $J_n(q)\gg_n q^n$ and the harmonic
sum up to $q^{1/3}$. Also, by inclusion-exclusion,

$$
 \sum_{\substack{z\le q\\(z,h)=1}}z^{n-1}
 =\frac{q^n}{n}\frac{\varphi(h)}h+O_n(q^{n-1}\tau(h)),
$$

where $\tau(h)$ counts divisors. Since $\tau(h)\le2\sqrt q$, this
replacement costs $O_n(1)$ in (4). With $H_m=\sum_{i=1}^m1/i$,

$$
 X_r(k)=\sum_{d\mid k}\frac{\mu(d)}{d^r}H_{k/d}^{\,r}
 =\frac{J_r(k)}{k^r}(\log k)^r+O_n((1+\log k)^{r-1}).
$$

Indeed $H_{k/d}=\log k+O(1+\log d)$ and
$\sum_{d\ge1}(1+\log d)/d^r<\infty$ since $r\ge2$. The $n$
possible coordinates cancel the factor $1/n$ from the power sum.
By (2) the harmonic-sum error contributes $O_n(D^{n-2})$.
Extending the leading sum to all $k\mid q$ costs
$O_n((\log q)^r q^{-1/(6D)})=O_n(1)$, again by (2). Hence

$$
 \mathbf E_q[Z^n\mathbf 1_{\mathcal E}]
 =\sum_{k\mid q}\nu_q(k)(\log k)^{n-1}+O_n(D^{n-2}). \tag{5}
$$

## 2. Quantitative counting away from the coordinate faces

Use the notation

$$
 A=a/q,\quad g_A=(\prod A_i)^{1/n},\quad
 W_A(v)=\max(0,\max_i v_i/A_i)-\min(0,\min_i v_i/A_i),\quad
 M=\mathbf Za+q\mathbf Z^n .
$$

Throughout Sections 2 and 3 put

$$
 B=q^{1-1/n},\quad R=B/L,\quad 1\le L\le B,\quad
 t=\min(L,B/L),\quad \gamma=\frac1{10000n^2},\quad
 \eta=\tfrac1{100}t^{-\gamma/D}.
$$

In particular $Z>R$ is equivalent to $f/q>qg_A/L$.
Write $\mathcal I_L$ for the moving interior $\min A_i>\eta$.
We prove, uniformly on this whole range,

$$
 R^n\Pr_q(Z>R,\mathcal I_L)=c_n+O_n(\eta). \tag{6}
$$

### Primitive vectors

Let $\mathcal V(M)$ denote all primitive vectors of $M$, with both
signs. Write $v=kb$ with $b$ primitive in $\mathbf Z^n$ and $k>0$.
The smallest positive $k$ taking $b$ into $M$ is
$q/\gcd(q,a\wedge b)$, where the gcd uses every two-row minor.
For fixed $b$ its probability law is $p_q(k)$ with

$$
 q^{n-1}p_q(k)k^{-n}=\nu_q(k),\qquad \sum_{k\mid q}\nu_q(k)=1 .
$$

These are the primitive-direction identities of the leading-constant
proof. They follow by taking $b$ to the first coordinate and counting
primitive residue classes. Conditional on $k$, the vector $a$ is
invariant in law under multiplication modulo $q$ by any unit, and
$a\equiv u b\bmod(q/k)$ for some unit $u$ modulo $q/k$.

For $1/2\le s\le3/2$ we claim

$$
 \frac{R^n}{2}\mathbf E_q\!\left[
 \mathbf 1_{\mathcal I_L}\#
 \{v\in\mathcal V(M):g_A W_A(v)<sL\}\right]
 =c_n s^n+O_n(\eta). \tag{7}
$$

The condition implies $\|v\|_\infty\le 2L/\eta$.
The total normalized contribution from $k>t^{1/4}$ is at most

$$
 C_n'\eta^{-n}\sum_{k>t^{1/4}}\nu_q(k)
 \ll_n\eta^{-n}t^{-1/(8D)}\ll_n\eta
$$

by (2), using the bound $O_n((L/(k\eta))^n)$ for the number of
nonzero $b$ in this box. For the other $k$ set $N=L/k\ge t^{3/4}$.
Since $R^np_q(k)=\nu_q(k)/N^n$, it suffices to estimate the sum over
$b$ conditional on this $k$, divided by $N^n$.

### A uniform count on one cell

Partition $(\eta,1]^n$ into at most $O_n(\eta^{-2n})$ half-open
boxes of side at most $\eta^2$. In a box $I$ with lower corner $A_0$,
the ratio of $g_AW_A(b)$ to $g_{A_0}W_{A_0}(b)$ is between
$(1+\eta)^{-1}$ and $1+\eta$. Therefore it suffices to count
$b\in N P$ with

$$
 P=\{y:g_{A_0}W_{A_0}(y)<s'\},\qquad
 s'=s/(1+\eta)\ \text{or}\ s(1+\eta).
$$

This polytope has $O_n(1)$ faces, lies in $[-2/\eta,2/\eta]^n$
and has volume $(n+1)(s')^n$. In fact the diagonal change
$y_i\mapsto g_{A_0}y_i/(A_0)_i$ has determinant one. For unit width
split according to which of $0,y_1,\ldots,y_n$ is the minimum after
this change. Each piece has volume one, as is seen by fixing the
minimum and integrating the other coordinates over intervals of
length one.

The number of primitive $b$ in $NP$ is

$$
 \frac{N^n\operatorname{vol}(P)}{\zeta(n)}
 +O_n\big((N/\eta)^{n-1}\log(2N/\eta)\big). \tag{8}
$$

For completeness, in $(N/d)P$ the discrepancy between volume and
the number of nonzero integer points is
$O_n((1+N/(d\eta))^{n-1})$. Count unit cubes meeting each boundary
hyperplane by projecting away a coordinate with largest normal
component. Above each projected cube there are $O_n(1)$ choices.
Apply Möbius inversion up to $d\le2N/\eta$ and bound the omitted
volume sum by $O_n(N^n(2N/\eta)^{1-n})$. This proves (8) for either
boundary convention.

### Conditional distribution in the cell

Write $\mu_{b,k}$ for the conditional law of $A$ and set
$H=\lfloor t^{1/(16n)}\rfloor$. On the torus, identifying $1$ with
$0$, one has

$$
 |\mu_{b,k}(I)-|I||\ll_n H^{-1/2}+
 \sum_{0<\|\ell\|_\infty<H}|\widehat\mu_{b,k}(\ell)|. \tag{9}
$$

Here $|I|$ denotes volume. Enlarge and shrink the box by $H^{-1/2}$
on each side and convolve with the product Fejér kernel of order
$H$. The one-dimensional kernel is bounded by
$1/(4H\|x\|_{\mathbf R/\mathbf Z}^2)$ away from zero. The mass outside
the chosen neighborhood is $O_n(H^{-1/2})$. Adding or subtracting
this error gives pointwise bounds, including at endpoints. The volume
change is $O_n(H^{-1/2})$ and all Fourier coefficients are bounded by
one. This also gives (9) for small $H$ by increasing the constant.

For each nonzero frequency in (9), unit invariance and the Ramanujan
sum give, when $\ell\cdot b\ne0$,

$$
 |\widehat\mu_{b,k}(\ell)|
 \le\mathbf E\frac{\gcd(q,\ell\cdot a)}{\varphi(q)}
 \le\frac{k|\ell\cdot b|}{\varphi(q)}
 \ll_n\frac{H}{\eta t}.
$$

Indeed the absolute Ramanujan sum at argument $u$ is bounded by
$\gcd(q,u)$ by the prime-power formula and multiplicativity.
We used $a\equiv ub\bmod(q/k)$ with $u$ a unit, $L\le B/t$ and
$\varphi(q)\gg_n B$, the latter following from
$1-1/p\ge p^{-1/n}$ for all sufficiently large primes.
For $\ell\cdot b=0$ there are only $O_n((N/\eta)^{n-1})$ possible
$b$ per frequency, by fixing all coordinates but one.

Summing (9) over the primitive vectors in $NP$, dividing by $N^n$
and then summing over the cells, the total discrepancy is

$$
 \ll_n \eta^{-3n-1}
 \left(H^{-1/2}+H^n t^{-3/4}+H^{n+1}/t\right)\ll_n\eta .
$$

The error in (8) is weighted by $|I|$, so its normalized sum is
$O_n(\eta^{-n}t^{-3/8})=O_n(\eta)$.
The bounds follow directly from the chosen powers of $t$ and $D\ge1$.
Finally $\sum |I|=(1-\eta)^n$ and $(s')^n=s^n+O_n(\eta)$.
Summing over $k$ and dividing by two proves (7).

### From counts to probability

We use the width comparison and independent-pair estimate of
[the leading-constant proof, Sections 1 and 2](frobenius-critical-constant.md).
For primitive $v$ of norm at most $S$,

$$
 \frac q{W_A(v)}\le\frac fq
 \le\frac q{W_A(v)}+O_n(q/T)
$$

where the upper inequality assumes $T\ge2S$ and no independent
$x\in M$ of norm at most $T$. Norms here are maximum norms.
The expected number of ordered independent pairs $(v,x)$ in these
ranges is $O_n((ST)^n/q^{2(n-1)})$.
For clarity, the count uses $v=kb$, $m=q/k$,
$a=ub+mc\bmod q$ with $u$ a unit modulo $m$ and $c\bmod k$.
If $x\equiv s a\bmod q$ and $d=(s,k)$, each row $(b_i,x_i)$ obeys
$x_i\equiv su b_i\bmod md$. The rectangle of radii $S/k,T$ contains
two independent rows. Hence it has $O(ST/(qd))$ points of this
two-dimensional lattice, each with $d$ lifts of $c_i$.
Summing over $s,u,k$ costs $q\sum_{k\mid q}\varphi(q/k)=q^2$,
before division by $J_n(q)$.

In $\mathcal I_L$ the event $Z>R$ supplies a primitive $v$ of norm
at most $S=C_n' L/\eta$, by the short relation in the fixed-modulus
proof and taking the primitive vector on that line. Choose $C_n'$
large enough also to include every vector counted in (7).
Take $T=C_n'' L/\eta^2$ with a sufficiently large fixed $C_n''$.
The normalized pair bound is then

$$
 R^n\frac{(ST)^n}{q^{2(n-1)}}\ll_n
 \eta^{-3n}(L/B)^n\ll_n\eta .
$$

Each line counted in (7) with $s=1$ implies $Z>R$ by the lower width
bound. Overcounting is bounded by the number of independent pairs.
Conversely, outside the pair event the upper width bound gives
$q/W_A(v)>(1-\eta)qg_A/L$ on $Z>R$, since $g_A\ge\eta$.
Use (7) with $s=(1-\eta)^{-1}$ for the upper estimate. This proves (6).

## 3. Bounding the contribution near coordinate faces

For $n\ge3$ put $\mathcal N=\mathcal E^c$. For $n=2$ put $\mathcal N$
equal to the whole sample, without invoking (5). We claim

$$
 \mathbf E_q[Z^n\mathbf 1_{\mathcal N}]
 =(n-1)c_n\log q+O_n(D^{\max(1,n-2)}). \tag{10}
$$

First,
$\int_1^B \sqrt\eta\,dL/L\ll_n D$, by splitting at $\sqrt B$.
Thus (6) integrates to the main term with error $O_n(D)$ after
multiplication by $n$. Two corrections are needed because
$\mathcal I_L$ moves with $L$.

### Exceptional tuples inside the moving interior

For $n\ge3$, on the event of Section 1 with $h_j=q/k$ the bound (3)
gives $f/q\ll_n q/k$ since $k\le q^{1/3}$.
If also $Z>R$ and $A\in\mathcal I_L$, then $k\ll_n L/\eta$.
The probability of this event at a fixed $k$ is at most

$$
 \frac{n k^{n-1} k\varphi(q/k)}{J_n(q)}
 \ll_n \frac{k^n w_k}{q^{n-1}} .
$$

Here the number of choices for $z$ is exactly $k\varphi(q/k)$.
Since $\eta\ge L^{-\gamma/D}/100$, the contribution to the normalized
integral is bounded by

$$
 \begin{aligned}
 \int_1^B R^n\Pr_q(Z>R,\mathcal I_L,\mathcal E)\,\frac{dL}L
 &\ll_n \sum_{k\mid q} w_k
   \int_{\substack{L\ge1\\ k\le C_n' L^{1+\gamma/D}}}
      (k/L)^n\,\frac{dL}L\\
 &\ll_n \sum_{k\mid q} w_k k^{n\gamma/D}\ll_n 1
 \end{aligned}
$$

by (2). This controls the overlap with (5).

### Nonexceptional tuples outside the moving interior

We give the details of the refinement needed in the zero-error
branch of the [dyadic estimates](frobenius-tail.md). Set
$A_i\in(2^{-j_i-1},2^{-j_i}]$, $s=\sum j_i$, $b=\max j_i$,
and choose a row $\ell$ attaining $b$. Write
$Y=C_n' L$ and $J=Y2^{s/n}$ with the short-relation constant from
the fixed-modulus proof. The short relation gives
$1\le u<q$ and integers $H_i=ua_i-qb_i$ with
$|H_i|\le J2^{-j_i}$. At least one $H_i$ is nonzero.

All bounds in the next two paragraphs include the factor $R^n$.
If $H_\ell\ne0$, the contribution per box is $O_n(2^{-b})$.
Outside $\mathcal I_L$ one has $2^{-b}<2\eta$. The sum over these
boxes is $O_n(\sqrt\eta)$ by counting at most $(1+b)^n$ boxes
for each $b$.

If $H_\ell=0$, put $k=(u,q)$. The contribution per box and divisor is
$O_n(w_k k/J)$ by the zero-row bound. Also $q/k$ divides $a_\ell$,
so $0\le j_i\le\log_2 k$ for all $i$. Each nonzero $H_i$ is a
multiple of $k$, hence $j_i\le\log_2(J/k)$ and $J\ge k$.
We split according to the number of nonzero rows.

* If at least two rows are nonzero then $n\ge3$. For fixed $k,s$
  choose two such rows and their indices $j_i$, choose another
  $n-3$ indices freely and use their sum to determine the last one.
  The number of boxes is at most
  $O_n((1+\log k)^{n-3}(1+\log(J/k))^2)$.
  As $s$ increases by one, $J$ grows by $2^{1/n}$. Summing
  $(k/J)(1+\log(J/k))^2$ over $s$ with $J\ge k$ costs $O_n(1)$.
  Integrate first over $1\le L\le k^2$ with measure $dL/L$.
  This costs $O_n(w_k(1+\log k)^{n-2})$.
* If just one nonzero row $j$ remains, then $q/k\mid h_j$.
  For $n\ge3$ and $\mathcal N$ this forces $k>q^{1/3}$.
  Counting with one chosen row costs at most
  $O_n((1+\log k)^{n-2}(1+\log(J/k)))$ boxes for fixed $k,s$.
  The same sum and integral therefore give
  $O_n(w_k(1+\log k)^{n-1})$. Summed over $k>q^{1/3}$ this is
  $O_n(1)$ by (2). When $n=2$ we keep all $k$ and obtain $O(D)$.

In either case for $L>k^2$ we can sum $k/J$ over **all** boxes
by the convergent series $\sum_{j_1,\ldots,j_n\ge0}2^{-s/n}$.
This gives $O_n(w_k k/L)$ and the integral is $O_n(w_k)$.
Adding the bounds and using (2) proves

$$
 \int_1^B R^n\Pr_q(Z>R,\mathcal I_L^c,\mathcal N)\,\frac{dL}L
 \ll_n D^{\max(1,n-2)} . \tag{11}
$$

### The two ends of the integral

Use
$\mathbf E_q[Z^n\mathbf 1_{\mathcal N}]
 =n\int_0^\infty R^n\Pr_q(Z>R,\mathcal N)\,dR/R$.
The part $R<1$ costs at most one. If $m=\min a_i$, every residue
modulo $m$ is reached by at most $m-1$ additions of available
generators. It follows that $f\le(n+1)mq$ and $Z\le(n+1)B$.
The fixed-modulus bound
$\sup_R R^n\Pr_q(Z>R)\ll_n D^{n-2}$ therefore bounds the part $R>B$
by $O_n(D^{n-2})$. On the remaining interval use $L=B/R$, (6) and
both corrections. Since $n\log B=(n-1)\log q$, this gives (10).
Adding (5) when $n\ge3$ proves (1).

## 4. The worst-case remainder

For $n\ge3$, $J_{n-1}(k)/k^{n-1}\ge 1/\zeta(n-1)$.
Thus $\nu_q(k)$ is bounded above and below by positive constant
multiples of $w_k$, uniformly in $q,k$. The upper bound for the
second term in (1) follows from (2).

For $q=(M^2)!$ the entire interval $M^{3/2}\le k\le M^2$ consists
of divisors. Here $w_k\ge \varphi(q)/(qk)$ and
$\varphi(q)/q\gg1/\log M$ by the elementary product estimate in
[the fixed-modulus argument](frobenius-tail.md).
The interval therefore carries a positive amount of $\nu_q$ mass.
Since $D\asymp\log M$, the second term is $\gg_n D^{n-1}$, which
dominates the error in (1).

## Finite checks and scope

[The standard-library checker](check_frobenius_tail.py) computes the
finite critical moment and the strict-tail supremum exactly for small
moduli. It independently tests the direction law, the two witness
branches and the exceptional families. The asymptotic estimates here
are paper arguments. They do not follow from the enumeration and
are not certified by Lean.
