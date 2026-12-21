# Beyond the critical moment on a fixed face

Use the notation of the [critical-moment proof](frobenius-critical.md)
and [moving-tail theorem](frobenius-critical-constant.md).
Thus $n\ge2$, $q\ge2$, $\beta=1-1/n$, and $a\in[1,q]^n$ is a
uniformly chosen integer vector primitive modulo $q$. The largest
positive-coefficient exception $f$ for $(a,q)$ gives
$Z=f/(q\prod_i a_i)^{1/n}$. Write

$$
 \Phi_q=\varphi(q)/q,\qquad P_n(q)=\prod_{p\mid q}(1-p^{-n}),
 \qquad \kappa_q(k)=\prod_{\substack{p\mid k\\p\nmid q/k}}(1-1/p)^{-1}
 \quad(k\mid q).
$$

**Theorem 4.** Fix any real $s>n$. There is a strictly positive
sequence $B_s(k)$ depending only on $n,s,k$, defined in (14), such that

$$
 q^{-\beta(s-n)}\mathbf E_q Z^s
 =\frac{\Phi_q}{P_n(q)}
   \left(\sum_{k\mid q}\kappa_q(k) B_s(k)
      +O_{n,s}\big((1+\log q)^n(q^{-1/4}
                  +q^{-(s-n)/(8n)})\big)\right). \tag{13}
$$

The series $\sum_{k\ge1}(k/\varphi(k))B_s(k)$ converges. In particular,

$$
 \mathbf E_q Z^s\asymp_{n,s} q^{\beta(s-n)}\varphi(q)/q.
$$

The critical coefficient in (7) is independent of the modulus.
For larger powers even the order depends on the arithmetic of $q$.
The normalized moment on the left of (13) tends to $B_s(1)>0$ along
primes and to zero along factorials. Its set of subsequential limits
over all integers is a closed interval with left endpoint zero.
Section 5 gives a convergent description of the right endpoint.

For context, [Strömbergsson's Theorem 2 and Corollary 2](https://arxiv.org/pdf/1104.0108#page=3)
place the moment threshold of the limiting law at $n=d-1$. Here we
keep the last denomination fixed and retain the rare large values
before taking a limit. In particular the divisor sum in (13) is a
finite-sample calculation. No priority assertion is needed.

## 1. Directional coefficients

A vector $b$ is called primitive if $b\in\mathbf Z^n$ and its
coordinates have gcd one. Write $\langle x\rangle$ for the
representative of $x\bmod1$ in **$(0,1]$**, coordinatewise.
In particular a zero residue has representative 1.
For $A\in(0,1]^n$, define

$$
 g_A=(\prod_i A_i)^{1/n},\quad
 W_A(v)=\max(0,\max_i v_i/A_i)-\min(0,\min_i v_i/A_i),\quad
 T_A(v)=1/(g_A W_A(v))\quad(v\ne0).
$$

For primitive $b$ and $k\ge1$ set
$\mathcal C_k(b)=\{c\in(\mathbf Z/k)^n:\gcd(k,c\wedge b)=1\}$,
using all two-row minors. Modulo 1 the set has one element.
With $A(\theta)=\langle(\theta b+c)/k\rangle$, put

$$
 B_s(k)=\frac1{2k}
   \sum_{b\ {\rm primitive}}
   \sum_{c\in\mathcal C_k(b)}
      \int_0^1 T_{A(\theta)}(kb)^s\,d\theta . \tag{14}
$$

The factor two counts both signs of a direction. There is always a
positive term by choosing $b=e_1$ and $c=e_2\bmod k$.
For example the total of the coordinate directions is exactly

$$
 \frac{n\,k^{-s/n}}{1+(n-1)s/n}
 \sum_{\substack{1\le d_1,\ldots,d_{n-1}\le k\\
                       \gcd(d_1,\ldots,d_{n-1},k)=1}}
           (d_1\cdots d_{n-1})^{-s/n}.
$$

Indeed for $b=e_1$ the first coordinate of $A$ sweeps the unit
interval as $c_1$ and $\theta$ vary. The other coordinates are
$d_i/k$ and $T_A(kb)^n=A_1^{n-1}/(k\prod d_i)$.

To see why (14) occurs, let $M=\mathbf Za+q\mathbf Z^n$.
By (4) of the critical-moment proof, $v=kb$ is primitive in $M$
precisely when $m=q/k=\gcd(q,a\wedge b)$. This condition, together
with primitivity of $a$ modulo $q$, is equivalent to

$$
 a\equiv u b+m c\pmod q,\qquad
 0\le u<m,\quad \gcd(u,m)=1,\quad c\in\mathcal C_k(b). \tag{15}
$$

Indeed contraction with a Bézout vector for $b$ recovers $u\bmod m$
uniquely. Then $c$ is determined modulo $k$ and
$\gcd(q,a\wedge b)=m\gcd(k,c\wedge b)$. Primitivity at primes
dividing $m$ follows from $u$, and at primes dividing $k$ from
the minors with $c$. This includes $m=1$ with $u=0$.
Thus $a/q=A(u/m)$. For nonnegative tests of $a/q$ and $v$,
multiplying the expected sum over primitive $v$ up to sign
by $q^{n-1}P_n(q)/\Phi_q$ gives exactly the right side of (14)
summed over $k\mid q$ with weights $\kappa_q(k)$, replacing the
integrand by the test and the integral by the average over reduced
$u\bmod m$. This uses
$\#\mathcal F_q=q^nP_n(q)$ and
$\varphi(m)/(q\Phi_q)=\kappa_q(k)/k$.
Here and below tests on unoriented lines take the same value at
$v$ and $-v$.

## 2. A summable majorant

Let $I=\{i:b_i\ne0\}$, $r=|I|\ge1$. For $i\notin I$ let
$d_i\in[1,k]$ be the positive representative of $c_i$.
For every $\theta$ we have
$W_A(kb)\ge k$ and $A_iW_A(kb)\ge k|b_i|$ on $I$.
Off $I$ the product is at least $d_i$. Hence

$$
 T_A(kb)^{-n}\ge
 N(k,b,c):=k^r\prod_{i\in I}|b_i|\prod_{i\notin I}d_i . \tag{16}
$$

In particular $N\ge\max(k,\|kb\|_\infty)$.
For $Y\ge1$ the total weight of all triples with $N\le Y^n$ satisfies

$$
 \sum_{N(k,b,c)\le Y^n}\frac1{2\varphi(k)}
     \ll_n Y^n(1+\log Y)^n. \tag{17}
$$

In fact, for each $I,k$ the absolute values and the $d_i$ form
$n$ positive integers of product at most $Y^n/k^r$. There are
$O_n((Y^n/k^r)(1+\log Y)^{n-1})$ choices by summing the first
$n-1$ reciprocals, times at most $2^r k^r$ choices of signs and
remaining $c_i$. Finally
$\sum_{k\le x}1/\varphi(k)\ll1+\log x$, by expanding
$k/\varphi(k)=\sum_{d\mid k}\mu(d)^2/\varphi(d)$
and using $\sum_{d\ge1}1/(d\varphi(d))<\infty$.
No direction or coprimality restrictions are needed for this majorant.

As $\kappa_q(k)/k\le1/\varphi(k)$, dyadic summation in (16)–(17)
bounds the omitted portion $N>Y^n$ of both the integral series and
its finite reduced-residue version by

$$
 O_{n,s}\big(Y^{n-s}(1+\log Y)^n\big). \tag{18}
$$

The same estimate applies to (14) with weights $k/\varphi(k)$
and all $k$. This proves the asserted absolute convergence.
For later use the bound for the omitted portion of the integral
series is uniform over all choices of weights between $0$ and
$k/\varphi(k)$.

## 3. Approximating the actual Frobenius number

Put $U=Z/q^\beta=f/(q^2 g_A)$, $A=a/q$.
The lower width bound and the short-vector lemma give

$$
 \max_{v\in\mathcal V(M)} T_A(v)\le U
 \ll_n \max_{v\in\mathcal V(M)} T_A(v)\le1, \tag{19}
$$

where $\mathcal V(M)$ consists of vectors primitive in $M$.
Indeed $W_A(v)$ is between $q\max_i |v_i|/a_i$ and twice that
quantity. Use $fD\ll_n q$ for a direction minimizing
$D=\min_{0\ne v\in M}\max_i |v_i|/a_i$.
The last inequality for the maximum follows from (16) for every
primitive vector. In particular $U$ is bounded in terms of $n$.

Let $Y=q^{1/(8n)}$, $D_0=Y^n=q^{1/8}$.
For large $q$ there is at most one primitive direction up to sign
with $N\le D_0$. Indeed two such vectors have norm $\le D_0$,
with all minors divisible by $q$ and of magnitude $\le2D_0^2<q$.
The condition $N\le D_0$ treats both signs equally since $c_i$
on the zero coordinates is determined by $a_i/m$.
On samples with no such direction, (19) allows us to charge $U^s$
to a constant times the sum of $T_A(v)^s$ with $N>D_0$.
After the normalization $q^{n-1}P_n(q)/\Phi_q$ its total expectation
is bounded by (18).

For a retained vector $v$, every independent $x\in M$ has
$\|x\|_\infty\ge q/(2D_0)$ by the same minors. Apply (8) of the
[moving-tail proof](frobenius-critical-constant.md) with $L=1$,
$C=D_0$, $H=q/(3D_0)$. That estimate is deterministic and has an
implied constant depending only on $n$. It gives

$$
 0\le U-T_A(v)\ll_n \frac{D_0}{qg_A}. \tag{20}
$$

We record the elementary discrepancy estimate needed both here
and in passing from sums to integrals. For $k\le D_0$,
$m=q/k\ge q^{7/8}$. The discrepancy on intervals of the reduced
residues $u/m$ is at most $O(\tau(m)/\varphi(m))=O(q^{-3/4})$,
by inclusion-exclusion, $\tau(m)=m^{o(1)}$ and
$m/\varphi(m)\le\tau(m)$. This also bounds the error on any
bounded-variation test by that discrepancy times its total variation,
up to an absolute constant, by writing a function of bounded variation
as the difference of two monotone functions.

For a retained $k,b,c$, the fraction of $u$ with
$\min A_i<q^{-1/2}$ is $O_n(D_0 q^{-1/2})$.
A zero component of $b$ has $A_i\ge1/k$.
For $b_i\ne0$ the set of $\theta$ with
$\langle(\theta b_i+c_i)/k\rangle<q^{-1/2}$ has length
$O(kq^{-1/2})$. Indeed there are $O(1+|b_i|/k)$ intervals
of length at most $kq^{-1/2}/|b_i|$. Apply the interval discrepancy
bound on these intervals. Outside this exceptional set (20)
is $O_n(D_0 q^{-1/2})$. Boundedness in (19) gives the same
averaged bound for the difference of the $s$th powers.
By (17), the resulting total normalized error is

$$
 O_{n,s}\big(D_0^2 q^{-1/2}(1+\log q)^n\big)
       =O_{n,s}\big(q^{-1/4}(1+\log q)^n\big). \tag{21}
$$

## 4. From reduced residues to the coefficient

For $N\le D_0$ the test $\theta\mapsto T_{A(\theta)}(kb)^s$
has variation $O_{n,s}(1+\|b\|_\infty)$.
Indeed each coordinate wraps at most $1+|b_i|/k$ times.
Between wraps the coordinates are affine and positive.
The relative order of the functions $kb_i/A_i(\theta)$ can change
only a bounded number of times per interval, since comparisons
reduce to linear equations. On each resulting interval the $n$th
power of $T$ is a rational function of bounded degree depending
only on $n$. Its derivative either vanishes identically or has
boundedly many zeros. Taking the positive $s/n$ power preserves
monotonicity, and (16) bounds each piece and all endpoint values by 1.

The reduced-residue discrepancy therefore gives total replacement
error $O_{n,s}(D_0^2 q^{-3/4}(1+\log q)^n)$ by (17).
Together with (18) and (21) this proves (13).

## 5. The range of the leading coefficient

Write $H_s(q)=\Phi_q P_n(q)^{-1}\sum_{k\mid q}\kappa_q(k) B_s(k)$,
also allowing $q=1$. This is bounded. Its ratio to $\Phi_q$ is
bounded below by $B_s(1)>0$. The omitted terms for $k>K$ tend
to zero uniformly in $q$ by (18), with $Y=K^{1/n}$.

For coprime $q,m$ with all prime factors of $m$ greater than $K$,
the terms at $k\le K$ retain exactly their weights when passing
from $q$ to $qm$. Also $P_n(m)=1+o(1)$ uniformly as $K\to\infty$.
Thus

$$
 H_s(qm)=\Phi_m H_s(q)+o(1)
$$

uniformly in such $q,m$. Given any $t\in[0,1]$, one can choose $m$
a product of arbitrarily large primes, avoiding those of $q$, with
$\Phi_m$ arbitrarily close to $t$. This follows from the divergence
of the sum of prime reciprocals and the vanishing step sizes.
For $t=1$ one large prime suffices. Consequently the closed set of
limits of the normalized moments in (13) is exactly

$$
 [0,H_s^*],\qquad H_s^*=\sup_{q\ge1} H_s(q).
$$

For an explicit limiting prescription, discard $k>K$ and delete
primes $>K$ from the modulus. The latter operation can only increase
the truncated expression since $(1-1/p)/(1-p^{-n})<1$.
For $p\le K$ exponents above $\lfloor\log_p K\rfloor+1$ can be
capped there without changing it. These finite maxima converge
to $H_s^*$ by the uniform tail bound. The same large-prime argument
for any fixed finite list of orders $s>n$ makes the joint limit
set star-shaped about zero. These are consequences of the paper
arguments, independent of numerical extrapolation.
