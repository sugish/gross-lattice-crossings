# Averaging the quadratic residues over a short interval of multipliers

This variant of the [fixed signed test](strip-balanced-characters.md#5-a-test-using-only-congruences)
admits unconditional estimates for both actual primes and signed
factorization counts. It changes the congruence to
$n\equiv-4\lambda j^2\bmod q$. The window, the condition
$n\equiv3\bmod4$ and the weights stay fixed. In particular the
window is **not** recentered to compensate for the multiplier.
There is no implication for the specified multiplier $\lambda=1$,
and the new primes need not give any lattice witnesses.

## 1. Statements

Use the [quadratic row model](strip-balanced-model.md#1-rows-and-weights).
Put $L=\log P$, $H=P^{0.249875}$ and $J=P^{0.24975}$, so
$q\asymp P^{1/2}$, $Y_r=4qH$ and $M_r\asymp JH$.
Write $a_j=-4j^2\bmod q$ and let $\mathcal J_r$ consist of
$4H<j<5H$ satisfying the rounding condition with $(j,q)=1$.
Let $s_n=(n-Z_r)/Y_r$ and
$V_{r,j}(s)=W_1(j/H)W_2(j/H-s-j^2/(qH))$ for $j\in\mathcal J_r$.
Define the row prime weight
$$
 Q_r(\lambda)=\sum_{j\in\mathcal J_r}
    \sum_{\substack{p\ {\rm prime},\ p\equiv3\bmod4\\
                    p\equiv\lambda a_j\bmod q}} V_{r,j}(s_p).
$$
If $(\lambda,q)>1$ this is zero, since every contributing prime
would exceed $q$. For a bounded coefficient $g$ define
$$
 T_r(g,\lambda)=
 \sum_{j\in\mathcal J_r}\,
 \sum_{\substack{n\equiv3\bmod4\\(n,q)=1}}
     g(n)V_{r,j}(s_n)G_q(n(\lambda a_j)^{-1}\bmod q)
$$
when $(\lambda,q)=1$, and zero otherwise. Here $G_q$ keeps precisely
$\operatorname{cond}(\chi^2)>P^{0.3745}$.
Use the [signed coefficient](high-limit-moment.md)
$D_P(n)=\sum_i\sigma_i\#\{(u,v)\in U_i\times V_i:uv=n\}$
and set
$$
 Q(\lambda)=\frac P{\mathcal M}\sum_r Q_r(\lambda),\qquad
 F(\lambda)=\frac P{\mathcal M}\sum_r T_r(D_P,\lambda).
$$
Then $F(1)=F_{\rm high}$. Using the same multiplier in every row
may switch off some rows where it is not a unit.

**Proposition.** Fix a nonnegative smooth function
$w$ compactly supported in $(0,1)$ of integral one.
For any real $B$ and
$A/(P^{0.25025}\sqrt L)\to\infty$ write
$$
 \langle f\rangle=\frac1A\sum_{\lambda\in\mathbb Z}
              w((\lambda-B)/A) f(\lambda).
$$
Let $A'=\min(A,P^{0.3745})$ and
$$
 \Xi_r(g)=\max_{a\in(\mathbb Z/q\mathbb Z)^\times}
   \sum_{\substack{Z_r<n\le Z_r+5Y_r\\
       n\equiv a\bmod q,\ n\equiv3\bmod4}}|g(n)|.
$$
Uniformly in the row,
$$
 \langle Q_r\rangle=(2+o(1))M_r/L,\qquad
 |\langle e(\alpha\lambda)T_r(g,\lambda)\rangle|
 \ll J\Xi_r(g)\left(\frac{q\sqrt L}{A'J}\right)^{1/2}                       \tag{1}
$$
for every real $\alpha$, with $e(x)=\exp(2\pi i x)$.
Consequently $\langle Q\rangle\sim B_P$ and
$\langle F\rangle=o(B_P)$, where $B_P\sim2P/L$.
In every such interval $(B,B+A)$,

* $\gg A$ integers $\lambda$ have $Q(\lambda)\ge B_P/2$,
  counting $\gg\mathcal M/L$ distinct primes on the combined support,
* $\gg A$ integers $\lambda$ have $F(\lambda)\ge-0.925B_P$.

These are separate conclusions. The averaging argument does not
assert that the two sets intersect.

## 2. A fourth moment for the multiplier

For every row modulus $q\asymp P^{1/2}$ and $A\ge1$ put
$$
 L_\chi=\sum_m w((m-B)/A)e(\alpha m)\chi(m).
$$
For $\alpha=0$, uniformly in $B$,
$$
                   \sum_{\chi\bmod q,\ \chi\ne\chi_0}|L_\chi|^4
                         \ll_\kappa q A^2 L.                       \tag{2}
$$

For arbitrary $\alpha$ the same bound holds when the sum is
restricted to conductors $f\ge A$. Here is a proof including prime powers and translated intervals.
First, for characters modulo $f>1$ and any coefficients bounded
by one supported in an interval of length $1\le N\le\sqrt f$,
the fourth moment over **all** characters is
$O(fN^2\log(2f))$. By splitting into a bounded number of intervals
we can suppose $2N^2<f$, treating bounded $N$ trivially.
By orthogonality it suffices to bound $\sum_b R_b^2$ over units
$b\bmod f$, where $R_b$ counts ordered pairs of units $(x,y)$
from the interval with $x\equiv by\bmod f$. The cases $R_b=1$
cost $O(N^2)$. When $R_b>1$, take a shortest nonzero vector
$(u,v)$ in sup norm in the lattice $u\equiv bv\bmod f$.
Its length $s_b$ is at most $N$. All differences of the pairs
are parallel to it, since their determinant with it is divisible
by $f$ and bounded by $2N^2$. Hence $R_b\le1+N/s_b$.
At most $O(S^2)$ choices of $b$ have $s_b\le S\le N$.
Indeed neither coordinate can be zero. For a fixed nonzero
$|v|\le S$ the nonzero $u$ must be divisible by $(v,f)$,
and each such $u$ allows at most $(v,f)$ choices for $b$.
Summing in dyadic $s_b$ proves the moment bound.

Now group the nonprincipal characters by primitive conductor
$f\mid q$, $f>1$. Remove the extra coprimality conditions by
Möbius inversion. Each divisor $d$ of $q$ supported on the
primes outside $f$ gives, up to a factor of modulus at most one,
a sum against the primitive character of scale $N=A/d$,
centre $B/d$ and additive twist $\alpha d$. If $N<1$ use
the trivial one-term bound. For $1\le N\le\sqrt f$ use the
preceding fourth moment. For $N>\sqrt f$, Poisson summation
and the primitive Gauss sum express the sum, up to a unit scalar,
as $N/\sqrt f$ times a sum against the conjugate character
with coefficients independent of the primitive character,
bounded for every $C$ by
$$
             O_C\!\left((1+|k-f\alpha d|/(f/N))^{-C}\right).
$$
This follows by Fourier expansion modulo $f$, using the
Fourier transform of the translated smooth weight.
If $N\le f$, divide the dual line into intervals of length
$f/N$ and sum the fourth norms using the decay. The fourth
moment is $O((N/\sqrt f)^4 f(f/N)^2\log(2f))
=O(fN^2\log(2f))$. If $N>f$ only the untwisted claim is needed. The zero frequency
vanishes and the remaining frequencies cost
$O((N/\sqrt f)(f/N)^2)=O(\sqrt f)$ per character by decay,
so their fourth moment is $O(f^3)=O(fN^2)$.
Since each primitive character induces at most one character at
$q$, and $\tau(q)=O_\kappa(1)$, summing the moment bounds
over $d,f$ proves (2). The estimates work for smooth weights in a fixed compact
interval with uniformly bounded derivatives of each order.

## 3. Two other moments and the principal term

For $0\le t\le5$ let
$$
 U_\chi(t)=\sum_{j\in\mathcal J_r}V'_{r,j}(t)\overline{\chi(a_j)},
 \qquad
 X_\chi(t)=\sum_{\substack{Z_r<n\le Z_r+tY_r\\n\equiv3\bmod4}}
                         g(n)\chi(n).
$$
We have
$$
 \sum_{\chi\bmod q}|U_\chi(t)|^4\ll qJ^2,\qquad
 \sum_{\chi\bmod q}|X_\chi(t)|^2\ll q^2\Xi_r(g)^2.           \tag{3}
$$
The first bound uses the rounding condition. Write
$\rho=P^{-0.000125}$, so $H\asymp r^2\rho$ and $J=H\rho$.
We claim that the multiplicative energy
$$
 \#\{j_1,j_2,j_3,j_4\in\mathcal J_r:j_1j_2=j_3j_4\}\ll J^2 .       \tag{4}
$$
Every solution has entries $au,bv,av,bu$ in that order, by
reducing $j_1/j_3=j_4/j_2$ to a common fraction $u/v$.
Since all four products are at most $5H$, either $u,v$ or
$a,b$ are both at most $\sqrt{5H}$. By transposing the factors
if needed, count the former case allowing any common divisor
in $u,v$. Write $u=du'$, $v=dv'$, $(u',v')=1$,
$U\le\max(u',v')<2U$ with $U$ dyadic.
No entry is divisible by $r$ by the rounding condition.

For fixed $d,u',v'$, an admissible $a$ gives representatives
$x,y$ of $4adu',4adv'\bmod r$ of absolute value at most
$2r\rho$. Therefore $v'x-u'y\equiv0\bmod r$. There are
$O(1+U\rho)$ possible multiples of $r$ on the left. For each
such value there are $O(1+r\rho/U)$ pairs by coprimality,
and each pair fixes $a\bmod r$. Since $r\rho^2\to\infty$,
this bounds the number of $a$ by
$$
 \ll \left(\frac{H}{dU}+r\right)
              \left(\rho^2+\frac{\rho}{U}+\frac{U\rho}{r}\right).
$$
The same holds for $b$. With $O(U^2)$ choices of $u',v'$,
the sum of the squared bounds over $d\le\sqrt{5H}$ and
dyadic $U\le\sqrt{5H}/d$ is
$$
 \ll H^2(\rho^4\log P+\rho^2)
     +r^2(\rho^4 H+\rho^2\sqrt H\log P)
     +\rho^2(H^3/r^2+H^2)\ll J^2 .
$$
Indeed the last two terms in parentheses come from the
$U\rho/r$ term by summing $U^2$ and $U^4$ over the dyadic range.
This proves (4).

Orthogonality in (3) asks instead for
$(j_1j_2)^2\equiv(j_3j_4)^2\bmod q$. The ratio of the two
products lies among $O_\kappa(1)$ square roots of unity by CRT.
For each such root the correlation of product multiplicities
is at most their sum of squares by Cauchy. All products are
less than $q$ for large $P$, so this last sum is (4).
This includes even the characters with $\chi^2=\chi_0$.
The second bound of (3) follows by orthogonality.

For $T_r$, expand $G_q$ and integrate by parts in $t$.
The average in (1) becomes
$$
 -\frac{1}{A\varphi(q)}
 \int_0^5\sum_{\operatorname{cond}(\chi^2)>P^{0.3745}}
        L_{\bar\chi}\, U_\chi(t)\,X_\chi(t)\,dt .
$$
First suppose $A=A'$, smaller than each
conductor $\operatorname{cond}(\chi)$ present. Hölder with
(2) and (3) bounds this by
$$
 \ll J\Xi_r(g) L^{1/4}\left(\frac{q}{AJ}\right)^{1/2}.
$$
For larger $A$ use a smooth partition of unity at scale
$A'$. After rescaling, the local smooth weights
are supported on a fixed compact interval and bounded in each
derivative uniformly. The number of pieces is
$O(A/A')$, absorbed by the normalization.
This avoids additive resonances at lengths longer than the
primitive conductor.

For $Q_r$ take $g=\mathbf1_{\rm prime}$, $\alpha=0$ and
expand the full congruence over characters. The same proof
bounds **all** nonprincipal terms together by
$o(JH/L)$, now using the untwisted (2) and
$\Xi_r(\mathbf1_{\rm prime})\ll H/L$ from Section 4.
In particular no convention about a quadratic sign is needed.
For the principal character,
$$
 \frac{L_{\chi_0}}A=\frac{\varphi(q)}q+
                  O_\kappa(1/A)
$$
by inclusion-exclusion. By the prime number theorem for the
fixed class $3\bmod4$, uniformly for $j\in\mathcal J_r$,
$$
 \sum_{p\equiv3\bmod4} V_{r,j}(s_p)
   =W_1(j/H)\frac{Y_r}{2L}(1+o(1)).
$$
Indeed [Thorner–Zaman, Theorem 1.1](https://arxiv.org/pdf/2108.10878#page=1)
applies for modulus four on all subintervals of fixed positive
relative length in the window, since $0.749875>7/12$.
The approximation by a fixed partition is uniform in the
translate of $W_2$, whose integral is one. For modulus four
there is no exceptional real zero, also directly by positivity
of the alternating series for the nonprincipal character on
the positive real axis. Finally
$\sum_{j\in\mathcal J_r} W_1(j/H)=(1+o(1))M_r/H$
by the [period and nonunit counts](strip-balanced-characters.md#1-a-projection-identity).
Combining the factors, including $1/\varphi(q)$, gives
$Y_r M_r/(2qHL)=2M_r/L$ to leading order, proving (1).

## 4. From signed averages to positive proportions

For any unit residue modulo $q$ there are $O_\rho(H/L)$
integers in the window in the required class modulo four
having no prime factor at most $P^\rho$, for fixed
$0<\rho<\min(\epsilon,\kappa/8,0.001)$. This is the progression
sieve in [the residue-moment argument](high-limit-moment.md#2-the-cost-of-selecting-only-the-sampled-residues).
It applies to primes and to the support of $D_P$.
The operator with kernel $G_q$ has uniformly bounded
$\ell^\infty$ norm by the subgroup expansion in the same argument.
It follows that $Q_r(\lambda)+|T_r(D_P,\lambda)|\ll M_r/L$
uniformly, allowing zero rows. Hence $Q(\lambda)+|F(\lambda)|\ll B_P$
for each $\lambda$. Since $w$ is bounded with mean one in the
limit, each positive-proportion assertion follows separately
from (1). The weighted primes are distinct across rows by
disjointness of the windows and within a unit row by injectivity
of $j\mapsto\lambda a_j\bmod q$. Each has bounded raw weight.

In either assertion one can also require that all but $o(K)$
rows are units for the chosen multiplier, where $K=|\mathcal R|$.
For each row the unweighted fraction of nonunit multipliers in
the interval is $O_\kappa(P^{-\kappa/8}+A^{-1})$ by counting
multiples of primes dividing $q$. Average over rows and use
Markov's inequality. This still gives no control at $\lambda=1$.
