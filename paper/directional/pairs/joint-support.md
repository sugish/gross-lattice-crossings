# Where the joint density is positive

This note uses the [joint smoothness theorem](joint-smooth.md) and
extends the [scalar sign control](critical-positive.md) to several
square classes. It concerns only the limiting random series. Fix
$9/2\le s_1<\cdots<s_n$, write $\delta_i=s_i-9/2$ and $\gamma=2^{-2/3}$.
Let $\mathcal U$ be a fixed reduced residue class of profinite units
modulo $m$, with its normalized Haar law, allowing $m=1$. Denote by $f$
the continuous density of
$Y=(\mathcal S_{s_1}(u),\ldots,\mathcal S_{s_n}(u))$.

## 1. Directions determined by the omitted Euler factors

Use the coefficients $c_k(u)$ of [the scalar proof, Section 1](critical-smooth.md),
and set $c_1=0$. Thus $c_k(u)$ includes the factor at 2, depends only on
$u\bmod 8$, and is positive exactly when $k$ has at least two distinct
prime factors. For odd primes write $Z_q=\left(\frac{u}{q}\right)$ and
$\sigma_{dq}=\left(\frac{-d}{q}\right)$. For every squarefree positive
integer $d$, including 1, define

$$
 w_{d,i}(u)=
 \sum_{r\ge1} c_{dr^2}(u)
       \left(\frac{\gamma}{dr^2}\right)^{\delta_i}
       \prod_{\substack{q\mid r\\q>2}}
          (1-\sigma_{dq} Z_q/q),\qquad
 w_d=(w_{d,1},\ldots,w_{d,n}).
$$

These vectors are defined at **every** $u\in\mathcal U$. They are
strictly positive coordinatewise and continuous, with
$\|w_d\|\ll_n d^{-7/2}$ by uniform convergence, since the product
is at most $\tau(r)$ and $c_k\ll k^{-7/2}$. Almost surely,

$$
 P_d(u)=\prod_{q>2}(1-\sigma_{dq}Z_q/q)^{-1}>0,\qquad
 Y=\sum_{d\ \mathrm{squarefree}} P_d(u)w_d(u).
 \tag{1}
$$

Indeed the odd Euler products of $d$ and $dr^2$ differ exactly by
the omitted factors in $w_d$. All moments of $P_d$ and $1/P_d$
are bounded uniformly in $d$ by (1) of the scalar proof. We use
the continuous $w_d$, rather than values of $P_d$ at exceptional
points, to define the following cone.

**Theorem.** Let $C(u)$ be the convex cone of all **finite** nonnegative
linear combinations of the vectors $w_d(u)$. Then

$$
 \{x:f(x)>0\}=\Omega:=\bigcup_{u\in\mathcal U}\operatorname{int} C(u),
 \qquad \operatorname{supp}(Y)=\overline\Omega .
 \tag{2}
$$

The union is taken after forming each cone. Combining directions from
unrelated choices of signs is unnecessary.

## 2. Necessity

Fix the $n$ squarefree integers $d_j=2\ell_j$ chosen in the
[joint proof, Section 1](joint-smooth.md). The matrix $W(u)$ with columns
$w_{d_j}(u)$ has uniformly bounded inverse. In fact, divide the $j$-th
column by $c_{d_j}=2b_{d_j}>0$, and divide row $i$ by $\gamma^{\delta_i}$.
The entries are between $d_j^{-\delta_i}$ and $C d_j^{-\delta_i}$
by the same ratio estimate (1) there, now with no Fourier block.
The reverse permutation argument applies with the same choice of
sufficiently separated indices.

Use the Euclidean norm. For almost every $u$ a ball around $Y$ of radius
$c\min_j P_{d_j}(u)$ lies in $\operatorname{int} C(u)$, for a fixed $c>0$.
To see this, take $2c\sup_u\|W(u)^{-1}\|<1$. Every finite partial sum
of (1) including these indices admits perturbations of norm up to
$2c\min_j P_{d_j}$ by adjusting only their coefficients, which remain
positive. Pass to a partial sum within $c\min_j P_{d_j}$ of $Y$.
This argument does not require $C(u)$ to be closed.

If $x\notin\Omega$, the probability that $\|Y-x\|<h$ is thus at most
$\Pr(\min_j P_{d_j}\le h/c)=O_N(h^N)$ for each $N>0$, by the reciprocal
moment bounds. Taking $N>n$ and using continuity gives $f(x)=0$. In fact all derivatives vanish there. A first nonzero homogeneous Taylor term of degree $j$ would be nonnegative with positive integral over the unit ball and give mass of order $h^{n+j}$.

## 3. Finite independent changes of scale

Fix a finite set $D$ of squarefree indices. For $a_0>0$ and $a_d>0$
for $d\in D$, consider the random vector

$$
 Y_a=a_0\sum_{d\notin D} P_dw_d +\sum_{d\in D}a_d P_dw_d .
 \tag{3}
$$

**Claim.** These vectors have continuous densities $f_a$ with a common
Lipschitz bound when the parameters vary over a compact box inside
the positive orthant. Moreover, $f(x)=0$ implies $f_a(x)=0$ for
**every** such choice of positive scales.

To prove the claim work first over a fixed refinement modulo
$\operatorname{lcm}(8,m)$. If the original density vanishes at $x$,
each component density vanishes there because the mixture is finite
with positive weights and continuous nonnegative densities. It will
therefore suffice to mix the results for these refinements.

Fix the parameters. For each integer $K>\max(\{m,6\}\cup D)$ put
$M=8\operatorname{lcm}(1,\ldots,K)$ and
$G=(\mathbb Z/M\mathbb Z)^\times$. For squarefree $d\le K$ the functions
$\chi_d(b)=\left(\frac{-d}{b}\right)$ on $G$ are distinct real
characters. Indeed they come from the distinct fundamental discriminants
of $\mathbb Q(\sqrt{-d})$, with conductors dividing $4d$, and we restrict
to units modulo $M$. Thus they are orthonormal for uniform averaging
on $G$. Let $t_0=\log a_0$, $t_d=\log(a_d/a_0)$ for $d\in D$, and put

$$
 \alpha_b=t_0\mathbf 1_{\{b=1\}}
            +\frac1{|G|}\sum_{d\in D}t_d\chi_d(b).
$$

Then $\sum_b|\alpha_b|\le |t_0|+\sum_{d\in D}|t_d|$, independently
of $K$. For every squarefree $e\le K$,

$$
 \sum_{b\in G}\alpha_b\chi_e(b)
   =t_0+\sum_{d\in D}t_d\mathbf 1_{\{e=d\}}.
 \tag{4}
$$

For each nonzero $\alpha_b$, pick finitely many primes $q\equiv b\bmod M$
with $q>K|G|$ and $4^j<q<2\cdot4^j$ for some $j\ge1$, stopping when
their reciprocal sum first reaches $|\alpha_b|$. The overshoot is at
most $1/(K|G|)$. This uses the prime number theorem in progressions for
**fixed** $K$, as in the scalar positivity proof. Prescribe
$Z_q=\operatorname{sgn}(\alpha_b)$ on those primes. Write $F_K$ for
the union of the selected sets. Its reciprocal sum is bounded by a
constant uniform for all parameters in the chosen compact box.

Overwrite these signs in the original sample to get $Y_{a,K}$.
This has precisely the conditional law given the prescribed signs.
For $k=er^2\le K$ with $e$ squarefree, none of these primes divides $k$.
By (4) and $\sum_{q>K}q^{-2}\ll1/K$, the new Euler multiplier on
$F_K$ is $a_e\exp(O(1/K))$ when $e\in D$, and $a_0\exp(O(1/K))$
otherwise. For $k>K$ it is bounded uniformly by the reciprocal-sum
bound. The inverse of the original Euler multiplier at $F_K$ differs
from 1 by $O(K^{-1/2})$ in $L^2$, uniformly in $k$. Indeed it has
expectation 1 and second moment
$\prod_{q\in F_K}(1+\sigma_{kq}^2/q^2)=1+O(1/K)$.
By Cauchy–Schwarz, the moment bounds of the scalar proof and
$\sum_{k>K} c_k\ll K^{-5/2}$, this proves
$\mathbb E\|Y_{a,K}-Y_a\|\to0$. The truncation is by the original
index $k$ here, so changes to the omitted factors at large $r$ are
included in the tail.

The joint Fourier estimate is uniform in these prescriptions.
Use the complementary blocks with $X=2\cdot4^j$ from
[Section 6 of the scalar proof](critical-smooth.md). The additional
fixed factors and inverses are bounded by the reciprocal-sum estimate,
and the square-class ratio (1) of the joint proof holds for every
assignment of exterior signs for which the products converge, hence almost surely. Thus the characteristic functions are
bounded by $C_N(1+\|\xi\|)^{-N}$ uniformly in $K$ and in the parameters
of the box. The bound passes to the limit. Choosing $N>n+1$ gives
uniform convergence of densities for each fixed $a$ and a common
Lipschitz bound by Fourier inversion. For every $K$ the conditional
density vanishes at $x$ if the original one does, by finite mixing
over the assignments on $F_K$. Passing to the limit proves the claim.

## 4. Sufficiency

Fix $x\in\operatorname{int} C(u_*)$ for some $u_*\in\mathcal U$.
Let $I=\{d_1,\ldots,d_n\}$ be the fixed indices in Section 2. There is
a finite set $D\supseteq I$ and a representation
$x=\sum_{d\in D}\beta_d w_d(u_*)$ with all $\beta_d>0$.
Indeed first subtract a sufficiently small positive multiple of
$\sum_{d\in I} w_d(u_*)$, represent the remainder in the cone, and
add back the subtracted terms.

By continuity and invertibility there are an open neighborhood
$V$ of $u_*$, a number $\rho>0$ and $\epsilon>0$ such that

$$
 W(u)^{-1}\left(z-\sum_{d\in D\setminus I}b_d w_d(u)\right)
 \ \in [\epsilon,\epsilon^{-1}]^n
 \tag{5}
$$

for $u\in V$, $\|z-x\|<2\rho$ and $|b_d-\beta_d|<\epsilon$ for
$d\in D\setminus I$. Shrink $\epsilon$ if necessary so the latter
intervals are positive. The neighborhood $V$ has positive Haar
probability in $\mathcal U$. Since all products in (1) are positive
and finite almost surely, we can choose a finite $M_1>1$ such that
the event

$$
 E=\{u\in V:\ \|Y\|\le M_1,\quad
       M_1^{-1}\le P_d\le M_1\ (d\in D)\}
$$

has positive probability. Now fix $0<a_0<\rho/M_1$. On $E$ the
background vector $a_0\sum_{d\notin D}P_dw_d$ has norm below $\rho$
by coordinatewise positivity.

Independently of $u$, choose the $a_d$ for $d\in D$ independently
uniform in a single compact interval $[l,h]\subset(0,\infty)$.
Choose it wide enough that for every $P\in[M_1^{-1},M_1]$ the interval
$[lP,hP]$ contains $[\epsilon,\epsilon^{-1}]$ and all intervals
$[\beta_d-\epsilon,\beta_d+\epsilon]$ for $d\in D\setminus I$.
For $u\in E$, the random variables $b_d=a_dP_d$ have conditional
densities bounded below there by $1/((h-l)M_1)$. The event that all
$b_d$ for $d\notin I$ in this finite family are within $\epsilon$ of
their targets has probability bounded below uniformly on $E$.
On this event, for every point of the ball $B(x,\rho)$, subtract
the background and apply (5). The change of variables from the remaining
$n$ coefficients has Jacobian $|\det W(u)|$, bounded above uniformly.
Thus the resulting mixture assigns to each Borel subset of $B(x,\rho)$
at least a fixed positive constant times its Lebesgue measure.

On the other hand this same mixture has continuous density
$\mathbb E_a f_a$ by Section 3. Measurability follows from Fourier
inversion in (3), with the common integrable majorant. The density is
therefore positive at $x$. If $f(x)$ were zero all $f_a(x)$ would
vanish, a contradiction. This proves (2).

## 5. Two distinct degrees give an explicit wedge

For $n=2$ put $\Delta=s_2-s_1>0$. Then

$$
 \Omega=\{(x,y):x>0,\ 0<y<Rx\}.
$$

Here $R$ is the slope $w_{6,2}/w_{6,1}$ obtained by prescribing
$\sigma_{6q}Z_q=1$ at every prime $q\ge5$ not dividing $m$, and
retaining the fixed signs for $q\mid m$. The prescription is only
used to evaluate the continuous series $w_6$. It need not give a
convergent Euler product $P_6$.

Indeed the slope of $w_d$ is a weighted mean of
$(\gamma/(dr^2))^\Delta$. The first active index is 6, so for
$d\ne6$ the slope is at most $(\gamma/7)^\Delta$. Slopes tend to zero
as $d\to\infty$. For $d=6$, normalize the weights in the first coordinate
to a probability on $r$. Relative to the term $r=1$ each weight is
at most $2\tau(r)^2 r^{-8}\le8r^{-7}$ by the coefficient calculation
in the joint proof. Thus

$$
 \mathbb E[2\log r]\le16\sum_{r\ge2} r^{-7}\log r
 \le\frac{\log 2}{6}+\frac1{144}<\log(7/6).
$$

The second inequality uses the first term and the integral from 2
to infinity. Jensen's inequality gives slope strictly above
$(\gamma/7)^\Delta$ for every choice of signs. At a prime $q\ge5$,
choosing $\sigma_{6q}Z_q=1$ reduces only weights with $q\mid r$,
each with individual slope below the current mean. Hence it maximizes
the ratio in that coordinate. Successive choices and continuity give
the stated maximum. They are compatible with the fixed residue by
the product structure of $\mathcal U$. Applying (2) yields the wedge.
