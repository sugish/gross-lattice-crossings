# The earliest completions of a Gross plane

A uniformly chosen short plane can have $M$ distinct Gross completions.
Their delays satisfy exact arithmetic constraints, yet the first few
delays, on the scale of their mean spacing at zero, have the arrival
law of a Poisson process. The result below takes the prime $p$ to
infinity first, then lets the number of distinct prime factors of the
layer index $k$ tend to infinity. It also determines how the signs of
the earliest completions overlap. Section 4 gives a quantitative
criterion for taking both limits together.

## 1. Sample and result

Let $p>3$ be prime, $p\nmid k$, and put $m=\omega(k)\ge2$,
$M=2^{m-1}$. Choose **one unoriented plane uniformly** from the
isometry classes of positive integral binary lattices with reduced Gram
matrix
$$
 J=\begin{pmatrix}d&u\\u&e\end{pmatrix},\qquad
 de-u^2=4kp,\qquad 2|u|\le d\le e<p/k.
$$
Require a saturated embedding in a Gross lattice of a maximal order
in the rational quaternion algebra ramified at $p$ and infinity.
Fix the content $g=\gcd(d,2u,e)$ by choosing one available row.
The discriminant $\Delta$ is that of the primitive norm polynomial
$J/g$. The notation for the mark and its square agrees with
[the fixed-layer argument](layer-atoms.md#1-plane-classes-and-the-two-delays).

| $g$ | Availability | $\Delta$ | Mark order $N$ | Square modulus $L$ | $c_g$ |
|---:|:---|---:|---:|---:|---:|
| 1 | all $k$ | $-16kp$ | $2k$ | $4k$ | $4M$ |
| 4 | $k$ odd and $kp\equiv3\bmod4$ | $-kp$ | $k$ | $k$ | $2M$ |

The number of distinct completions is $M$. For a completion $X$ put
$$
 h_X=\min\{n\ge1:r_X^*(n)>r_Y^*(n)\},\quad
 Z_X=\frac{\pi M}{2\sqrt{kp}}(h_X-p/k),\quad
 \Xi=\sum_X\delta_{Z_X}.
$$
Here $Y$ is **any** different completion of that plane and $r^*$ counts
primitive representations with both signs. Section 2 checks that $h_X$
is independent of $Y$ and that the $Z_X$ are distinct. Write
$Z_{(1)}<\cdots<Z_{(M)}$ in increasing order, and $\Lambda$ for the
plane rescaled to covolume one, up to orthogonal maps.

Each completion has a sign vector $\sigma\in\{\pm1\}^m$ modulo overall
negation. Fix one prime divisor of $k$, for instance the smallest, and
use representatives with that sign positive. The labels depend on a
reference completion, but for two completions $\sigma,\tau$ the product
$\sigma_i\tau_i$ does not, as explained in Section 3. Set
$$
 W(\sigma,\tau)=m^{-1/2}\sum_{i=1}^m \sigma_i\tau_i.
$$
Taking $|W|$ even removes the choice of the distinguished prime.

**Theorem (iterated limit).** For every fixed $k$, first take the weak
limit over $p\to\infty$ in the chosen row. Then let $\omega(k)\to\infty$.
The joint limit of $(\Lambda,\Xi)$ is the product of the usual Haar
shape law and a Poisson point process of intensity one on $[0,\infty)$.
For any fixed $r$, the first $r$ points converge jointly to
$$
 (S_1,\ldots,S_r),\qquad S_j=E_1+\cdots+E_j,
 \qquad E_i\ \text{independent of law }\mathrm{Exp}(1).
$$
The $\binom r2$ values of $W$ between the corresponding completions
converge jointly to independent standard normals, independently of
those arrival times and of the limiting shape. In particular the
absolute overlaps converge to independent half-normal variables.
Prime powers dividing $k$ may have arbitrary exponents.

Two consequences are
$$
 \Pr(Z_{(1)}>x)\longrightarrow e^{-x}\quad(x\ge0),\qquad
 \Pr(Z_{(2)}/Z_{(1)}>x)\longrightarrow 1/x\quad(x\ge1).
$$
The second formula follows by conditioning on $E_1$ and requiring
$E_2>(x-1)E_1$. The ratio concerns **delays after subtracting $p/k$**.
The two completions are selected by their order among all $M$.

## 2. From planes to marked shapes at fixed level

Here are the checks needed to apply the earlier two-completion
calculation to an entire family at once.

* The [completion congruences](fixed-planes.md#1-completion-labels)
  give one free orbit of exact-order-$N$ columns $q$ under
  $U=\{a\in(\mathbb Z/N)^\times:a^2\equiv1\bmod L\}$. After division
  by signs there are $M$ columns. Indeed a unit leading coefficient
  of the primitive form makes the second coordinate a unit, determines
  the first from the mixed congruence and leaves one square-root
  condition. The column in the original Gram formula is $\sqrt g\,q$
  modulo $2k$, so in **both** rows the shift is $q/N$.
* Since $k\ge6$, the hypothesis $4e<p$ required in
  [the isometry argument](fixed-planes.md#3-from-labels-to-pairs)
  holds. An improper symmetry would force a reduction boundary or
  $u=0$, excluded there by primality of $p$. Thus the only plane
  automorphisms are $\pm I$. The vectors below $p/k$ generate exactly
  this plane, so an isometry of completions can identify only opposite
  columns or identical ones. Each retained plane accounts for exactly
  two proper classes, both giving the same distances and sign products.
* The [outside-minimum lemma](many-completions.md#a-first-excess-determined-by-the-lattice-alone)
  applies to every two distinct completions. A minimizing vector outside
  the plane has height $\pm1$ and squared norm
  $\le p/k+(d+e)/4<p$. Together with the plane basis it gives three
  basis norms below $p$. By [three-norm rigidity](../limits/README.md#1-matrices-short-norms-and-a-common-plane)
  no other completion represents that last norm. Below it the first
  lattice counts only primitive vectors from the saturated plane.
  This proves the assertions about $h_X$ and distinctness. Since the
  plane area is $2\sqrt{kp}$, a unit-area basis matrix $B_\Lambda$
  has Gram matrix $J/(2\sqrt{kp})$, and
  $$
   Z_X=\pi M\,\operatorname{dist}
   (B_\Lambda q/N,0\bmod\Lambda)^2. \tag{1}
  $$
  Here the distance is to the origin of $\mathbb R^2/\Lambda$.

For clarity we spell out the measure used in this passage. Use
$[G]=\mathrm{PGL}_2(\mathbb Q)\backslash\mathrm{PGL}_2(\mathbb A)$,
the torus probability $\nu_{p,k,g}$ and the determinant condition
$E_g$ of [the marking construction, §§2–4](layer-atoms.md#2-a-projectively-well-defined-marking).
The finite frame $B$ gives the mark $[q]=U b B v_g$ with
$b^2\equiv-(\det B)^{-1}\bmod L$. A finite central unit scales $B$
and $b$ inversely. A change of integral basis acts on the mark by
the inverse basis change. In particular the whole family in (1)
descends to the projective frame. On the ideal class of primitive
norm matrix $H_I$ the identity
$$
 \operatorname{adj} H_I\equiv(\det B)^{-1}
       (Bv_g)(Bv_g)^t\pmod L
$$
shows that $E_g$ picks exactly the completable classes. For the
reverse implication use a local unit coordinate of $Bv_g$ in the
diagonal congruence at each prime of $L$. This recovers a square
root modulo $L$ even when the mixed congruence is imposed only
modulo $N$. Haar measure on the torus gives equal mass to the proper
classes, and the [unit square-class count](fixed-planes.md#2-counting-proper-classes)
gives $\nu_{p,k,g}(E_g)=1/c_g$.

At fixed $k$ the torus is maximal and anisotropic over $\mathbb Q$.
The discriminant of the homogeneous toral set tends to infinity
by the [primitive-generator calculation](layer-atoms.md#4-limit-and-exact-equalities).
By [Einsiedler–Lindenstrauss–Michel–Venkatesh, Theorem 4.6](https://annals.math.princeton.edu/wp-content/uploads/annals-v173-n2-p05-p.pdf#page=19)
each subsequential vague limit has full mass and is invariant under
the image of $\mathrm{SL}_2(\mathbb A)$. This suffices despite the
possible adelic component obstruction. The fixed clopen restriction
$c_g1_{E_g}$ preserves weak convergence along that subsequence and
invariance by $\mathrm{PSL}_2(\mathbb R)$. The marked frame space is
transitive for this real group since $\mathrm{SL}_2(\mathbb Z)$ acts
transitively on primitive columns modulo $N$. Its invariant probability
is unique. Hence after forgetting rotations we have the Haar plane
with an exact-order-$N$ point chosen uniformly, then taken modulo $U$.
All orbits have the same size. The projection to unoriented planes
keeps all our statistics.

The cutoff $e<p/k$ removes asymptotically zero mass. On any fixed
compact set of shapes, $e\ll\sqrt{kp}$, so the cutoff eventually
holds. Exhaust by compact sets in the probability limit just proved.
This argument also gives nonemptiness for large $p$ in each row.
Equivalently, [the fixed-layer count](layer-atoms.md#1-plane-classes-and-the-two-delays)
gives $h(\Delta)/(2c_g)+O_k(1)$ unoriented planes, where $h$ is
the proper class number.

The finite point measure in (1) depends continuously on the marked
shape. For statistics of the labels in arrival order we also need
absence of ties in the limiting marked law. For two classes distinct
up to sign, any two candidate lifts $v,w$ in basis coordinates satisfy
$vv^t\ne ww^t$. Equality of their norms cuts out a proper linear
condition on the positive binary matrix before rescaling, hence a
null set of shapes. Take the countable union over lifts. Away from
these ties the ordering is locally constant in the marked cover.
This proves convergence for the ordered statistics too.

## 3. The full orbit and the second limit

Write $k=\prod_{i=1}^m\ell_i^{a_i}$ with the distinguished prime
first. Use pairwise coprime orders $n_i\ge3$ as follows.

| Case | $n_i$ | Common shift $T$ |
|:---|:---|:---|
| $g=1$, $k$ odd | $\ell_i^{a_i}$ | uniform nonzero 2-torsion |
| $g=1$, $k$ even | $2^{a_i+1}$ at $2$, $\ell_i^{a_i}$ elsewhere | $0$ |
| $g=4$ | $\ell_i^{a_i}$ | $0$ |

Conditional on the lattice, an exact-order-$N$ point is the sum of
$T$ and independent uniform points $U_i$ of exact orders $n_i$, all
independent of $T$. This is the primary decomposition of the torsion
group, with the full order required in each factor. The action of $U$
gives every independent choice of local signs. At an odd prime power
the only square roots of one are $\pm1$. At $2^{a+1}\parallel N$ with
$a\ge1$, an odd integer $b$ satisfies $2^{a+2}\mid(b-1)(b+1)$
exactly when $b\equiv\pm1\bmod 2^{a+1}$, since one of the two factors
has valuation one. If $2\parallel N$ the local action is trivial.
Consequently the points representing the entire family up to negation
are
$$
 X_\sigma=T+\sum_{i=1}^m\sigma_i U_i,\qquad
 \sigma_i\in\{\pm1\},\quad \sigma_1=1. \tag{2}
$$
Here $T=-T$ and $n_i>2$ for every signed component. Choosing a different
generator in the orbit multiplies every sign vector by the same
coordinatewise sign vector after fixing its first sign. This proves the
claimed invariance of the overlaps. Equivalently, to find $W$ from
two labels, take their relative multiplier modulo global sign and
normalize its first local sign to $+1$.

The [signed torsion theorem](poisson-signs.md) applies to (2) on
every fixed unit-area plane. It gives the claimed Poisson limit and
the joint law of the overlaps of the first $r$ labels. Its limit does
not depend on the plane. Integrate **bounded** continuous tests against
the Haar shape law and apply bounded convergence. This proves the
iterated theorem and independence of the shape. In particular the
argument does not integrate unbounded factorial moments over the cusp.

**Allowing both contents.** The theorem above is row by row. For a
uniform plane in the union one can first fix $kp\bmod8$ during the
inner limit. When both rows occur, the limiting odds of content one
to content four are
$$
 \frac{h(-16kp)}{2h(-kp)}
 =2-\left(\frac{-kp}{2}\right)
 =\begin{cases}3&kp\equiv3\bmod8,\\1&kp\equiv7\bmod8.\end{cases}
$$
Indeed the order of discriminant $-kp$ has odd conductor, multiplication
of the conductor by four introduces only the Euler factor at two,
and the unit groups agree. Apply the [order class number formula,
(2.17)](https://arxiv.org/pdf/2002.03232#page=13). The symbol denotes
the Kronecker symbol. Both row limits approach the same law as $m$
grows, so the mixture has that law too. No convergence of the mixture
weights across residue classes at fixed $k$ is required.

## 4. A criterion for a simultaneous limit

Let $\mu$ denote Haar probability on $[G]$. The following estimate is
the only extra input in this section. See the [level calculation](poisson-level.md)
for its scope and sources.

**(U)** Suppose there are $\delta>0$, $A\ge0$ and a fixed integer
$d_0\ge0$ such that for every fixed compact set $H$ of unmarked shapes
$$
 \left|\nu_{p,k,g}(\Phi)-\mu(\Phi)\right|
 \ll_H p^{-\delta}k^A
       \sum_{\operatorname{ord}D\le d_0}\|D\Phi\|_\infty. \tag{U}
$$
The test is smooth, supported above $H$, right invariant by
$\mathrm{SO}_2(\mathbb R)$ and by the image of the principal congruence
subgroup $K(4k)$ of $\mathrm{GL}_2(\widehat{\mathbb Z})$. The $D$ are
monomials in a fixed basis of infinitesimal real right translations,
including the identity. The estimate is for the full torus probability
before restricting to $E_g$.

**Transfer proposition.** Along any sequence in the scope of (U) with
$m\to\infty$ and
$$
 k\le p^\eta,\qquad 0<\eta<1/3,\qquad \eta A<\delta,
$$
all conclusions of Section 1 hold in a single limit over $(p,k)$.
A mixture of available rows satisfying (U) needs no restriction on
the limiting weights. The geometric condition $4k^3<p$ is necessary
even for nonemptiness, since $4kp=de-u^2\le e^2<(p/k)^2$.

**Proof.** Right multiplication by a finite integral frame with
arbitrary unit determinant permutes the determinant square classes
transitively. Thus $\mu(E_g)=1/c_g$.
Conditional on $E_g$, the marked Haar law follows by the same real
transitivity as in Section 2. For the torus side the exact mass is
already known from the proper class count. Thus comparison uses the
same factor $c_g\le4M$ on both sides.

Take a smooth shape cutoff $0\le\chi\le1$ supported inside $H$. For
$f\ge0$ smooth with compact support on $[0,\infty)$ use the test
$$
 \Phi=c_g1_{E_g}\chi(\Lambda)
       \exp\left(-\sum_\sigma f(Z_\sigma)\right)
$$
on the marked frame, extended by zero off $E_g$. Define $Z_\sigma$
there by the distance in (1), regardless of the arithmetic cutoff.
The finite action preserves the test at level $4k$ by the determinant
and column formula, since $N,L\mid4k$. The real action rotates or
deforms the lattice and its marked points together.

On a compact neighbourhood of $H$ the injectivity radius is bounded
below. For large $m$ all nonzero summands, including those from
derivatives of $f$, use distances $O_f(M^{-1/2})$ and have a unique
short lift. The composition is smooth also where more distant lifts
tie, since it vanishes there locally. In a unit-area frame the lift
changes by the same real linear map as the lattice. Every fixed-order
derivative of its squared length is bounded by a constant times its
squared length at the point of evaluation. Consequently derivatives
of each $f(Z_\sigma)$ of order at most $d_0$ are $O_{f,H,d_0}(1)$, and
the sum of norms in (U) is $O_{f,\chi,d_0}(M^{d_0+1})$ for the displayed
test. Since $k\ge m!$, every fixed power of $M$ is $k^{o(1)}$.
The comparison error tends to zero.

Taking $f=0$ and letting $\chi$ exhaust shape space proves tightness
after the determinant restriction. On each such compact set
$e\ll_H\sqrt{kp}<p/k$ eventually, as $k^3/p\to0$. Thus discarding the
failed cutoff and renormalizing changes bounded expectations by
$o(1)$. For general $f$ the Haar comparison tends to the Laplace
functional of the Poisson process times the integral of $\chi$,
by Section 3. These tests determine joint weak convergence, including
at zero. In particular we need no uniform estimate for the number of
discarded classes near the cusp.

**Keeping the signs.** To transfer the overlap assertion, fix $s$ and
use instead
$$
 c_g1_{E_g}\chi(\Lambda)
 \sum_{\lambda_1,\ldots,\lambda_s}^{*}
 w((W(\lambda_i,\lambda_j))_{i<j})
 \prod_{i=1}^s f_i(Z_{\lambda_i}),
$$
where the star requires distinct labels, $w$ is bounded continuous
and the $f_i$ are smooth and compactly supported. All relative signs
are locally constant on the marked cover. The same derivative estimate
now costs $O(M^{s+1})$, again admissible for every fixed $s$. The
weighted factorial estimate in [the model](poisson-signs.md) is
uniform on compact sets of shapes. Hence with the cutoff the limiting
factorial test is
$$
 \left(\int\chi\,d\mu\right)
 \mathbb E[w((G_{ij})_{i<j})]\prod_i\int_0^\infty f_i(x)\,dx
$$
for independent standard normals $G_{ij}$. This comparison takes
place entirely inside the retained region.

For detail on selecting the first $r$, sum a nonnegative bounded
continuous overlap test times a nonnegative continuous time test over
ordered tuples $0<z_1<\cdots<z_r<R$, forbidding any additional point
below $z_r$. Bound the last indicator above and below by consecutive
Bonferroni truncations. The term with $j$ extra distinct labels uses
the preceding factorial limit at $s=r+j$, with overlap weight on the first
$r$ only and factor $(-1)^j/j!$. The time inequalities follow by
smooth product approximation on a bounded box, since all time
boundaries are Lebesgue-null and the unweighted limit controls the
approximation error. In the limit the extra labels give $z_r^j$.
Letting the truncations grow sums the series to $e^{-z_r}$, uniformly
for $z_r\le R$. This is precisely the joint arrival density on the
ordered simplex, times the independent normal expectation and shape
integral. Finally remove the shape cutoff for these bounded statistics
and let $R\to\infty$ using the Poisson count law. This proves the
proposition.

## 5. A family of four, by hand

Take $p=162007$ (trial division through $402$ suffices), $k=30$
and
$$
 J=\begin{pmatrix}3704&288\\288&5271\end{pmatrix}.
$$
The determinant is $19\,440\,840=4kp$, the content is one and
$5271<p/30$. A reference column is $q=(3,16)^t$, since
$3^2+5271$ and $16^2+3704$ are multiples of $120$ and
$3\cdot16\equiv288\bmod60$. Take the signs at $2,3,5$ in that order.
The multipliers modulo $60$ with positive first sign are precisely the
roots of $a^2\equiv1\bmod120$ reduced modulo $60$ with $a\equiv1\bmod4$.

| $a$ | Local signs | $aq\bmod60$ | $t=\min_{w\equiv aq\bmod60}J[w]$ | $h_X$ |
|---:|:---|:---|---:|---:|
| 41 | $(+,-,+)$ | $(3,56)$ | 110760 | 5431 |
| 1 | $(+,+,+)$ | $(3,16)$ | 1410360 | 5792 |
| 49 | $(+,+,-)$ | $(27,4)$ | 2846760 | 6191 |
| 29 | $(+,-,-)$ | $(27,44)$ | 3800760 | 6456 |

For each column try subtracting $0$ or $60$ from each entry. To
see why four trials suffice, write $(x,y)=w/60$ and complete the
square as $d(x+uy/d)^2+(e-u^2/d)y^2$. A minimizing lift has
$(e-u^2/d)y^2\le(d+e)/4$, hence $|y|\le\sqrt{2/3}$. Centering
$x+uy/d$ gives $|x|\le 1/2+|y|/2<1$. Finally
$3600h_X=4kp+t$. Thus the earliest two completions have signed
overlap $1/\sqrt3$ and delay ratio $1410360/110760$.

The [integer check](check_poisson_planes.py) enumerates primitive
vectors for this example and separately tests the congruences, orbit
sizes and distinct delays across 14 pairs $(k,p)$. From the repository
root run

```console
python -B -O paper/directional/pairs/check_poisson_planes.py
k=30, p=162007: direct primitive counts give 5431 5792 6191 6456
proper classes, completable proper classes, retained planes, delays: 147132 12901 1003 3452
```

The first two totals count orientations before the cutoff. The last
two count unoriented planes and their completions after the cutoff.
These finite checks concern the arithmetic inputs only.

## 6. Retaining small corrections on compact sets of shapes

The simultaneous transfer can resolve much smaller effects than an
$o(1)$ error. Fix a smooth nonnegative weight $\chi$ of compact
support on unoriented shapes, with positive Haar integral. Use
probabilities proportional to $\chi$ in both the arithmetic sample of
Section 1 and the marked Haar model of Section 2. We prove a comparison
for the **entire ordering** of the completions.

Name the sign classes relative to a uniformly chosen reference
completion, using a fixed ordering of the prime factors. Equivalently
average a test over all choices of reference. Any event independent of
a reference must be invariant under multiplying all sign vectors by
the same coordinatewise sign vector modulo overall sign. For instance, every relative overlap has this invariance. The
individual labels in a fixed coordinate system require the random
reference convention.

**Proposition.** Assume (U) in the range of the transfer proposition.
A test $\Psi$ of absolute value at most $B$ may depend arbitrarily on
the ordering of all labels and their comparisons with $\ell$ given
thresholds on the $Z$ axis. Thresholds may depend on $p,k$. For
$0<\epsilon<\epsilon_\chi$ the two weighted expectations differ by
at most
$$
 C_\chi B\left[
 (M^2+M\ell)(\epsilon+k^{-1/2})
       +M p^{-\delta}k^A\epsilon^{-d_0}\right]. \tag{3}
$$
The constant includes the fixed data in (U), independently of the
ordering test and the thresholds. If $B,1+\ell$ are bounded by fixed
powers of $M$, choose
$$
 \epsilon=k^{-\gamma},\qquad
 0<\gamma<\min\left(\tfrac12,
                   \frac{\delta/\eta-A}{d_0+1}\right).
$$
Since $M=k^{o(1)}$, the error is then $o(M^{-D})$ for **every**
fixed $D>0$. In particular this bounds the total variation distance
of the laws of the labelled ordering. The same conclusion holds for
any fixed factorial count of arrivals in specified intervals, with
arbitrary bounded weights on the sign tuples.

**Near ties in the model.** Work uniformly on a fixed compact
neighbourhood of the support of $\chi$. Use squared distances
$D_\sigma=Z_\sigma/(\pi M)$ and rescale the thresholds accordingly.
For each pair of distinct classes split the inputs of (2) by whether
the signs agree or disagree. Up to negating the second point, the
pair is
$$
 X+Y+T,\quad X-Y+T,
$$
where $X,Y$ are independent uniform points of exact orders $u,v$,
respectively. Here $u,v$ are products of disjoint nonempty groups of
the $n_i$, so $uv\ge k$, and we can take $3\le u\le v$ since $2T=0$.

Condition on $X,T$. In bounded fundamental regions only boundedly
many lattice translates $l_1,l_2$ can realize the two distances.
For each choice the difference of squared lengths is affine in $Y$
with gradient $2(2X+2T-l_1-l_2)$. Its length is at least
$2\rho$, where $\rho=\operatorname{dist}(2X,0\bmod\Lambda)>0$.
A tie to within $\epsilon$ therefore restricts $Y$ to a strip of
width $O(\epsilon/\rho)$. By enclosing each grid point in its cell
of diameter $O_\chi(1/v)$, the strip contains at most
$O_\chi(v^2\epsilon/\rho+v)$ points of the full $v$-torsion grid.
The number of points of exact order $v$ is
$J_2(v)=v^2\prod_{t\mid v,\ t\ {\rm prime}}(1-t^{-2})\gg v^2$.

The doubled point $2X$ is uniform of exact order $u'=u/\gcd(2,u)>1$.
Indeed doubling permutes each odd primary factor, and reduction of
primitive columns at a power of two gives equally many lifts per
primitive column at the next lower power, including reduction modulo
one. Thus $\Pr(\rho\le t)\ll_\chi t^2$ for $0<t\le1$. In the lattice
ball of radius $u't$ there are no nonzero points below the minimum
and $O_\chi((u't)^2)$ otherwise. In particular
$\mathbb E\rho^{-1}\ll_\chi1$. Since $v\ge\sqrt k$, the averaged pair
bound is $O_\chi(\epsilon+k^{-1/2})$.

For one threshold, a single label is uniform of exact order $N$ by
(2). Each possible lift in the bounded region lies in an annulus of
squared-radius width $2\epsilon$ on the exceptional event. Its area
is $O(\epsilon)$ and the boundary has bounded length, giving
$O_\chi(\epsilon+N^{-1})$ probability by the same grid argument.
The union $\mathcal B_\epsilon$ of all pair and threshold exceptions
therefore has model probability bounded by the first term in brackets
in (3) times a constant.

**Transferring the indicator.** At ties use a fixed ordering of
the relative labels, averaging over references as above. Real right translations
within $\epsilon$ of the identity change each $D_\sigma$ by
$O_\chi(\epsilon)$ on this neighbourhood. Indeed the same linear
distortion bounds all candidate lengths and the distances are bounded.
Convolve $1_{E_g}\chi\Psi$ on the right by a smooth nonnegative kernel
of mass one supported there in the real group. In exponential
coordinates rescale a fixed smooth bump and normalize, averaging under
conjugation by rotations. This preserves right rotation invariance,
and right derivatives of order $j$ of the convolution cost
$O_{\chi,j}(B\epsilon^{-j})$ by differentiating the kernel in $L^1$.
The finite level remains $4k$.

Off $\mathcal B_{C\epsilon}$ the comparisons are unchanged by the
convolution and only the cutoff varies, by $O_\chi(\epsilon)$. To
bound the exceptional probability on the arithmetic side, take a
second compact smooth shape cutoff $\chi_1$ equal to one on a
neighbourhood of the first support. The convolution of
$1_{E_g}\chi_1 1_{\mathcal B_{C'\epsilon}}$ dominates the indicator of
$E_g\cap\mathcal B_{C\epsilon}$ wherever the first convolution or its
original test can be nonzero, for a sufficiently large fixed $C'$.
This follows by the same distortion estimate, with a slightly larger
compact neighbourhood throughout. Haar integration of the majorant
preserves its mass. Apply (U) to both convolutions and to the
normalizing cutoff, multiplying by $c_g\le4M$. The cutoff mass tends
to $\int\chi\,d\mu>0$, and all these compact supports satisfy
$e<p/k$ eventually. The two exceptional probabilities and the
smooth comparison now give (3).

For conditioning on a compact shape region of positive measure with
piecewise smooth boundary the same comparison holds, with a constant
depending on the region. Use its indicator as the first cutoff and
add an $O(\epsilon)$-neighbourhood of the boundary to the exceptional
set. This neighbourhood has Haar mass $O(\epsilon)$ by local smooth
coordinates, and the larger neighbourhood in the majorant has the
same bound. For an arbitrary compact set a rate of boundary decay
cannot be inferred from compactness alone.
