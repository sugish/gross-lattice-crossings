# Exact delay ratios in a fixed layer of Gross lattice pairs

The two delays from $p/10$ can have ratio **81** or **49/9** with
positive limiting probability. The limit is taken among pairs with a
common short plane of determinant $40p$. Merely requiring agreement
below $p/10$ would also include the layer with determinant $24p$.

## Statement

For a prime $p$, take two distinct maximal-order types in the definite
rational quaternion algebra ramified at $p$ and infinity. In their
Gross lattices $X,Y$, let $h_X$ be the first squared norm at which $X$
has more primitive vectors than $Y$, counting both signs. Define $h_Y$
by exchanging the types.

Fix $k=2\ell$ with $\ell$ an odd prime. Sample uniformly among
**unordered pairs** with a common saturated plane of determinant
$4kp$ and second squared minimum $e<p/k$. Put

$$
 R_{p,k}=\frac{\max(kh_X-p,kh_Y-p)}{\min(kh_X-p,kh_Y-p)}.
$$

**Theorem.** As $p$ tends to infinity through the primes, this ratio has
a limiting distribution on $[1,(2\ell-1)^2]$. Its only atoms are

$$
 r_t=\left(\frac{2\ell-t}{t}\right)^2,\qquad
 w_t=\lim_{p\to\infty}\Pr(R_{p,k}=r_t)
 =\frac{4}{\pi(\ell^2-1)}
    \arcsin\sqrt{\frac{\ell}{2\ell-t}},
 \quad 1\le t<\ell,\quad t\ \text{odd}.
 \tag{1}
$$

The rest of the law is absolutely continuous. For every fixed real
number outside this list the probability of exact equality tends
to zero. These conclusions also hold on the layer defined solely by
$p/k<\min(h_X,h_Y)\le p/(k-1)$.

| $k$ | Exact ratio | Limiting probability |
|---:|---:|---:|
| 6 | $25$ | $\arcsin\sqrt{3/5}/(2\pi)=0.14102355\ldots$ |
| 10 | $81$ | $\arcsin\sqrt{5/9}/(6\pi)=0.04462007\ldots$ |
| 10 | $49/9$ | $\arcsin\sqrt{5/7}/(6\pi)=0.05341524\ldots$ |

For example, at $p=65537$, the entries $(d,u,e)$ of the symmetric
plane matrix $(\begin{smallmatrix}d&u\\u&e\end{smallmatrix})$ can
be $(520,140,5079)$ or $(471,109,5591)$. The former gives first
excesses $6555,6659$ with delays $13,1053$ after multiplication by
ten. The latter gives $6695,7323$ with delays $1413,7693$. Thus the
two ratios already occur at the same prime.

The proof uses a fixed finite cover of the modular surface. At
$\ell=3$ the cyclic subgroup of the plane suffices to determine its
two completion labels up to sign. At $\ell=5$ there are four sign
classes of generators, only two of which give completions. Section 2
retains the extra information using a square root of a determinant.

## 1. Plane classes and the two delays

We give the transfer for any fixed $k$ with $\omega(k)\ge2$, where
$\omega$ counts distinct prime factors. Assume $p\nmid 2k$. Write
$J=(\begin{smallmatrix}d&u\\u&e\end{smallmatrix})$ and
$g=\gcd(d,2u,e)$. By [the completion calculation](fixed-planes.md#1-completion-labels)
the only possibilities for a completable plane are below. Each row
is treated separately, along the primes for which it applies.
Here $H=J/g$ is the Gram matrix of a primitive binary quadratic
polynomial, $\Delta$ its discriminant, $N$ the order of the marking
and $L$ the modulus for its square.

| Content $g$ | Availability | $\Delta$ | $N$ | $L$ |
|---:|:---|---:|---:|---:|
| 1 | always | $-16kp$ | $2k$ | $4k$ |
| 4 | $k$ odd and $kp\equiv3\bmod4$ | $-kp$ | $k$ | $k$ |

Use the group
$$
 U=\{a\in(\mathbb Z/N)^\times:a^2\equiv1\bmod L\}.
$$
When $L=2N$, $N$ is even and the square is independent of the lift.
In both cases $|U|=2^{\omega(k)}$. In the notation of (4) of
[the plane count](fixed-planes.md), write its column as $\sqrt g\,q$
modulo $2k$, so $q$ is taken modulo $N$. The completion condition is
$$
 (\operatorname{adj}H+qq^t)_{ii}=0\bmod L,\qquad
 (\operatorname{adj}H+qq^t)_{12}=0\bmod N.
 \tag{2}
$$
For $g=4$ all denominators in $H$ are units modulo $N$. The condition
is invariant under positive integral basis changes of determinant
one, with $q$ transformed by the inverse change. In the first row the
extra factor two on diagonal entries is preserved because each cross
term in a diagonal entry is doubled. In either row, after taking a
unit leading coefficient, the second coordinate of $q$ is a unit
and determines the first by the off-diagonal equation. Thus all the
solutions form one free $U$-orbit of points of order $N$ whenever
they exist. Up to sign these give $m=|U|/2$ labels.

In a reduced plane with $e<p/k$, the completion corresponding to $q$
has squared norm
$$
 J[v-zq/N]+\frac pk z^2,\qquad (v,z)\in\mathbb Z^2\times\mathbb Z,
 \qquad J[w]=w^tJw.
$$
The [outside-minimum lemma](many-completions.md#a-first-excess-determined-by-the-lattice-alone)
shows that this lattice first beats any different completion at its
minimum outside the plane, of height $|z|=1$. Consequently
$$
 h_q-\frac pk=\frac{1}{N^2}\min_{w\equiv q\bmod N}J[w]>0 .
 \tag{3}
$$
In particular the ratio depends only on the scale-free marked plane.
The first two plane minima are recovered below $p/k$, and strict
reduction gives only the two automorphisms $\pm I$, as proved in
[the passage from labels to pairs](fixed-planes.md#3-from-labels-to-pairs).
Every unoriented plane accounts for $\binom m2$ different pairs and
each pair occurs once. Both orientations yield the same statistics.

Among *all* proper primitive classes of discriminant $\Delta$, the
fraction with (2) solvable is exactly $1/c_g$, with
$c_1=2^{\omega(k)+1}$ and $c_4=2^{\omega(k)}$, by
[the unit square-class count](fixed-planes.md#2-counting-proper-classes).
Only $O_k(1)$ classes are lost by imposing $e<p/k$. Indeed
$2|u|\le d\le e$ implies $e\le4kp/d+d/4$ and $d\ll_k\sqrt p$,
so $e\ge p/k$ forces bounded $d$, hence boundedly many $(d,u)$.
In both rows $h(\Delta)\to\infty$ by the imaginary quadratic class
number bound and the order formula, since $k$ is fixed, the
conductor is bounded and $p$ divides the fundamental discriminant.
Each unoriented retained class gives two proper classes.
For $k=2\ell$, only the first row occurs and $m=2$, so the number of
pairs is $h(-16kp)/16+O_k(1)$. The [fixed-cutoff argument](fixed-planes.md#5-fixed-cutoffs)
also shows that the symmetric difference with the layer specified by
the two consecutive cutoffs in the theorem has size $O_k(1)$.
For this comparison first discard $d\le1000k^4$, which costs
$O_k(1)$ pairs by the same fixed-cutoff argument. For the remaining
classes, $e<p/(10k^2)$ once $p$ is sufficiently large. Each first
excess then differs from $p/k$ by at most $(d+e)/4<p/(20k^2)$.
In particular the layer with index $k$ lies below the upper cutoff
while the layers with indices smaller than $k$ lie above it.

## 2. A projectively well-defined marking

Let $G=\mathrm{PGL}_2$ and $[G]=G(\mathbb Q)\backslash G(\mathbb A)$.
Choose matrix representatives $(A_\infty,A_f)$ for an adelic frame.
Let $\gamma$ be a rational basis matrix of the lattice
$\mathbb Q^2\cap A_f\widehat{\mathbb Z}^2$ with determinant sign
matching $A_\infty$. Set
$$
 B=\gamma^{-1}A_f\in\mathrm{GL}_2(\widehat{\mathbb Z}),\qquad
 F=\gamma^{-1}A_\infty\in\mathrm{PGL}_2(\mathbb R)^+ .
$$
Use the following fixed column, reduced modulo $N$,
$$
 v_1=(0,1)^t,\qquad v_4=(-1/2,1)^t.
$$
Restrict to the clopen set $E_g$ where
$-(\det B)^{-1}$ is a unit square modulo $L$. There choose a root $b$
and mark the frame $F$ by the orbit
$$
 b^2\equiv-(\det B)^{-1}\pmod L,\qquad [q]=U b B v_g \pmod N.
 \tag{4}
$$

Here are the checks making (4) a map on $[G]$.

* The ambiguity in $b$ acts through $U$.
* A basis change $\gamma\mapsto\gamma V$ for $V\in\mathrm{SL}_2(\mathbb Z)$
  takes $(F,[q])$ to $(V^{-1}F,V^{-1}[q])$. A common left rational
  multiplier of the frames can be absorbed into $\gamma$.
* A finite central idele is a positive rational number times a
  profinite unit $s$, by matching its valuations. The rational factor
  rescales the lattice and its basis. The unit changes $B$ to $sB$,
  so the root can be changed to $b/s$. The mark is unchanged.
  A real scalar has no effect in the projective frame.

The map is continuous. Locally the finite lattice and determinant
sign are constant, and the finite data use only a fixed modulus.
It intertwines right $\mathrm{PSL}_2(\mathbb R)$ actions, since the
mark is unchanged by the real action. Its target is the quotient of
pairs $(F,[q])$ by the basis changes just described, with $q$ of order
$N$. This is a single homogeneous real frame space. Indeed
$\mathrm{SL}_2(\mathbb Z)$ is transitive on order-$N$ columns by
completion and lifting modulo $N$ (elementary matrices over each
prime power and the Chinese remainder theorem). Thus the space is
a quotient of $\mathrm{PSL}_2(\mathbb R)$ by a finite-index subgroup
of the modular group. Its unique invariant probability projects,
after forgetting rotations, to the usual random planar shape with
a uniformly chosen order-$N$ point modulo $U$. Equivalently choose
the full order-$N$ point uniformly and then forget its choice in
the orbit. All orbits have the same size.

## 3. Checking the orbit against the arithmetic labels

Take the quadratic order $\mathcal O$ of discriminant $\Delta$ in
$K=\mathbb Q(\sqrt{-kp})$. In the basis $(1,\alpha)$ choose
$\alpha=\sqrt{-4kp}$ for $g=1$ and
$\alpha=(1+\sqrt{-kp})/2$ for $g=4$, with positive imaginary part.
The norm matrices $H_0$ in the two cases are
$$
 \begin{pmatrix}1&0\\0&4kp\end{pmatrix},
 \qquad
 \begin{pmatrix}1&1/2\\1/2&(1+kp)/4\end{pmatrix}.
$$
In either row $\operatorname{adj} H_0\equiv v_gv_g^t\bmod L$.

Embed $T=(\operatorname{Res}_{K/\mathbb Q}\mathbf G_m)/\mathbf G_m$
in $G$ by multiplication. Take the Haar probability $\nu_p$ of
$T(\mathbb Q)\backslash T(\mathbb A)g_0$ with $(g_0)_f=1$ and
$(g_0)_\infty^{-1}$ having columns the real coordinates of $1,\alpha$
in the complex plane. In particular $H_0=(g_0)_\infty^{-t}(g_0)_\infty^{-1}$.
For a finite idele $t_f$ in the quadratic field take the invertible
ideal $I=K\cap t_f\widehat{\mathcal O}$, scaling to be integral,
and let $\gamma$ be a positive basis matrix with determinant
$m_I=[\mathcal O:I]$. The usual proper form of $I$ has matrix
$H_I=m_I^{-1}\gamma^t H_0\gamma$.
Finite ideles modulo $K^\times\widehat{\mathcal O}^{\times}$ give
precisely the invertible ideal classes, since these ideals are locally
principal. Rational ideles give only principal ideals. The proper
form correspondence therefore gives all $h(\Delta)$ proper classes
with equal weight. Here is a verification in both rows. Locally $H_I$ is equivalent
to a unit multiple of $H_0$, since its local ideal generator has
norm $m_I$ times a local unit. Hence it is integral as a polynomial
and primitive. Its discriminant is $\Delta$ by $\det\gamma=m_I$.
Conversely, given a primitive form $[A,B',C]$ of this discriminant,
put $\beta=(B'+\sqrt\Delta)/2$. Since $\mathcal O=\mathbb Z[\beta]$
and $\beta^2=B'\beta-AC$, the lattice $I=(A,\beta)$ is an ideal
of index $A$. It is invertible since $I\bar I/A$ is integral and
contains $A,B',C$. Its normalized norm in the displayed basis is
the given form. Finally, a direct similarity between two such ideal
lattices is multiplication by a complex scalar, necessarily in $K$
by evaluating at one nonzero ideal element. This proves the bijection.

On this orbit use $B=\gamma^{-1}t_f$. Multiplication has determinant
equal to the field norm, so
$$
 B^t H_I B=(\det B)H_0,\qquad
 \operatorname{adj}H_I\equiv(\det B)^{-1}
    (Bv_g)(Bv_g)^t \pmod L.
 \tag{5}
$$
This is an identity at the primes dividing $L$, where every entry
is integral. In particular (4) gives solutions of (2). Conversely,
if (2) has a solution, at each prime dividing $L$ use a coordinate
of $Bv_g$ which is a local unit. Its diagonal congruence gives a
square root of $-(\det B)^{-1}$ to the full local precision of $L$.
The Chinese remainder theorem gives membership in $E_g$. All labels
belong to the one orbit (4), by Section 1. Thus both the restriction
and the mark are constant over every ideal-class fibre, up to a
change of basis. At infinity multiplication acts by a similarity in
the complex plane, so $(F^{-1})^t F^{-1}$ is proportional to $H_I$
after choosing a real matrix lift. Hence $\nu_p(E_g)=1/c_g$ and the
marked shapes under $c_g 1_{E_g}\nu_p$ are exactly the proper
completable classes, including those later discarded at the cusp.

## 4. Limit and exact equalities

Apply [Einsiedler, Lindenstrauss, Michel and Venkatesh,
Sections 4.1–4.2 and Theorem 4.6](https://annals.math.princeton.edu/wp-content/uploads/annals-v173-n2-p05-p.pdf#page=19)
to the split quaternion algebra $M_2(\mathbb Q)$. The embedded
imaginary quadratic torus is maximal and anisotropic over $\mathbb Q$.
For clarity the trace-zero generator of its Lie algebra may be taken as
$$
 X=\begin{pmatrix}0&-4kp\\1&0\end{pmatrix}
 \quad\text{or}\quad
 X=\begin{pmatrix}-1&-(kp+1)/2\\2&1\end{pmatrix}
$$
in the two rows. Each is primitive integral. With $X^2=-D_0 I_2$,
$D_0=4kp$ or $kp$, the tensor in their equation (12) is
$X^{\otimes 2}/(-8D_0)$ for the Killing form $4\operatorname{tr}(XY)$.
Its finite norm product is $8D_0$ using the trace-zero integral
lattice. At infinity $(g_0)_\infty^{-1}X(g_0)_\infty$ is $\sqrt{D_0}$
times the quarter-turn, so the real tensor is fixed. In particular
the discriminant tends to infinity.

Every subsequence has a further vaguely convergent subsequence.
By that theorem the limit has mass one and is invariant under the
image of $\mathrm{SL}_2(\mathbb A)$. Full mass upgrades this to
weak convergence of probabilities. Restriction to $E_g$ and
renormalization preserve convergence, since $E_g$ is fixed and
clopen. The resulting limit is still invariant under right
$\mathrm{PSL}_2(\mathbb R)$. By Section 2 the projection has a
unique possible limit, the invariant probability of the marked
frame space. This proves convergence of the whole sequence for each
available row. Removing the $O_k(1)$ classes of Section 1 has no effect.

For a uniform pair in a plane choose a uniform first sign class of
labels, then a uniform different second one. This forgets to the
desired unordered law. Equivalently the second label is $a q$ for
uniform $a\in(U/\{\pm1\})\setminus\{1\}$ independent of the first.
For each such $a$ average the test over the choices of the first
label in its $U$-orbit. The result descends to the space in Section 2.
Consequently in each row the limiting law is the equal mixture of
the [marked-plane ratio laws](marked-atoms.md) at modulus $N$ for
these multipliers. This also determines every exact hit. Indeed on
the full marked cover each level set of the ratio has null boundary
by the marked-plane argument. Averaging its indicator over the finite
orbit leaves discontinuities only in the images of finitely many
such boundaries, still null on the quotient. This proves convergence
of probabilities for exact equality, which need not follow from
weak convergence on the ratio axis alone.

If both contents occur, the two row laws may differ. One may combine
the two approximations with the actual class-number weights of
[the fixed-layer count](fixed-planes.md#results) at each $p$. No
convergence of those weights is needed or asserted.

The marking is fixed in this argument. It uses no estimate for a
level growing with $p$ or for packets of unbounded torsion. Compare
[Khayutin, Theorem 1.2](https://arxiv.org/pdf/1807.08817#page=2)
and the discussion of the principal-genus estimate in
[Di, Wang and Yang, Section 1 and Appendix A](https://arxiv.org/pdf/2612.11052#page=2).
The calculation (4)–(5) uses only the single torus on $[G]$.

## 5. Computing the masses for $k=2\ell$

Now $N=4\ell$ and $U=\{\pm1,\pm a\}$ with $a=2\ell-1$.
For example $a^2-1=4\ell(\ell-1)$ is divisible by $8\ell$.
Multiplication by $a$ exchanges the two sign classes and bounds
the ratio by $a^2$ in either direction. The centered positive unit
residues below $2\ell$ split into pairs $t,2\ell-t$ with $t$ odd,
$1\le t<\ell$, because $at\equiv 2\ell-t\bmod 4\ell$.

In the [area formula for the marked plane](marked-atoms.md), the
area per centered residue is evaluated at the larger coefficient
divided by the modulus. Here
$$
 r=(2\ell-t)/(4\ell)>1/4,\qquad
 A(r)=4\arcsin\sqrt{1/(4r)},\qquad
 V_N=\pi J_2(N)/6=2\pi(\ell^2-1),
$$
where $J_2(N)=N^2\prod_{s\mid N,\ s\ \mathrm{prime}}(1-s^{-2})$.
Both centered residues give the same folded ratio. Its mass is
$2A(r)/V_N$, yielding (1). The ratios are strictly decreasing in
$t$. Absolute continuity away from this list follows from the
same marked-plane theorem. This finishes the proof.

## 6. What remains when the number of atoms grows?

Take the prime limit **first**, then let $\ell$ grow through odd
primes. Write $\sigma_\ell=\sum_t w_t\delta_{r_t}$ for the atomic
part of the first limit. Then
$$
 \|\sigma_\ell\|=
 \frac{2}{\pi\ell}-\frac1{\ell^2}+O(\ell^{-5/2}),\qquad
 \int R\,d\sigma_\ell(R)\ \longrightarrow\ \frac{\pi^2}{2}.
 \tag{6}
$$
Thus atoms of vanishing total mass make a nonvanishing contribution
to the first moment. This statement concerns their contribution
alone.

Indeed $f(x)=\arcsin(1/\sqrt{2-x})=\pi/2-\arctan\sqrt{1-x}$
has integral one on $[0,1]$, by integrating
$2u\arctan u$ for $u=\sqrt{1-x}$. The arguments $t/\ell$ of $f$
are midpoints of intervals of width $2/\ell$ covering
$[0,1-1/\ell]$. Since $f'(x)=1/(2(2-x)\sqrt{1-x})$ is increasing,
the error of the midpoint integral is at most the squared width
times the variation of $f'$ there, hence $O(\ell^{-3/2})$. The
omitted interval contributes $\pi/(2\ell)+O(\ell^{-3/2})$.
Multiplying the resulting sum by the factor in (1) proves the
first assertion. The atomic law conditional on an atom therefore
tends to the law of $((2-X)/X)^2$ for $X$ of density $f$ on
$(0,1)$. The endpoint zero can be omitted by first restricting
to $X\ge\epsilon$ and then letting $\epsilon\downarrow0$.

For any fixed $s>1/2$, dominated convergence applied to the sum
over positive odd $t$ gives
$$
 \ell^{2-2s}\int R^s\,d\sigma_\ell(R)
 \ \longrightarrow\
 2^{2s}\sum_{t\ \mathrm{odd},\ t\ge1} t^{-2s}
 =(2^{2s}-1)\zeta(2s).
$$
The bound is a constant times $t^{-2s}$ and $f(0)=\pi/4$.
Taking $s=1$ gives the second assertion of (6).

There is also a description of the whole weak limit. On a Haar
random unimodular planar lattice $\Lambda$, take a uniform point
$Z$ on $\mathbb R^2/\Lambda$ and an independent uniform nonzero
point $T$ of order two on the same torus, conditionally on $\Lambda$.
Compare the squared distances to zero of $Z$ and $Z+T$ by the
larger-to-smaller ratio. This is the second limit and it has no
atoms. In fact, for an order-$4\ell$ point $Z_\ell$, the other
point is $(2\ell-1)Z_\ell=T_\ell-Z_\ell$ with $T_\ell=2\ell Z_\ell$.
Signs do not affect distances. In a lattice basis the numerator
of $Z_\ell$ is uniform modulo $4\ell$ subject to nonzero reductions
modulo $2$ and $\ell$. Its parity is uniform among the three
nonzero choices. For each such parity the grid tends to torus Haar
measure, since the omitted zero reduction modulo $\ell$ costs
a proportion $1/\ell^2$. This proves the claimed limit for fixed
shape and hence by bounded convergence over shapes. The exceptional
zero distances form a null set. Away from the null boundaries of
nearest-vector cells, the two squared distances are locally
$|z|^2,|z+w|^2$ with $w\ne0$. Each fixed ratio gives at most two
nontrivial quadratic or linear equations there. Thus no level set
has positive area.
