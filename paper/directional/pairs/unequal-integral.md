# The high end of the unequal-minimum distribution

Use ordered pairs of distinct maximal-order types, with both signs
counted at a primitive norm. As in [the delay problem](unequal-delay.md),
write $d_X$ for the squared minimum of $X$ and $h_X$ for the first
norm where $X$ has a strict primitive excess over $Y$. Put

$$
 A=\frac4{\sqrt3},\qquad c_0=\frac4{\sqrt6},\qquad
 C=\sqrt{\frac{64}{13\sqrt3}},\qquad
 h_F=h(\mathbb Q(\sqrt{-p})).
$$

**Theorem.** For each fixed $c_0\le c<C$, as $p$ tends to infinity
through the primes,

$$
 \frac{\#\{(X,Y):d_Y<d_X,\ h_X>cp^{3/4}\}}
 {h_F p^{1/8}/\log p}
 =4\delta_p I(c)+o_c(1),                                      \tag{1}
$$

where

$$
 \delta_p=\begin{cases}
 1/2 & p\equiv1\bmod4,\\
 2 & p\equiv3\bmod8,\\
 1 & p\equiv7\bmod8 .
 \end{cases}
$$

The same numerator counts **unordered** pairs of unequal minima with
$\max(h_X,h_Y)>cp^{3/4}$. Indeed the direction of the smaller
minimum wins there, at a norm $O(p^{2/3})$.

Here is a three-dimensional integral for the positive function $I$.
Put $l(\alpha)=\sqrt{1-4/\alpha^2}$, $\beta=4/\alpha+\alpha t^2$
and $b_+=\max(b,0)$. Then

$$
 I(c)=\frac3{2\pi}\int_{3c^2/4}^A
 \int_{c/\alpha}^{4/(3c)}
 \int_{l(\alpha)}^{1-l(\alpha)}
 \left(1-\frac{\sqrt{\beta(cz-1)}}z\right)_+
 \,dt\,\frac{dz}{\sqrt z}\,d\alpha .                          \tag{2}
$$

The proof combines [the geometric upper argument](unequal-sharp.md),
[the prime-index construction](unequal-bdh.md) and
[CM equidistribution](hexagon.md). Two issues in passing from an
order of magnitude to (1) are the multiplicity of the marked planes
and the use of every parity of the marked vector. The limit is for a
fixed threshold. There is no uniform error claimed as $c$ varies.

## 1. Counting the shorter plane

Let $P'$ run over integral positive binary planes of determinant $4p$
admitting saturated completion in a Gross lattice. For an ordered basis
with Gram matrix $(\begin{smallmatrix}d&b\\b&e\end{smallmatrix})$,
the completion label $q$ modulo two is unique. Its two parities
are forced by $q_1^2\equiv-e,\ q_2^2\equiv-d\bmod4$, with
$q_1q_2\equiv b\bmod2$. In particular the polynomial content is
one or four. If both diagonal entries are even, each must be a
multiple of four and $b$ is even, with $b/2$ odd by the determinant.
This excludes content two. An odd prime cannot divide the content
since its square would divide $4p$.

The number of **proper** classes is

$$
 \frac{h(-16p)}2+[p\equiv3\bmod4]h(-p).
$$

Indeed the content-one classes are the negative sign component in
[the CM calculation, Section 1](hexagon.md#1-the-component-of-the-cm-packet).
Their odd values are $3\bmod4$, which suffices for completion by
placing an odd value first in the basis. For content four, dividing
the polynomial by four gives all primitive forms of discriminant
$-p$, and the zero label always works. The
[order formula (2.17)](https://arxiv.org/pdf/2002.03232#page=13)
gives $h(-16p)/h_F=2$ for $p\equiv1\bmod4$ and
$4(1-(-p/2)/2)$ otherwise, for $p>3$, with Kronecker symbol at two.
Thus the displayed number is $2\delta_p h_F$.

Fold reduced shapes to

$$
 \mathcal F^+=\{(u,v):0<u<1/2,\ v>0,\ u^2+v^2>1\},
 \qquad d\mu=\frac6\pi\frac{du\,dv}{v^2}.
$$

On compact shape regions, reduction is strict for large $p$ by
[the three product tests](fixed-planes.md#3-from-labels-to-pairs):
a reduced basis there has norms $O(\sqrt p)$. Each plane has only
the two scalar isometries, so each unoriented plane corresponds to
two proper classes. The number of unoriented planes in any such
region $U$ of boundary measure zero is

$$
 \delta_p h_F(\mu(U)+o(1)).                                 \tag{3}
$$

For content one this follows by folding the equidistribution of the
selected half proved in the CM calculation. For content four use
the same [torus theorem, Theorem 4.6](https://annals.math.princeton.edu/wp-content/uploads/annals-v173-n2-p05-p.pdf#page=19)
for the full packet of the maximal order, with no sign restriction.
Equivalently the fundamental discriminant case follows directly
from Duke's theorem. Multiplying the norm polynomial by four preserves
shape. On this compact part the vectors below $p$ span exactly the
plane in the completion $Y$. Distinct unoriented planes therefore
give distinct types.

For a reduced basis $w,y$ of $P'$ choose signs so $w$ is shortest
and $0<\langle w,y\rangle<\|w\|^2/2$. Then
$u=\langle w,y\rangle/\|w\|^2$ and $v=2\sqrt p/\|w\|^2$.
The basis is unique up to simultaneous negation. For each unoriented
vector $x$ which with $w$ is a basis, choose its sign so $x=y+nw$.
The two norms, in units of $\sqrt p$, are

$$
 \alpha=\frac{\|w\|^2}{\sqrt p}=\frac2v,\qquad
 \beta_n=\frac{\|x\|^2}{\sqrt p}
      =\frac4\alpha+\alpha(u+n)^2.
$$

In the range $\alpha>2$, $\beta_n<4$, only $n=0,-1$ can occur.
The two norms $\beta_0,\beta_{-1}$ are distinct. No parity condition
is imposed on this marking.

## 2. From a marked plane to a pair

In Sections 2 and 3 we first work with $c_0<c<C$.
By the [upper argument](unequal-sharp.md), each pair counted in (1)
has a transferred plane $P$ saturated in $X$. Its saturation $P'$
in $Y$ has determinant $4p$, and $r=[P':P]$ is a prime with
$r\asymp_c p^{1/8}$. Write $e=d_Y=\alpha\sqrt p$ and $d=d_X=\beta\sqrt p$.
Here $\alpha>2$, $\beta<4$, and the vectors $w,x$ of these norms in
$Y$ are in $P'$. They give a basis because $ed<16p$. In particular
the short vector $x$ transferred from $X$ specifies a marking in
Section 1. We have

$$
 P=\mathbb Z x+\mathbb Z r w,\quad
 k=r^2,\quad \sigma=\frac r{p^{1/8}},\quad z=\sigma^2,\quad
 z^2\le\beta/3.
$$

Indeed the sublattice containing $x$ of index $r$ is unique.
Set $b=\langle x,w\rangle$. By the
[completion equations (4)–(5)](fixed-planes.md#1-completion-labels),
$P$ requires a label $(a,W)$ modulo $2k$ satisfying

$$
 W^2\equiv-d,\quad a^2\equiv-ke\pmod{4k},
 \qquad aW\equiv rb\pmod{2k}.                               \tag{4}
$$

As $r\mid a$, we must have $r\nmid W$ by the unit condition, hence
$r\nmid d$. A label exists precisely when there is a root
$0<W<k$, $r\nmid W$, of the first congruence. Indeed the roots
modulo $r^2$ come in one pair of opposite residues and the parity
of $W$ is fixed. The sign of the quotient generator thus chooses
exactly one $W$ in this interval. Solve for $a$ modulo $k$ by
$a\equiv rb/W$, and prescribe $a\equiv e\bmod2$. Then $r\mid a$,
$a^2\equiv-ke\bmod4$ since $e\equiv0,3\bmod4$ and $k\equiv1\bmod4$, and the product
congruence at two follows from $de-b^2=4p$. This proves (4) for
every possible parity, **including $4\mid d$, $e\equiv3\bmod4$ in
content one**. It also proves uniqueness of the completion up to
isometry. Put $\lambda=W/k$.

The least squared norm $L$ outside $P$ in $X$ and the centered second
norm $g$ in $P$ satisfy

$$
 \frac{L}{p^{3/4}}=\frac1z+\frac{z\lambda^2}{\beta}+O_c(p^{-1/4}),
 \qquad
 \frac{g}{p^{3/4}}=\frac{4z}{\beta}+O_c(p^{-1/4}).              \tag{5}
$$

This follows by [centering the lift](unequal-bdh.md#1-the-two-lattices)
in the basis $x,rw$. Its last coordinate can be taken to be one,
since $4/z$ exceeds $1/z+z/\beta$ in this range. The first-coordinate
rounding costs at most $d/4$ in each formula.

For the converse consider the open conditions

$$
 \alpha z>c,\qquad z^2<\beta/3,\qquad
 1/z+z\lambda^2/\beta>c .                                    \tag{6}
$$

We always take $\sigma>0,\ 0<\lambda<1$. Since $\beta>\alpha$ and
$\alpha\le A$, we have

$$
 c/A< z<4/(3c),\qquad
 \alpha>3c^2/4>2,\qquad
 \beta<\frac{z^2}{cz-1}\le\frac{c^2}{A(c^2-A)}<3.3.
$$

Here $cz>c_0^2/A>1$ and $z^2/(cz-1)$ decreases for $1<cz<2$.
Also $4z/\beta<64/(9c^3)<c$ with a fixed margin. Thus the
construction from (4) and (6) has $d<g<cp^{3/4}<\min(ke,L)$
for large $p$, by (5) and the exact lower bound on $L$ before
rounding upwards. The two types have minima $d,e$ and are distinct.

In fact $h_X=\min(ke,L)$ here. For a primitive vector of $P$ with
coordinates $(a',b')$ its image $(a',rb')$ can lose primitivity
only if $r\mid a'$, forcing norm at least $ke$. The vector $rw$
attains this loss. It has no primitive replacement in $Y$ at the
same norm, since there is at most one sign pair there below $p$,
even among all representations. If $L<ke$, a vector realizing $L$
completes the basis of norms $d,g$. The latter two norms already
occur in $Y$, so representation of $L$ would contradict
[three-norm rigidity](../limits/README.md#1-matrices-short-norms-and-a-common-plane).
All these norms are below $p$ for large $p$.

Different successes give different ordered pairs. The type $Y$
recovers $P'$ and the value $d_X$ recovers its marked line by
uniqueness below $p$. In $X$ the vectors of norms at most $g$
generate $P$, with $g$ its second squared minimum, so its determinant
recovers $r$. Conversely $P',n,r$ determine the type $X$ and the
root $W$ by (4).

Every actual success satisfies (6) with $c$ replaced by $c-\varepsilon$
for any fixed $0<\varepsilon<c-c_0$ and sufficiently large $p$.
Indeed the upper argument gives $h_X\le ke$ and $h_X\le L$, with
(5) and $3z^2\le\beta$. Even in the closed last inequality equality
is excluded by $\beta>\alpha>2$ and $z<4/(3(c-\varepsilon))$.
These implications suffice to pass from the count of (6) to (1).

## 3. The root and prime measures

Fix a marking index $n=0,-1$, a box in a compact part of the folded
shape domain with boundary of measure zero, a bounded interval
$J\subset(0,\infty)$ bounded away from zero for $\sigma$ and an
interval $I\subset(0,1)$ for $\lambda$. We allow box faces on the
boundary of the reduced domain. Write $d=4a+i$ and split the planes
according to $i=0,3$. For each fixed $i$ let $b_a$ count the planes
in the box with this marked norm. Uniformly,

$$
 \sum_a b_a\ll h_F,\qquad
 \max_a b_a\le p^{o(1)},\qquad
 \sum_a b_a^2\le p^{1/2+o(1)} .
$$

Indeed $d\asymp\sqrt p$, and $b=\langle x,w\rangle=O(\sqrt p)$
satisfies $b^2\equiv-4p\bmod d$. For odd $d$ the number of roots
modulo $d$ is at most $2^{\omega(d)}$. For $4\mid d$, take
$(b/2)^2\equiv-p\bmod d/4$, with at most $4\cdot2^{\omega(d)}$
roots, by the unit root counts at prime powers. The possible
$b$ determine $e$ and the plane. We use $h_F=p^{1/2+o(1)}$
from the [class number estimates](typical-pairs.md).

Let $r$ vary over primes with $r/p^{1/8}\in J$. The fraction of
classes $a\bmod r^2$ giving a permitted $W$ with $W/r^2\in I$ is

$$
 |I|/2+O(1/r).
$$

Indeed each $W$ of the required parity in this interval prime to $r$
gives one distinct class by (4). Two unit roots modulo $r^2$ of the
same square are equal up to sign, and $W$ and $r^2-W$ have opposite
parity. The same main term for both $i$ is crucial here.

For clarity, expand this indicator in additive characters modulo $r^2$.
Its squared Fourier coefficients sum to at most one with the normalized
transform. The nonconstant frequencies $j/r^2$ from all these primes
are distinct on the circle and separated by $\gg_J p^{-1/2}$.
The [additive large sieve, Montgomery and Vaughan, Theorem 1](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=1)
and Cauchy–Schwarz, as in [the construction](unequal-bdh.md),
bound the sum of all nonconstant terms by

$$
 \ll_J (p^{1/8})^{1/2}\left(\sqrt p\sum_a b_a^2\right)^{1/2}
 \le p^{9/16+o(1)}=o(h_F p^{1/8}/\log p).
$$

Now sum the constant terms over the two parities **before** applying
(3). The prime number theorem contributes
$(8|J|+o(1))p^{1/8}/\log p$. Thus after normalization as in (1),
the limiting box count for each marking is

$$
 4\delta_p\,\mu(\text{box})\,|J|\,|I|+o(1).
$$

Since the restrictions (6) are compactly supported up to their faces
and their boundaries have product measure zero, approximation by
fixed boxes gives the desired integral. In particular, for each
fixed congruence class modulo eight we obtain the same function

$$
 I(c)=\int_{\mathcal F^+}
 \sum_{n=0,-1}\int_0^\infty\int_0^1
 \mathbf1_{\{\alpha z>c,\ z^2<\beta_n/3,\
 1/z+z\lambda^2/\beta_n>c\}}
 \,d\lambda\,d\sigma\,d\mu(u,v),\qquad z=\sigma^2.             \tag{7}
$$

The boundary argument gives continuity in $c$ as well, so the
squeeze in Section 2 proves (1). The integral is positive for
$c<C$ in our range. At the hexagonal corner take
$\alpha=\beta_n=A,\ z=(A-A^{-1})^{-1/2},\ \lambda=1$.
The first and third expressions are $C$, and the middle inequality
is strict. Perturb into the interior to get positive measure.

Finally (6) already implies $\alpha>3c^2/4$, $c/\alpha<z<4/(3c)$.
In this shorter range the inequality $z^2<\beta_n/3$ holds
automatically since $\beta_n>\alpha>2$. Change variables from $v$
to $\alpha$, so $d\mu=3\,du\,d\alpha/\pi$ in absolute value.
The two choices $t=u,1-u$ join the intervals into
$l(\alpha)<t<1-l(\alpha)$. Integrating out $\lambda$ gives the
positive part in (2), and $d\sigma=dz/(2\sqrt z)$ completes the proof.

## 4. The transition point itself

At $c=c_0$, the [transition argument, Section 3](unequal-transition.md#3-the-two-sides-of-the-threshold)
shows that pairs with $h_X\le g$, and the remaining pairs with
composite $r$, contribute only $p^{1/2+o(1)}$ in total. This is
$o(h_F p^{1/8}/\log p)$. For all other pairs the same argument gives
$j=1$ (the determinant of the saturated plane in $Y$ is $4p$),
$\alpha\ge2-o(1)$, $\beta<3.3$, $0.7<z<0.82$ and $3z^2\le\beta$.
The two marked vectors still form a basis, and $n=0,-1$ still
exhaust the possibilities since $4/\alpha+\alpha\ge4$.

These parameters remain in a fixed compact region up to the faces
of the reduced domain. By (5), $h_X\le ke$ and $h_X\le L$, every
limit of them satisfies the weak inequalities in (6) at $c=c_0$.
For the upper bound apply the box limit in Section 3 to this closed
set with arbitrarily small fixed neighborhoods, shrinking them after
the prime limit. Replacing the weak inequalities by strict ones
changes no mass. For the lower bound use (1) at any fixed $c>c_0$
and decrease $c$ to $c_0$. The regions in (7) increase to the strict
region at $c_0$, giving the same integral by monotone convergence.
Finally (2) still follows from (7), since the strict inequalities
imply $\alpha>3c_0^2/4=2$ and $z<4/(3c_0)=\sqrt{2/3}$.
