# Shrinking neighborhoods in the selected component

The discriminant $-16p$ of the primitive planes is never fundamental.
Here we justify the **asymptotic**, including the component selection,
at the scale of [the power saving, §1](unequal-rate.md#1-small-neighborhoods-of-the-hexagonal-lattice).
The order-of-magnitude bound there already has an independent proof.

Let $p>3$ be prime, $D=-16p$, $h=h(D)$, and let $\nu^-$ be uniform
on the proper classes of primitive positive forms of discriminant $D$
whose odd values are three modulo four. This is the negative half of
[the CM packet](hexagon.md#1-the-component-of-the-cm-packet).
For the same smooth tests $F=F_\eta$ and hyperbolic probability $\mu$ as
in that power saving, we have

$$
 |\nu^-(F)-\mu(F)|\ll_\epsilon p^\epsilon
 \left(p^{-1/16}\eta^{-7/4}+p^{-1/8}\eta^{-2}\right).
 \tag{1}
$$

In particular this is $o(\eta^2)$ for $p^{-\delta}\le\eta\le1$
with any fixed $0<\delta<1/60$. The estimate also holds for the positive
half. We count on the modular surface, so a neighborhood meeting an
elliptic point is measured with its quotient area.

## 1. The prime two when $p\equiv3\bmod4$

Now $K=\mathbb Q(\sqrt{-p})$ has discriminant $-p$. Write $S_f$ for the
**sum** over proper classes of the order $\mathcal O_f$ of conductor
$f$ in $K$, applied to a test on shapes. Let $T$ sum over all three
index-two sublattices and put $\xi=\chi_{-p}(2)$. Then

$$
 S_1(TF)=S_2(F)+(1+\xi)S_1(F),\qquad
 S_2(TF)=S_4(F)+(2-\xi)S_1(F).
 \tag{2}
$$

Indeed the maximal local order at two has $1+\xi$ ideal lines modulo
two. Each of these neighbors acts by an ideal class permutation.
Each remaining line contains a local unit and leads to conductor two.
At conductor $2^j$, $j\ge1$, take the local basis $1,2^j\omega$ with
$\mathbb Z_2[\omega]$ maximal. The line of the second vector gives
twice the order of conductor $2^{j-1}$, and the other two lines give
local unit multiples of the order of conductor $2^{j+1}$. To see the
latter, divide by a unit generator of the line. The resulting local
lattice contains $1$ and has index two in the original order.
Each descending edge has a unique ascending reverse edge, since for
a sublattice $J\subset I$ of index two one takes $2I\subset J$.
Multiplicity is literal here since only $\pm1$ are units.
This proves (2). Applying it also to the constant test and using
$\mu(TF)=3\mu(F)$, the full probability $S_4/h$ satisfies (1) by the
fundamental estimate on $F,TF,T^2F$.

Let $\chi$ be the sign of the odd represented values modulo four.
Write $W$ for the sum on $\mathcal O_4$ weighted by $\chi$, so
$\nu^-=(S_4-W)/h$ and $W(1)=0$. It remains to bound $W(F)/h$.
Here the two relevant fundamental discriminants share a prime,

$$
 d_1=-4,\qquad d_2=4p,\qquad d_1d_2=-16p.
$$

## 2. The cuspidal sum

We use Duke, İmamoğlu and Tóth (DIT),
[§9 and Proposition 5](https://annals.math.princeton.edu/wp-content/uploads/annals-v184-n3-p08-p.pdf#page=30)
and [Proposition 6 and (10.6)](https://annals.math.princeton.edu/wp-content/uploads/annals-v184-n3-p08-p.pdf#page=33).
The coprimality hypothesis of their Theorem 4 would fail here.
Proposition 6 allows a fundamental $d_1$ and an arbitrary discriminant
$d_2$ with nonsquare product. In particular (10.6) explicitly covers
both signs of that product. The negative-discriminant branch uses the
CM values. The character in §9 is $(d_1/m)$ on any represented $m$
coprime to $d_1$ and zero when the content meets $d_1$. Every imprimitive
form occurring here has even content, since its square divides $16p$.
Thus this is exactly $W$, with trivial projective stabilizers on the
surviving classes.

For a level-one even Hecke–Maaß form write $\varphi$ in the
normalization of DIT (10.3), $f=\varphi/\|\varphi\|_2$, and $t$ for
the spectral parameter in $K_{it}$, i.e. the residue parameter at
$s=1/2+it$ in (10.5). Thus the Laplace eigenvalue here is
$s(1-s)=1/4+t^2$, as in Proposition 3. Taking absolute values in
Proposition 6 gives

$$
 |W(f)|\ll |D|^{3/4}\|\varphi\|_2\, |b(d_1)b(d_2)|.
$$

Apply the [Baruch–Mao formula as recorded in DIT (5.17)](https://annals.math.princeton.edu/wp-content/uploads/annals-v184-n3-p08-p.pdf#page=18)
**separately** to each fundamental discriminant. The single-coefficient
formula can use the partner $1$ in each application. The gamma factors
for the two opposite signs give

$$
 |\Gamma(1/4+it/2)\Gamma(3/4+it/2)|^2
 =2\pi^2/\cosh(\pi t).
$$

The normalization satisfies
$\|\varphi\|_2^2\asymp L(1,\operatorname{sym}^2 f)/\cosh(\pi t)$.
Indeed unfolding $|\varphi|^2$ against $E(z,s)$ at $s=1$ gives the
residue of
$8(2\pi)^{-s}\zeta(s)L(s,\operatorname{sym}^2 f)
\int_0^\infty K_{it}(y)^2 y^{s-1}dy/\zeta(2s)$, and the integral at
one is $\pi^2/(4\cosh(\pi t))$. Hence

$$
 |W(f)|^2\ll \sqrt{|D|}\,
 \frac{|L(1/2,f\otimes\chi_{-4})L(1/2,f\otimes\chi_{4p})|}
 {L(1,\operatorname{sym}^2 f)} .
 \tag{3}
$$

This is the normalization used in
[Humphries, proof of Lemma 6.7](https://arxiv.org/pdf/1705.05488#page=31).
There is no division by a possibly vanishing central value. For odd
forms the sum vanishes by reflection.

## 3. The continuous spectrum

Write $\mathcal O=\mathcal O_4=\mathbb Z[2\sqrt{-p}]$. With the
usual Eisenstein series normalized to have leading term $y^s$, we
obtain

$$
 W(E(\cdot,s))=
 \frac{(2\sqrt p)^s}{\zeta(2s)}
 L(s,\chi_{-4})L(s,\chi_{4p}).
 \tag{4}
$$

For $\Re s>1$ the value at the lattice of an invertible ideal $I$
is $(2\sqrt p)^s/(2\zeta(2s))$ times
$\sum_{0\ne x\in I}(N(x)/N(I))^{-s}$. This follows by removing the
primitivity restriction in the defining sum and using
$\operatorname{covol}(I)=2\sqrt p\,N(I)$. Sending $x$ to $xI^{-1}$
gives the invertible integral ideals in the inverse class, with
multiplicity two. Inversion preserves the sign.

The even-norm terms cancel exactly. Modify such an ideal at two alone
by multiplication by $\sqrt{-p}$. Its local generator
$a+2b\sqrt{-p}$ has $a$ even, so the new generator is again integral
in $\mathcal O\otimes\mathbb Z_2$. The modification is invertible,
preserves the norm and squares to the identity on ideals since $-p$
is a local unit. The determinant character in
[the packet description](hexagon.md#1-the-component-of-the-cm-packet)
changes by the local sign of $N(\sqrt{-p})=p\equiv3\bmod4$.
At odd primes the order is maximal, so the remaining Dirichlet
series has Euler factors for $\chi_{-4}$ and
$\chi_{-4}\chi_{-p}=\chi_{4p}$, including just the first factor
at $p$. Both factors omit two. This proves (4) and continuation
gives the critical line.

Since $h=p^{1/2+o(1)}$, (3) and (4) give the same bounds (3) of
[the spectral argument](unequal-rate.md#1-small-neighborhoods-of-the-hexagonal-lattice)
after normalization. The large primitive twist has conductor $4p$
and the other has bounded conductor. The same dyadic summation there
proves (1).

## 4. The ramified case $p\equiv1\bmod4$

Now $K$ has fundamental discriminant $-4p$ and the required order
has conductor two. At the fundamental level take the half with
odd values three modulo four. Its three index-two neighbors include
one all-even sublattice. Dividing the Gram matrix of this neighbor
by two maps this half bijectively to one fixed half of the fundamental
packet.

In detail, write the fundamental form as $[a,2b,c]$ after putting
an odd $a$ first and making $b$ even by a shear. Then $c$ is odd
and $a\equiv c\bmod4$. In the basis $(1,1),(-1,1)$ the all-even
neighbor after division by two again has odd diagonals and even
pairing. The operation squares to rotation of the basis, hence is
an involution on proper classes. Its first diagonal $a'$ satisfies
$2aa'=(a+b)^2+p$, so the odd residue changes by the factor
$(1+p)/2\bmod4$.

Both remaining neighbors are primitive with the original odd
residue. Each is counted once, since an integral overlattice of
index two must use the unique nonzero line of even norm modulo two.
Together they exhaust the required half by the
[order formula (2.17)](https://arxiv.org/pdf/2002.03232#page=13),
which doubles the fundamental class number. Subtract the all-even
neighbor sum from the three-neighbor sum and apply the fundamental
estimate to the two halves in question with tests $TF$ and $F$.
Their means combine as $3\mu(F)-\mu(F)=2\mu(F)$ before division by
two. This proves (1) in the remaining case.
