# A logarithmic error term for jumps in the topological complexity of lens spaces

**Research draft, 31 December 2026.** This is a proof on paper. The
argument below, including its use of stable homotopy theory and the
induction through Postnikov truncations, has not been formalized in Lean.
There is no claim of priority or of an optimal leading constant.

Let $p$ be an odd prime. Write $L_m=S^{2m+1}/C_p$ for the lens space
with scalar action, $T_p(m)=\mathrm{TC}(L_m)$ in the reduced convention
(number of planning domains minus one), and
$\Delta_p(m)=T_p(m)-T_p(m-1)$ for $m\ge1$.

**Theorem.** Let $a\ge1$ be an integer. Put
$$u=\left\lceil\log_p((p-1)a+1)\right\rceil,\qquad L=a-u.$$
If $L\ge u$, then
$$\boxed{\displaystyle \Delta_p(p^a)\ \ge\ 2(p-1)(a-u)+2.}$$
In particular, for fixed $p$ the lower bound is
$2(p-1)a-O_p(\log a)$ as $a\to\infty$.

The proof estimates the value one step before $p^a$. A power of the
transfer difference allows us to lower the coefficient cutoff. At each
lower cutoff the Euler class of a block of $p^b$ lines can be expressed
using blocks of $p^{b-1}$ lines. We keep the same Thom spectrum throughout
and account for each factor of $p$ only once.

## 1. Reduction to a truncated Euler class

Set
$$
\begin{gathered}
q=p^a,\qquad h=2(p-1),\qquad C=(p-1)L,\qquad K=2q-C,\\
X=L_{q-1},\quad B=X\times X,\quad d=2K,\quad
w=\dim B-d=2C-2=hL-2.
\end{gathered}
$$
We have $1\le u\le L<a$ and $1\le C<(p-1)a+1\le p^u<q$.
Let $G=BC_p$, with character line $\lambda$. On $G\times G$ write
$\lambda_1,\lambda_2$ for the two pullbacks and
$\xi=\lambda_1^\vee\otimes\lambda_2$. We use the same names on $B$
via the classifying maps of its two sphere covers.

For a spectrum $D$ put $D^i(U)=[U,\Sigma^iD]$, using the suspension
spectrum with a disjoint basepoint when $U$ is a space. Write
$S[m]=\tau_{\le m}\mathbb S$ for the Postnikov section of the sphere
spectrum, with $S[m]=0$ for $m<0$. Put
$$R=S[w],\qquad T'=B^{-K\xi}.$$
For $m\ge0$ the spectra $S[m]$ are commutative ring spectra with
compatible reduction maps. See [Lurie, Higher Algebra, §7.1.3](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=1217).

For a real bundle $V$ over $B$ and a coefficient ring spectrum $D$, write
$e_D(V)$ for the map of local systems $D\to S^V\wedge D$ induced by
the zero section. Here $S^V$ is the fiberwise one-point compactification.
Euler classes multiply under direct sum, with their target twists.
Dualizing the invertible fiberwise sphere and taking the Thom colimit
identifies the group of such maps up to homotopy with $D^0(B^{-V})$.
A trivialization of the rank-adjusted $D$-line identifies this Euler
class with an ordinary $D$-cohomology class in degree $\operatorname{rank}V$.
See [Ando et al., §2.6–2.7](https://arxiv.org/pdf/1403.4325#page=12).

It suffices to show
$$e_R(K\xi)=0\quad\text{in }R^0(T'). \tag{1}$$
Indeed, $T'$ has a cell in degree $i-d$ for each $i$-cell of $B$,
as is seen by using a complementary bundle. Its top degree is $w$.
Thus both $[T',\tau_{\ge w+1}\mathbb S]$ and
$[T',\Sigma\tau_{\ge w+1}\mathbb S]$ vanish. The map
$\mathbb S^0(T')\to R^0(T')$ is an isomorphism. The stable Euler
class compares zero and infinity in the fiberwise suspension of the
unit sphere bundle of $K\xi$. This bundle has $(d-1)$-connected
projection, and $d-w=4(q-C)+2\ge6$. Hence $\dim B=d+w\le2d-3$.
By [Klein–Williams, Corollary 3.4](https://arxiv.org/pdf/math/0512479#page=10)
with $r=d-2$, (1) gives a unit section.

Such a section yields a map $g:X^2\to Y=L_{K-1}$ classifying the
difference character. Indeed it gives a unit-vector-valued map on the
two sphere covers with character $(z_1,z_2)\mapsto z_1^{-1}z_2$,
up to conjugation. On the first axis $g$ induces an isomorphism on
$\pi_1$ and is a $(2q-1)$-equivalence by the dimensions of the covering
spheres. On the diagonal it lifts to $S^{2K-1}$ and is nullhomotopic
since $K>q$. We have $\operatorname{cat}(Y)=2K-1$ and
$2(2q-1)\le (2q-1)+(2K-1)-1$. Apply
[García-Calcines–Vandembroucq, Theorem 3(b)](https://arxiv.org/pdf/1106.4943#page=6)
and their [Lemma 14](https://arxiv.org/pdf/1106.4943#page=19) to obtain
$T_p(q-1)\le 2K-1=4q-2C-1$.
[Farber–Grant, Theorem 13](https://arxiv.org/pdf/0706.2497#page=8)
gives $T_p(q)=4q+1$ after subtracting one from their count of domains.
The difference is at least $2C+2$.

## 2. Compatible orientations of the character blocks

For $u\le b\le L$ put
$$P_b=p^b,\qquad Q_b=p^{a-b},\qquad R_b=S[hb],\qquad n_b=2Q_b-1.$$
In particular $P_b\ge p^u>C$, $Q_L=p^u>C$, and $R_L$ reduces to $R$.
We construct $R_b$-orientations of $P_b\lambda$ on $G$ such that,
for $b>u$, reduction to $R_{b-1}$ agrees up to homotopy with the
$p$-fold direct sum orientation of $P_{b-1}\lambda$.

Use the usual lens space skeleta of $G$ and put $x=[\lambda]-1$
in complex $K$-theory on the $(hb+1)$-skeleton. Its skeletal filtration
is at least two, so $x^{1+b(p-1)}=0$ since $2+hb>hb+1$.
The identity $(1+x)^p=1$ gives
$$
px\left(1+\sum_{i=2}^{p-1}\frac{\binom pi}{p}x^{i-1}\right)=-x^p.
$$
The parenthesis is a unit by nilpotence. Thus $p x^j\in(x^{j+p-1})$
for $j\ge1$ and $p^b x=0$. A stable complex trivialization of
$P_b\lambda$ on this skeleton orients its rank-adjusted $R_b$-line.
The corresponding nullhomotopy extends over $G$ since $BGL_1(R_b)$
is an $(hb+1)$-type. For the homotopy groups of the units see
[Mathew–Stojanoska, Example 2.2.2](https://arxiv.org/pdf/1409.7702#page=7).
The ordinary integral orientation is the complex one.

To compare two successive levels put $N=h(b-1)$. On the $N$-skeleton
the two stable complex trivializations differ by a map to the stable
unitary group. This map is nullhomotopic because $K^{-1}(G^{(N)})=0$.
Indeed $N$ is even, all the odd integral cohomology of this skeleton
vanishes by the cyclic cellular complex, and the finite Atiyah–Hirzebruch
spectral sequence for complex $K$-theory gives the assertion.
The two $R_{b-1}$-orientations therefore agree there. Their ratio on
$G$ is a map to $GL_1(R_{b-1})$, an $N$-type. Its nullhomotopy on the
$N$-skeleton extends over $G$, giving the required compatibility.
This construction uses only the indicated bundles and their pullbacks.

Pull back the chosen orientation along the three characters and put
$$
\begin{aligned}
X_{1,b}&=e_{R_b}(P_b\lambda_1^\vee),&
X_{2,b}&=e_{R_b}(P_b\lambda_2),\\
Z_b&=e_{R_b}(P_b\xi),&
E_b&=Z_b-X_{1,b}-X_{2,b}.
\end{aligned}
$$
All four classes have degree $2P_b$. A prime will denote the classes
at level $b-1$. Reduction sends $X_{i,b}$ to $(X'_i)^p$ and $Z_b$ to
$(Z')^p$. On $B$ we have $X_{i,b}^{Q_b}=0$ since the class comes
from a factor of dimension $2q-1$ and $R_b$ is connective.

For any $D=S[m]$ with $m\ge0$ use the filtration
$$F^iD^n(U)=\operatorname{im}\big((\tau_{\ge i}D)^n(U)\longrightarrow D^n(U)\big).$$
It is multiplicative by connectivity of smash products, has
$F^{m+1}=0$, and its $i$th quotient is a subquotient of
$H^{n+i}(U;\pi_iD)$ by the consecutive connective covers.
On $G\times G$, $E_b$ maps to zero in integral cohomology since the
first Chern classes are killed by $p$ and the interior binomial
coefficients of row $P_b$ are divisible by $p$. The next group
$H^{2P_b+1}(G\times G;\pi_1 R_b)$ vanishes since $p$ is odd and
$\pi_1 R_b$ has order two. Consequently
$$E_b\in F^2,\qquad E_b^j\longmapsto0\text{ in }S[m]\text{-cohomology if }m\le hb,\ m<2j. \tag{2}$$

## 3. Lifting powers of the transfer difference

Let $T$ be the stable transfer of $1$ for $EC_p\to G$ and set $t=p-T$.
We also write $t$ for its images in the coefficient rings.
It is invariant under $\operatorname{Aut}(C_p)$, and its restriction to a
point is zero. For every positive-degree class $z$ on $G$ in a connective
ring theory, $Tz=0$ by Frobenius reciprocity since the cover is
contractible. See [Bakuradze–Priddy, §2](https://arxiv.org/pdf/math/0307182#page=3).
Writing $t_1$ for the pullback along the character of $\lambda_1^\vee$
gives, in particular,
$$p X_{1,b}=t_1 X_{1,b}.\tag{3}$$

Fix the single target $R=S[w]$ and write $D_i=\tau_{\ge i}R$ for $i\ge0$.
The product $D_i\wedge D_j\to R$ factors canonically through $D_{i+j}$
because the source is $(i+j)$-connective. Throughout, $i$-connective
means vanishing in degrees strictly below $i$. These products commute
with passage to lower connective covers and are associative up to
homotopy by the same universal property.

**Lift lemma.** Put $r_s=sh-1$ for $s\ge1$. There are invariant classes
$\theta_s\in D_{r_s}^0(G)$ mapping to $t^s\in R^0(G)$ such that
$$
\theta_{s+1}\longmapsto \theta_s\theta_1
\quad\text{in } D_{r_{s+1}-1}^0(G).
\tag{4}
$$
In particular the image in $D_{r_s}^0(G)$ is $\theta_s t$.

**Proof.** For $i>0$ the obstruction to lifting an invariant class from
$D_i^0(G)$ to $D_{i+1}^0(G)$ lies in the invariant part of
$H^i(G;\pi_i R)$. The group has trivial coefficient action. In degree
$i>0$ the automorphism $g\mapsto g^v$ of $C_p$ acts by
$v^{\lceil i/2\rceil}$. In the cyclic resolution with odd differential
$g-1$ and even differential the norm, the semilinear chain map has
multipliers $v^j$ in degree $2j$ and $v^j(1+g+\cdots+g^{v-1})$ in
degree $2j+1$. This gives the stated action on taking cochains.
The cohomology is killed by $p$, so a primitive $v$ modulo $p$ rules
out invariants unless $i\equiv0,-1\pmod h$.

Any lift through positive covers can be made invariant by averaging.
Indeed $D_i^0(G)$ for $i>0$ is reduced because $\pi_0D_i=0$.
Multiplication by $p-1$ is an equivalence on the reduced suspension
spectrum of $G$, since it induces an isomorphism in integral homology
and that spectrum is connective. Thus $p-1$ is invertible on these
mapping groups. Averaging leaves the prescribed invariant image unchanged.

The image of $t$ in $H^0(G;\mathbb Z)$ is zero, so it lifts to $D_1$.
Successive invariant lifts give $\theta_1$ in $D_{h-1}$.
The product $\theta_s\theta_1$ lies in degree of filtration
$r_s+r_1=r_{s+1}-1\equiv-2\pmod h$. Its obstruction vanishes, giving
(4) after averaging. This constructs the equality at the higher cover
itself. Merely knowing the filtration of $t^{s+1}$ would leave this
choice undetermined. The argument includes the zero covers above $w$.
$\square$

## 4. Products on one Thom spectrum

Set $m_s=w-r_s=h(L-s)-1$. The product $D_{r_s}\wedge R\to R$
descends to a pairing
$$\mu_s:D_{r_s}\wedge S[m_s]\longrightarrow R.$$
Indeed the fiber of the reduction on the second input, smashed with
$D_{r_s}$, is at least $(r_s+m_s+1)=(w+1)$-connective.
Mapping into the $w$-truncated target therefore gives an equivalence of
mapping spaces under precomposition with the reduction. This also
covers $m_s<0$, when the source of $\mu_s$ is zero.

Pull $\theta_s$ back along the same character as $t_1$. Using the Thom
diagonal $T'\to B_+\wedge T'$ and $\mu_s$ define
$$\Phi_s:S[m_s]^0(T')\longrightarrow R^0(T'),\qquad
\Phi_s(\beta)=\theta_s\cdot\beta.$$
We write $\gamma|_m$ for reduction of coefficients to $S[m]$. For
$\gamma\in R^0(T')$ and $\beta\in S[m_s]^0(T')$ we have
$$
\begin{aligned}
\Phi_s(\gamma|_{m_s})&=t_1^s\gamma,\\
\Phi_s(t_1\beta)&=\Phi_{s+1}(\beta|_{m_{s+1}}).
\end{aligned}
\tag{5}
$$

The first equality follows from the definition of $\mu_s$. To check the
second, the two ways of multiplying
$D_{r_s}\wedge R\wedge S[m_s]\to R$ agree because after precomposing
the last input with $R\to S[m_s]$ they agree by associativity. The same
connectivity argument as above detects this equality. We may therefore
move $t_1$ to the first input and use (4) in $D_{r_s}^0(B)$.
On $D_{r_{s+1}}\wedge S[m_s]$, pairing via $D_{r_s}$ agrees with
first reducing the second input to $S[m_{s+1}]$ and then using
$\mu_{s+1}$. Both give the same product after precomposing with
$D_{r_{s+1}}\wedge R$, which again detects the maps. Coassociativity
of the Thom diagonal gives (5) for arbitrary $\beta$, without any
lifting assumption on $\beta$.

For $k,\ell,j\ge0$ with $k+\ell+j=n_b$ define
$$A_b(k,\ell,j)=X_{1,b}^kX_{2,b}^{\ell}E_b^j\ e_{R_b}((P_b-C)\xi)
\quad\text{in }R_b^0(T').\tag{6}$$
Here is the precise identification in (6). The scalar factor has
degree $2P_b n_b$. Use the inverse of the chosen orientation on each
of $n_b$ copies of $P_b\xi$ to turn that suspension into the twist
by $n_bP_b\xi$. The remaining Euler factor contributes $(P_b-C)\xi$,
so the total twist is $K\xi$, since
$$n_bP_b+P_b-C=2q-C=K.$$
In particular replacing the scalar factor by $Z_b^{n_b}$ gives
$e_{R_b}(K\xi)$.

On reducing (6) to $R_{b-1}$, each old oriented block splits into $p$
oriented blocks by section 2. The remaining twist decomposes as
$$(P_b-C)\xi=(p-1)P_{b-1}\xi\oplus(P_{b-1}-C)\xi.$$
It supplies an additional scalar factor $(Z')^{p-1}$ along with the
new residual Euler factor. The number of oriented blocks is now
$pn_b+p-1=n_{b-1}$. Thus all terms of the resulting expansion lie on
the same $T'$ with exactly the identifications in (6). The residual
bundle needs no orientation.

## 5. Descent in the block size

For an integer $j\ge1$ put $\nu(j)=\lfloor\log_p j\rfloor$.
We prove the following statement by induction from $b=u$ up to $b=L$.
For $k+\ell+j=n_b$, $k\ge1$, $\ell\ge0$, $1\le j<C$, and
$$s\ge1,\qquad s\ge a-b-\nu(j),$$
we have
$$\Phi_s\big(A_b(k,\ell,j)|_{m_s}\big)=0.\tag{7}$$

Since $j<C<p^u$, we have $\nu(j)\le u-1$. Hence
$$m_s=h(L-s)-1\le h(b-u+\nu(j))-1\le h(b-1)-1.\tag{8}$$
Thus the restriction in (7) is defined and, for $b>u$, factors through
$R_{b-1}$. If $m_s<0$ the claim is immediate. For $b=u$ we have
$m_s\le h\nu(j)-1<2j$, since
$j\ge p^{\nu(j)}\ge1+(p-1)\nu(j)$. Equation (2) proves (7) in this case.

Now suppose $b>u$. With primed variables at level $b-1$ the error reduces to
$$E_b\longmapsto (X'_1+X'_2+E')^p-(X'_1)^p-(X'_2)^p
=(E')^p+pD(X'_1,X'_2,E'),$$
where $D$ is an integral homogeneous polynomial of degree $p$ by
multinomial divisibility. The scalar factor after including the extra
blocks of section 4 is
$$
(X'_1)^{pk}(X'_2)^{p\ell}
\big((E')^p+pD\big)^j
(X'_1+X'_2+E')^{p-1}.
$$
Choose $(E')^p$ from $c$ of the $j$ factors. Each term, including
the new residual Euler class, is an integer multiple of
$$p^{j-c}A_{b-1}(k',\ell',j'),\qquad
k'+\ell'+j'=n_{b-1},\quad k'\ge pk\ge1,\quad j'\ge pc.$$
If $j'=0$, then $k'$ or $\ell'$ is at least $Q_{b-1}$ and the term
vanishes on $B$. If $j'\ge C$, it vanishes at cutoff $m_s$ by
$2j'\ge2C>w\ge m_s$ and (2).

For $1\le j'<C$, use (3) on one factor $X'_1$ to replace $p^{j-c}$
by $t_1^{j-c}$. Iterating the second identity in (5) gives the term
at $s'=s+j-c$ with argument $A_{b-1}(k',\ell',j')|_{m_{s'}}$.
It remains to verify
$$j-c+\nu(j')\ge1+\nu(j).$$
For $c=0$ this follows from $j\ge1+\nu(j)$. For $c\ge1$ we have
$\nu(j')\ge1+\nu(c)$ because $j'\ge pc$, and
$\nu(j)-\nu(c)\le j-c$ because an integer step increases the floor
logarithm by at most one. Thus $s'\ge a-(b-1)-\nu(j')$ and $s'\ge1$.
The induction hypothesis proves (7).

## 6. Starting the descent

Take $b=L$ and abbreviate $Q=Q_L=p^u$. In (6) expand
$Z_L^{2Q-1}=(X_{1,L}+X_{2,L}+E_L)^{2Q-1}$ and reduce to $R$.
This computes the left side of (1). Only terms with
$k,\ell<Q$ and $1\le j<C$ can survive, by the dimension of each factor
and (2). Write $\alpha=Q-k$ and $\beta=Q-\ell$. Then
$$\alpha,\beta\ge1,\qquad \alpha+\beta=j+1,\qquad
\alpha,\beta\le j<C<Q.$$
In particular $k,\ell\ge1$. For every $\nu(j)<i\le u$ the residues
of $k,\ell$ modulo $p^i$ sum to $2p^i-(j+1)\ge p^i$. Thus Kummer's
theorem gives
$$p^s\mid\binom{k+\ell}{k},\qquad s=u-\nu(j)=a-L-\nu(j)\ge1.$$
This binomial divides the multinomial coefficient. By (3) and the
first identity in (5), its factor $p^s$ times the reduced class (6)
is
$$t_1^s\big(A_L(k,\ell,j)|_w\big)
=\Phi_s\big(A_L(k,\ell,j)|_{m_s}\big)=0$$
by (7). This proves (1) and the theorem, including the boundary
$L=u$, where only the base of the induction is needed. $\square$
