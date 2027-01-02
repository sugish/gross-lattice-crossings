# A direct Brown–Peterson obstruction for the step before a prime power

**Working note v49.** This is a paper proof. It does not assume a general extra unit in the comparison between topological complexity and the least axial index. The extra unit here comes from the transfer for a covering whose total space has torsion-free cohomology in the relevant degree. The proof also gives an independent derivation of the finite coefficient test in [Minowa, §§4–5](https://arxiv.org/pdf/2612.15373#page=9). The comparison concerns the test, with no assertion of priority.

## 1. The statement

Let $p$ be an odd prime. Write $X_a=S^{2a+1}/C_p$ for the standard scalar lens space, and $T_p(a)$ for its reduced topological complexity. Thus $T_p(a)\le k$ means that $k+1$ open sets with local motion planners suffice. Put
$$
 w=p-1,\qquad P=pw,\qquad W=p^2-1 .
$$
Take $Q=m+1$, $0\le d\le m-1$ and $N=2m-d$. In particular $N\ge Q$. For $0\le i\le d$ set
$$
 q_i=\lfloor i/w\rfloor,\quad
 t_i=q_i-1-\lfloor(q_i-1)/p\rfloor,\quad
 k_i=\min\{\lfloor i/P\rfloor,\lfloor(d-i)/w\rfloor\}.
$$
The floor convention gives $t_i=0$ when $q_i=0$. Define
$$
 C_i=[z^{m+wt_i-i}]\,(1-z)^{-Q}(1-z^w)^{t_i}.
$$

**Theorem.** If $p^{k_i+1}\nmid C_i$ for some $i$, then
$$
 T_p(m)\ \ge\ 2N+1 .
$$

The argument proves nonvanishing of an Euler class in the original product $X_m\times X_m$. Sections 2 through 5 establish the algebraic part. Section 6 converts it to a statement about planners. Section 7 spells out two applications, including the special exponents without any asymptotic size condition.

## 2. Orientation and the finite quotient

Use connective Brown–Peterson cohomology $BP$ at $p$. We write $S=BP^*(*)=\mathbb Z_{(p)}[v_1,v_2,\ldots]$ in cohomological grading, with $|v_j|=-2(p^j-1)$. Use its usual $p$-typical orientation with formal group law $F$. The coefficient facts below are the ones in [Johnson, Wilson and Yan, p. 120, equation (2) and the following line](https://math.jhu.edu/~wsw/papers2/math/27-p-group-2-J6WYan1-1994.pdf#page=4). We use the ordinary Thom isomorphism and projective bundle formula for complex oriented theories.

Let $\lambda$ be the pullback of the tautological line along $X_a\to\mathbb CP^a$, and use the corresponding first Chern class $x$. The unit circle bundle of the $p$th tensor power of that line on $\mathbb CP^a$ is $X_a$. The Gysin sequence gives
$$
 BP^{\rm even}(X_a)= S[x]/(x^{a+1},[p]_F(x)).
$$
Applying the projective bundle formula to $X_a\times\mathbb CP^b$ and then the circle bundle sequence in the second factor gives an **injection**
$$
 S[x,y]/(x^{a+1},y^{b+1},[p]_F(x),[p]_F(y))
 \hookrightarrow BP^{\rm even}(X_a\times X_b).
 \tag{1}
$$
Indeed the kernel on the even source is the image of multiplication by the second Euler class. We need no description of the odd-by-odd part of the target.

Project the coefficients of the quotient on the left to $R=\mathbb Z_{(p)}[v_1,v_2]$ by setting $v_j=0$ for $j>2$ and denote this smaller quotient by $E(a,b)$. Nonvanishing there suffices in (1). All calculations in $R$ are coefficient calculations, so no topological comparison between different theories is needed.

We keep the symbols $F,[p]_F$ after projection. By grading, every monomial of $F$ has total degree $1$ modulo $w$. Since $w$ is even, $F(-x,-y)=-F(x,y)$. Commutativity and invertibility of $2$ give $F(x,-x)=0$. Thus
$$
 [-1]_F(x)=-x,\qquad F(x,y)=(x+y)U(x,y),\quad U(0,0)=1.
 \tag{2}
$$
Divisibility follows by substituting $y=-x$ in a formal series. On a finite product the two coordinates are nilpotent, so $U$ is a unit. In particular powers of $F(x,y)$ and of $x+y$ have identical vanishing tests. We never rescale one variable by a two-variable unit inside a $[p]$-series relation.

## 3. A reversible change of exponents

This step replaces the use of a dual axial map. Choose $M=p^L$ so large that
$$
 M\ge 2Q,\qquad L\ge Q-1,\qquad
 L\ge 1+\lfloor d/P\rfloor+\lfloor\log_p m\rfloor .
$$
Put $b=M-N-1$ and further enlarge $L$ so that $b\ge m$. Set
$$
 A=R[x]/(x^Q,[p]_F(x)),\qquad
 \mathcal B=A[[y]]/([p]_F(y)),\qquad Z=F(x,y).
$$
All identities can be taken in their homogeneous degrees by extracting the relevant graded coefficient at each power of $y$. Substitution is well-defined since $x$ is nilpotent.

First $px\in (x^2)$, so $p^{Q-j}x^j=0$ for $1\le j<Q$. Writing $Z=y+xU_1$, the binomial expansion gives $Z^M=y^M$ already in $A[[y]]$. Indeed
$$
 \nu_p\binom Mj\ge L-\nu_p(j)\ge Q-j
$$
for these $j$, using $\nu_p(j)\le j-1$.

Suppose $Z^N=0$ in $E(m,m)$. Then $Z^N=y^Q a$ in $\mathcal B$ with $a$ homogeneous of degree $2(N-Q)$. It follows that
$$
 y^Q (y^{M-Q}-aZ^{M-N})=0\quad\text{in }\mathcal B .
$$
In $A[[y]]$ the left side, with a representative for $a$, equals $[p]_F(y)c$ for some homogeneous $c$ of degree $2(M-1)$. The coefficient ring $A$ is zero in degrees above $2(Q-1)$. Consequently $c$ is divisible by $y^{M-Q}$ and hence by $y^Q$. We may cancel $y^Q$ in the power series ring before passing to $\mathcal B$. This is a degree-specific cancellation, with no regularity assumption on $y$ in $\mathcal B$.

The substitution $(x,y)\mapsto(-x,F(x,y))$ is an involution of $\mathcal B$. It preserves the relations because $[p]_F$ is a formal group endomorphism, and it interchanges $y$ and $Z$. The cancelled equality therefore implies $Z^{M-Q}\in(y^{M-N})$ in $\mathcal B$, i.e.
$$
 Z^N=0\ \text{in }E(m,m)
 \quad\Longrightarrow\quad
 Z^{M-Q}=0\ \text{in }E(m,b).
 \tag{3}
$$
Conversely, if $Z^{M-Q}=0$ in $E(m,b)$, write $Z^{M-Q}=y^{M-N}a'$ in $\mathcal B$. Multiplication by $Z^Q$ now requires cancellation of $y^{M-N}$ at total degree $2M$. This is valid because $M-Q\ge M-N$. Applying the same involution gives $Z^N\in(y^Q)$. Thus (3) is an equivalence. The exponent on the right is $m+b-d$.

## 4. The full coefficient test from two lowering operators

We give a derivation independent of the presentation theorem in [Minowa, Theorem 4.5](https://arxiv.org/pdf/2612.15373#page=9). It takes place only in the indicated high degree. There is no elimination of $v_1$ in the whole cohomology ring.

Let $0\le d<\min(a,b)$. For the degree $2(a+b-d)$ part of $E(a,b)$ use the symbols
$$
 [i,j]=x^{a-i}y^{b-j},\qquad
 \gamma_i=[i,d-i]\quad(0\le i\le d).
$$
For $G=\sum_{i=0}^d g_i\gamma_i$ write $G(z)=\sum_i g_i z^i$ with $g_i\in\mathbb Z_{(p)}$.

**Coefficient lemma.** The $\gamma_i$ generate this part additively over $\mathbb Z_{(p)}$. The following coordinates give an isomorphism onto $\bigoplus_{i=0}^d \mathbb Z/p^{1+k_i}$:
$$
 \phi_i(G)=[z^i]\,(1-z^w)^{t_i}G(z)\pmod {p^{1+k_i}} .
 \tag{4}
$$

### 4.1. Exact relations in the top degrees

Assign weight $w$ to $v_1$ and $W$ to $v_2$. Let $\mathcal H_d$ be free over $\mathbb Z_{(p)}$ on the symbols $v_1^\alpha v_2^\beta[i,j]$ with
$$
 i,j,\alpha,\beta\ge0,\qquad i+j+w\alpha+W\beta=d .
$$
Use $\mathcal H_r=0$ for $r<0$. On the direct sum of these formal modules introduce commuting operators $T,U$ lowering $i,j$, respectively, by $w$. A negative index means zero. Each power series in $T,U$ with polynomial coefficients acts by a finite sum on each basis element.

Write
$$
 [p]_F(x)=x f(x^w),\qquad f(T)=p+\sum_{\ell\ge1} a_\ell T^\ell .
$$
Here $a_\ell$ has weight $w\ell$. We will use
$$
 a_1=c_1v_1,\qquad a_{p+1}=c_2v_2+c_3v_1^{p+1},
 \qquad c_1,c_2\in\mathbb Z_{(p)}^\times .
 \tag{5}
$$
These follow from the coefficient congruence modulo $(p,v_1,\ldots,v_{n-1})$ at $x^{p^n}$ cited in Section 2 and grading. Also $p\mid a_\ell$ unless $\ell\equiv1\bmod p$. To see this, differentiate
$[p]_F(F(x,y))=F([p]_F(x),[p]_F(y))$ at $y=0$. The factor $\partial_2 F(x,0)$ is a unit and $[p]_F'(0)=p$. Thus $[p]_F'(x)=0$ modulo $p$.

Our desired group is exactly
$$
 \mathcal H_d/(f(T)\mathcal H_d+f(U)\mathcal H_d).
 \tag{6}
$$
In fact the monomial basis after imposing $x^{a+1}=y^{b+1}=0$ is precisely the displayed basis. Since $d<\min(a,b)$, each monomial contains both $x$ and $y$ with positive exponents. We can divide it by $x$ and multiply by $[p]_F(x)$ to get the relation $f(T)$, and likewise for $y$. These give every homogeneous multiple of the two relations. If the initial monomial obtained using $x$ or $y$ is already truncated, all its higher terms are truncated as well.

### 4.2. Eliminating one coefficient

Put
$$
 D=\frac{f(T)-f(U)}{T-U}
   =\sum_{\ell\ge1}a_\ell\sum_{h=0}^{\ell-1}T^{\ell-1-h}U^h .
$$
This is a polynomial divided difference term by term, with no inverse operator. The map $T-U:\mathcal H_d\to\mathcal H_{d-w}$ is onto. For $[i,j]$ in its target take the sum of $[i+w+hw,j-hw]$ for $0\le h\le\lfloor j/w\rfloor$, retaining the same coefficient monomial. Its image telescopes. Thus (6) has relation submodule
$$
 f(T)\mathcal H_d+D\mathcal H_{d-w}.
$$

In $\mathbb Z_{(p)}[v_1,v_2][[T,U]]$ the substitution $v_1\mapsto D$ with $v_2$ fixed is invertible. Its constant term in $T,U$ is $c_1 v_1$ by (5). Solving in increasing total degree in $T,U$ requires division only by $c_1$. Equivalently on the modules one replaces $v_1^\alpha v_2^\beta[i,j]$ by $D^\alpha v_2^\beta[i,j]$. This is a triangular basis change with diagonal $c_1^\alpha$, since every other term strictly lowers $i+j$. It respects total weights, with $T,U$ assigned weight $-w$.

Quotienting by $D\mathcal H_{d-w}$ amounts in these coordinates to setting $D=0$. In particular the remaining operator is $f(T)$ evaluated at the unique solution $v_1=V(T,U,v_2)$ of $D=0$ with zero constant term in $T,U$. This also follows by conjugating the operator by the displayed basis change, which commutes with $T,U$ and multiplication by $v_2$. We have $V(T,U,0)=0$ by uniqueness, since every $a_\ell$ vanishes at $v_1=v_2=0$.

### 4.3. Normalizing the remaining relation

After this substitution use $f(T)=f(T)-TD$ to obtain
$$
 f(T)\big|_{v_1=V}=
 p-TU\sum_{\ell\ge2} a_\ell(V,v_2)
        \frac{T^{\ell-1}-U^{\ell-1}}{T-U}.
$$
Every $a_\ell(V,v_2)$ is divisible by $v_2$. Modulo $p$ only $\ell=1+hp$, $h\ge1$, can contribute. For these indices
$$
 \frac{T^{hp}-U^{hp}}{T-U}\equiv
 (T-U)^{p-1}\left(\frac{T^h-U^h}{T-U}\right)^p\pmod p.
$$
Let $J=TU(T-U)^w$. We conclude
$$
 f(T)\big|_{v_1=V}=p B-v_2 J C,\qquad
 B(0,0,v_2)=1,\qquad C(0,0,v_2)=c_2 .
$$
For clarity, take $C$ to be the sum over $h\ge1$ of $a_{1+hp}(V,v_2)/v_2$ times the $p$th power in the preceding display. The remaining difference is coefficientwise divisible by $p$, defining $B$. Both series have weight zero. This construction works over $\mathbb Z_{(p)}$, with no division of a module element by $p$.

The two series are units, so divide the relation by $B$ and use $v=v_2 C/B$ as coordinate. This is again a triangular change, now with leading coefficient $c_2$. Both changes leave the original $\gamma_i$ fixed. We have obtained the free module
$$
 \mathcal K_d=\bigoplus_{j=0}^{\lfloor d/W\rfloor} v^j H_{d-Wj},
 \qquad H_r=\bigoplus_{i=0}^{r}\mathbb Z_{(p)}[i,r-i],
$$
modulo $(p-vJ)\mathcal K_d$. The operator $J$ lowers the index sum by $W=w(w+2)$. The relation matrix has diagonal $p$ and off-diagonal terms strictly increasing the power of $v$. Hence its cokernel has order
$$
 p^{\ \sum_{j\ge0}\max(d-Wj+1,0)} .
 \tag{7}
$$
The map $J:H_{r+W}\to H_r$ is onto. Indeed $J[i+P,j+w]$ has leading term $[i,j]$, and all remaining terms have smaller second index. Induction on $j$ gives the assertion. Thus the relation $vJ=p$ reduces every class to a linear combination of the $\gamma_i$.

### 4.4. Reading the coordinates

For $h\in H_r$ encode the basis symbol $[i,r-i]$ by $z^i$. Then
$$
 (Jh)(z)=z^{-P}(1-z^w)^w h(z)
$$
with the output truncated to powers $0,\ldots,r-W$. This follows by expanding $TU(T-U)^w$. In repeated applications, no discarded index can become valid again, since each of the two indices only decreases.

Fix $i$ and let $k=k_i$. We have $t_i\ge wk$. Indeed, writing $q_i=pu+r$, $0\le r<p$, gives $t_i=wu+\max(r-1,0)$. Also $0\le i-Pk\le d-Wk$. Define the functional on $\mathcal K_d$ by
$$
 \sum_j v^j h_j\ \longmapsto\
 \sum_{j=0}^k p^j [z^{i-Pk}]\,(1-z^w)^{t_i-wk}
                  (J^{k-j}h_j)(z)\pmod {p^{1+k}} .
$$
It kills $p-vJ$ by cancellation of consecutive terms, the last multiple being divisible by $p^{k+1}$. On $h_0$ it is exactly (4). To check the final multiplication by $(1-z^w)^{t_i-wk}$ write $i=wq_i+s$, $0\le s<w$. Its smallest requested input index is
$$
 i-Pk-w(t_i-wk)=i-wt_i-wk=w(u-k+\min(r,1))+s\ge0 .
$$
The largest is $i-Pk\le d-Wk$. Thus no discarded coefficient is used.

On the $\gamma_i$ the resulting system of coordinates is unit triangular before reducing each row. It is therefore onto the claimed direct sum. The number of indices with $k_i\ge j$ is $\max(d-Wj+1,0)$, by $Pj\le i\le d-wj$. Comparison with (7) proves injectivity and hence the coefficient lemma.

### 4.5. Keeping all Brown–Peterson coefficients

In fact the projection from the quotient in (1) to $E(a,b)$ is injective on the $\mathbb Z_{(p)}$-span of the $\gamma_i$ in the indicated degree. Here is the additional check.

Work over $S$ and give $v_j$ weight $p^j-1$. At each bounded total weight only finitely many variables occur. Sections 4.1 and 4.2 apply with $v_2,v_3,\ldots$ held fixed in the first change of variables. The solution $V$ for $v_1$ now satisfies $V(0,0,v_2,v_3,\ldots)=0$ in the variables $T,U$. In Section 4.3 replace $v_2 C$ by the series
$$
 C'=\sum_{h\ge1}a_{1+hp}(V,v_2,v_3,\ldots)
        \left(\frac{T^h-U^h}{T-U}\right)^p .
$$
The same mod-$p$ calculation gives $f(T)|_{v_1=V}=p B'-J C'$ with $B'$ of weight zero and constant coefficient $1$ in $T,U$. Each term of $C'$ has weight $w(1+hp)-wp(h-1)=W$. Its term constant in $T,U$ is $c_2v_2$ by (5). Hence $v=C'/B'$ gives the same triangular change of $v_2$, fixing $v_3,v_4,\ldots$. This step requires no divisibility by $v_2$.

The resulting relation $p-vJ$ preserves each monomial $\prod_{j\ge3}v_j^{\alpha_j}$. The corresponding summand is the preceding calculation with $d$ replaced by $d-\sum_{j\ge3}(p^j-1)\alpha_j$. Projection to $R$ selects the summand with all $\alpha_j=0$, since both changes commute with that projection. The $\gamma_i$ lie in this summand and were fixed by both changes. This proves the claim. In particular, for $(x+y)^{a+b-d}$ the projection loses no information. By (2) the same **vanishing criterion** holds for $F(x,y)^{a+b-d}$, even though the unit in (2) need not have its coefficients in $R$.

## 5. From the cyclic coordinates to an Euler class

By (2) and (3) we can test $(x+y)^{M-Q}$ in $E(m,b)$ instead of $F(x,y)^N$ in $E(m,m)$. Its coefficient at $\gamma_j=x^{m-j}y^{b-d+j}$ is $\binom{M-Q}{m-j}$. Applying (4) gives the integer
$$
 \sum_{r=0}^{t_i}(-1)^r\binom{t_i}{r}\binom{M-Q}{m-i+wr}.
 \tag{8}
$$
Here $wt_i\le i$ and all arguments of the second binomial lie in $[0,m]$. Reverse the order by $r\mapsto t_i-r$. Since $w$ is even, (8) is
$$
 (-1)^{t_i+m-i}[z^{m+wt_i-i}]\,(1-z)^{M-Q}(1-z^w)^{t_i}.
$$
The choice of $L$ in Section 3 gives $p^{1+\lfloor d/P\rfloor}\mid\binom Mj$ for $1\le j\le m$. Thus $(1-z)^M$ can be replaced by $1$ through degree $m$ modulo every $p^{1+k_i}$. The residue in (8) is precisely $(-1)^{t_i+m-i} C_i$ in the $i$th cyclic group.

Consequently the test is necessary and sufficient for nonvanishing of $F(x,y)^N$ **in the projected quotient** $E(m,m)$. For a direct finite check one can also use (8) with $N$ replacing $M-Q$ for all $i$, since this computes the coordinates of $(x+y)^N$ on the original product. The two families detect the same vanishing, without a claim of equality row by row.

By Section 4.5 and (1), success is equivalent to nonvanishing of this power in $BP^{2N}(X_m\times X_m)$. Complex conjugation on the first factor takes $\lambda_1$ to its dual and preserves nonvanishing. Thus, for the difference line $\eta=\lambda_1^\vee\otimes\lambda_2$, success is equivalent to
$$
 e=c_1^{BP}(\eta)^N\ne0 .
 \tag{9}
$$

## 6. Why the extra unit follows

Put $X=X_m$ and let
$$
 \pi:D=(S^{2Q-1}\times S^{2Q-1})/\Delta C_p\ \longrightarrow\ X\times X
$$
be the difference covering. It is a principal $C_p$-cover with deck generator acting by a primitive $p$th root on the second coordinate. A pair $[u,v]$ supplies a unit isomorphism $\mathbb C u\to\mathbb C v$ sending $u$ to $v$. Hence the covering is the reduction of the circle bundle of $\eta$ to these $p$ choices, and $\pi^*\eta$ is trivial.

Every local motion planner on $X$ yields a local section of $\pi$. Lift its path from a chosen lift of its initial point and take the pair of endpoints modulo the simultaneous group action. The result is independent of the lift, and continuity follows from local sections and continuous path lifting.

Suppose $T_p(m)\le k=2N$. A partition of unity subordinate to the $k+1$ planning domains and their local sections gives a $C_p$-equivariant map
$$
 D\longrightarrow Y=C_p^{*(k+1)} .
$$
Each weight is the corresponding partition function, with group label the displacement from the local section to the chosen point of $D$. A zero weight forgets its label. The action on $Y$ is free and $Y/C_p$ is a finite complex of dimension $k$. The cover $\pi$ is therefore pulled back from $\rho:Y\to Y/C_p$. In particular (9) is pulled back from the $N$th power of the corresponding first Chern class on $Y/C_p$.

**Transfer in the highest degree.** For a finite covering of a finite complex of dimension $k$ and a connective theory, transfer onto degree $k$ of the base is surjective. Here is a cellular justification. The degree $k$ group receives a surjection from cohomology relative to the $(k-1)$-skeleton by connectivity. On these relative groups each $k$-cell contributes the coefficient group in degree zero. The transfer adds the entries of its lifts, so choosing a single lift per cell gives a preimage. To see the relative transfer concretely, embed the sheets over the base into a trivial Euclidean bundle with pairwise disjoint small fibrewise balls. Such an embedding is obtained using a finite trivializing cover, its partition of unity and distinct sheet labels in separate coordinate blocks. Collapsing the complements of the balls defines the stable transfer and restricts to the corresponding collapse over the skeleton. Over each closed characteristic disk the cover is trivial, so the induced relative map is the sum over its sheets, with the orientation on each lift pulled up from the cell. This proves the assertion without a splitting assumption on the cohomology of the base.

Use naturality and the norm formula for finite covers, as in [Bakuradze and Priddy, §2 (iii) and (vi), pp. 475–476](https://msp.org/agt/2003/3-1/agt-v3-n1-p15-p.pdf#page=3). Surjectivity for $\rho$ and pullback imply $e=\operatorname{tr}_\pi(\alpha)$ for some $\alpha\in BP^{2N}(D)$. Each deck transformation of $\pi$ is homotopic to the identity by rotating the second sphere. Since $\pi^*\eta$ is trivial,
$$
 0=\pi^*e=\sum_{g\in C_p}g^*\alpha=p\alpha .
 \tag{10}
$$

**The group on the cover.** Over its first factor $X$, $D$ is the unit sphere bundle of $Q\lambda^\vee$ (the direct sum of $Q$ copies). The pair $[u,v]$ represents the unit linear map $\mathbb C u\to\mathbb C^Q$ sending $u$ to $v$. Since $2N\ge2Q>\dim X$ and $BP$ is connective, the two adjacent base groups in the Gysin sequence vanish, giving
$$
 BP^{2N}(D)\cong BP^{2N-2Q+1}(X).
$$
For odd $r$, the circle bundle sequence for $X$ identifies $BP^r(X)$ with the kernel of $[p]_F(x)$ on $BP^{r-1}(\mathbb CP^{Q-1})$. This kernel is exactly the coefficient multiples of $x^{Q-1}$. Indeed, for any lower initial exponent the initial coefficient of the product is $p$ times a nonzero coefficient in the torsion-free ring $S$. Hence
$$
 BP^{2N}(D)\cong S^{\,2N-4Q+2}=S^{-2(d+1)} .
$$
This group is torsion-free, even when it is nonzero. Equation (10) forces $\alpha=0$, contradicting (9). Thus $T_p(m)\ge 2N+1$, as claimed.

This reasoning proves the extra unit for this Euler obstruction. It gives no such implication for an arbitrary failure of an axial map detected by other methods.

## 7. Consequences and checks

**An infinite family.** Let $h\ge2$, $H=p^{h-1}$, $s=(H-1)/w$, $A=s+h$, $Q=p^A$, $m=Q-1$ and $d=(p+1)H-2$. Since $Q\ge p^2 H$ the hypotheses on $d$ hold. Take $i=pH-1=Ps+w$, so $t_i=H-1$ and $k_i=s$. In (8) **with $N=2Q-(p+1)H$ in place of $M-Q$**, the lower binomial indices, after replacing each index by its complement via binomial symmetry, are
$$
 Q-H-wj,\qquad 0\le j\le H-1 .
$$
Both summands in the addition to $N$ are of the form $Q-u,Q-v$ with $u,v>0$ and $u+v=(p+1)H<p^{h+1}$. They cause a carry at every modulus $p^{h+1},\ldots,p^A$, giving $s$ carries. For $j>0$ there is also a carry at modulus $H$, since $H\mid N$ and $H\nmid wj$. At $j=0$ the two deficits are $H,pH$. There are no carries through modulus $H$ and none at $pH$, since the second summand is divisible by $pH$. Thus by Kummer's theorem the endpoint term has valuation exactly $s$ and every other term has valuation at least $s+1$. This verifies nonvanishing directly on the original product, independently of Section 3.

In particular $T_p(Q-1)\ge4Q-2(p+1)H+1$. At $(p,h)=(5,2)$ this gives $T_5(124)\ge441$. The direct row at $i=24$ is $20\bmod25$, up to the overall reversal sign. This is a lower bound from this one method.

**The digit threshold.** Under the arithmetic hypotheses of [the digit calculation, Sections 1–3](minowa-digits-v46.md), that calculation gives $d_*=WK+w\gamma$ and $i_*=PK+w\gamma$ with $k_{i_*}=K$. Applying the theorem at that index yields
$$
 T_p(Q-1)\ge4Q-3-2d_*,\qquad
 T_p(Q)-T_p(Q-1)\le 2d_*+4 .
$$
Here $Q$ is a power of $p$, so $T_p(Q)=4Q+1$ by [Farber and Grant, Theorem 13](https://arxiv.org/pdf/0706.2497#page=8), subtracting one from their convention. The optimum concerns the powers of this Euler class in $BP$. Their vanishing alone implies neither existence of a planner nor existence of an axial map.

**Reproducible finite check.** The following Python 3 calculation compares the direct row (8) at exponent $N$ with the negative-power coefficient, up to the harmless reversal sign. It compares the existence of a detecting row, and checks the truncation bound in Section 4.4. With assertions enabled the output is `39375 1666875 29685` for the number of cases, rows and detected cases, respectively. This checks the finite arithmetic only.

```python
from math import comb

tests = hits = rows = 0
for p in (3, 5, 7, 11, 13):
    w = p - 1
    for m in range(1, 126):
        neg = [comb(m+j, j) for j in range(m+1)]
        for d in range(m):
            direct = [comb(2*m-d, j) for j in range(m+1)]
            found = [False, False]
            for i in range(d+1):
                q = i//w
                t = q-1-(q-1)//p
                k = min(i//(p*w), (d-i)//w)
                assert 0 <= i-p*w*k-w*(t-w*k) <= i-p*w*k <= d-(p*p-1)*k
                for side, values in enumerate((direct, neg)):
                    c = sum((-1)**r * comb(t, r) * values[m-i+w*r]
                            for r in range(t+1))
                    found[side] |= bool(c % p**(k+1))
                    if (p, m, d, i) == (5, 124, 28, 24):
                        assert c % 25 == 20
                rows += 1
            assert found[0] == found[1]
            tests += 1
            hits += found[0]
print(tests, rows, hits)
```
