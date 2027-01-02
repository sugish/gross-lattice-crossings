# Motion planning on weighted lens spaces with a stationary diagonal

**Review draft.** This is a paper argument. The [earlier two-point argument](lens-diagonal-v38.md#2-cancelling-the-two-axis-degrees) proved $D=\mathrm{TC}$ for the scalar action. This note constructs stationary rules for weighted actions and compares two further invariants. No Lean verification of the result below or claim of priority is implied.

Let $G=C_N$ be the $N$th roots of unity, $N\ge2$. Set $d=2m+1$ with $m\ge1$. On the unit sphere $S^d\subset\mathbb C^{m+1}$ take
$$
R_u(z_0,\ldots,z_m)=(u^{w_0}z_0,\ldots,u^{w_m}z_m),
\qquad \gcd(w_i,N)=1.
$$
Write $X=S^d/G$ and $Y=X^2/\Delta X$. The diagonal is a closed smooth submanifold, so $Y$ represents the homotopy cofiber of the diagonal. Use reduced invariants throughout. A bound of $j$ allows $j+1$ open sets. For monoidal complexity each open set must contain the entire diagonal and its rule must be stationary there, as in [Carrasquel-Vera, García-Calcines and Vandembroucq, Definition 6](https://arxiv.org/pdf/1403.8089#page=4).

**Theorem.** The following four numbers agree and depend only on $d,N$.
$$
D(X)=\operatorname{secat}\big((S^d\times S^d)/\Delta G\to X^2\big)
=\mathrm{TC}(X)=\mathrm{TC}^{M}(X)=\operatorname{cat}(Y).
$$

**Where the comparison is tight.** [Farber, Grant, Lupton and Oprea, Proposition 2.2](https://arxiv.org/pdf/1807.03994#page=3) and [Proposition 2.6](https://arxiv.org/pdf/1807.03994#page=5) give the covering interpretation and comparison under maps inducing fundamental group isomorphisms. Weight independence for $D$ follows immediately from maps in both directions. [Espinosa Baro, Farber, Mescher and Oprea, Theorem 7.10](https://d-nb.info/1354566998/34#page=47) applies with two inputs and $k=d+1$, since the universal cover is $(d-1)$-connected. Thus $D>d$ already gives $\mathrm{TC}=D$. At $D=d$ that comparison permits $\mathrm{TC}=d+1$. See also [Minowa, Lemma 6.7](https://arxiv.org/pdf/2612.15373#page=17) for prime order. [García-Calcines and Vandembroucq, Theorem 11](https://arxiv.org/pdf/1106.4943#page=16) treats the cofiber equality for real projective spaces and standard odd-order lens spaces outside the common-prime-power case. The construction here uses the same number of domains as the covering even at $D=d$ and fixes the diagonal throughout each motion.

## 1. Labels and the common lower bound

Put $J_j=G^{*(j+1)}$, the join of $j+1$ copies of the discrete group with left translation in every factor. The inequality $D(X)\le j$ is equivalent to a continuous map
$$
H:S^d\times S^d\longrightarrow J_j,\qquad H(R_a x,R_b y)=a^{-1}b H(x,y).
$$
Indeed, relative to a local section of the covering write the simultaneous orbit of $(x,y)$ as that section translated in the second coordinate by $g$. The label $g$ transforms by $a^{-1}b$. A subordinate partition of unity supplies the join weights. Conversely a positive weight and its label $g$ give the local section represented by $(x,R_{g^{-1}}y)$. The label is locally constant wherever its weight is positive.

For two weight systems $w,w'$ take positive integers $r_i$ satisfying $w_i r_i\equiv w_i'\pmod N$. Normalizing $(z_i^{r_i})_i$ gives an equivariant map between the spheres. Precompose in both arguments, then reverse the roles of the weights. Thus the least $j$ is common to all actions. From now on fix $j=D(X)$ and index the join factors from $1$ to $j+1$. We can choose a witnessing map $H$ for the scalar action first.

We have $j\ge d$. On the second axis the label map is equivariant from the scalar sphere to $J_j$. Thus the classifying map of its covering factors up to homotopy through $J_j/G$, a $j$-dimensional complex. For the scalar space the classifying map is the inclusion of the $d$-skeleton into the infinite lens space. Its pullback in degree $d$ with coefficients $\mathbb Z/N$ is nonzero, since the cellular differentials before reduction alternate between zero and multiplication by $N$.

## 2. Normalize the labels on the diagonal

Fix $g_0\ne 1$ in $G$. We will arrange that
$$
H(x,R_u x)=\text{the vertex labelled }u g_0\text{ in the first factor}. \tag{1}
$$
The offset $g_0$ keeps the label away from the value that could make a chord vanish. It also lets us undo the motion of every lifted diagonal by the same linear operator. It suffices to arrange (1) on the scalar sphere, since precomposition by the coordinate powers preserves (1).

The join is $(j-1)$-connected. When $j>d$, the diagonal restriction descends to a nullhomotopic map $S^d/G\to J_j$. For $j=d$ we first change the map. Choose equivariant maps $J_d\to S^d$ and $S^d\to J_d$. Both sources are free $d$-dimensional $G$-CW complexes and both targets are $(d-1)$-connected. Extend one orbit of cells at a time. No inverse relation is required.

Compose $H$ with the first map to get $F$. Let $\alpha,\beta$ denote the degrees of $F$ on the two axes. The diagonal map $x\mapsto F(x,x)$ factors through $S^d/G$ and has degree $\alpha+\beta$ by the two summands of the top class pulled back to the product in degree $d$. Consequently $\alpha+\beta=Nq$ for some integer $q$. Fix $x_0$. The map $\phi(y)=F(x_0,y)$ is equivariant and has degree $\beta$. There is also an equivariant self-map $\psi$ of degree $\beta-Nq=-\alpha$. To see this, take a closed ball whose $N$ translates are disjoint. On the ball precompose $\phi$ with a radial collapse, fixed on its boundary, to make it constant on a smaller ball. On that smaller ball insert a map of degree $-q$ from the ball modulo its boundary to the sphere, based at the constant value. Transport the change by the group. The collapse is homotopic to the identity relative to the boundary and the local degree increments add, all with the same sign since the actions preserve orientation.

Now $F(\phi(x),\psi(y))$ has axis degrees $\alpha\beta,-\alpha\beta$. Its diagonal has degree zero. The descended diagonal also has degree zero since the covering has degree $N$. By the Hopf degree theorem it is nullhomotopic. Compose back into $J_d$. In either dimension range we have a difference-equivariant map, still denoted by $H$, and a homotopy $L([x],s)$ from $H(x,x)$ to the first vertex $g_0$.

For clarity, extend this homotopy at its endpoint as follows. Choose $0<\epsilon<1$ smaller than half the minimum separation of distinct translates of a unit vector for the scalar action. In a tube $\rho=\|y-u x\|\le\epsilon$ the label $u$ is unique. Set $\nu(v)=v/\|v\|$. Replace $H$ there by
$$
\begin{cases}
uL([x],1-2\rho/\epsilon), &0\le\rho\le\epsilon/2,\\
H(x,\nu(s y+(1-s)u x)),\quad s=2\rho/\epsilon-1, &\epsilon/2\le\rho\le\epsilon .
\end{cases}
$$
The vectors being interpolated cannot be opposite. The formulas agree at the middle and match the original map on the outer boundary. Under $(a,b)$ the tube label becomes $a^{-1}bu$ and the distance is unchanged. This proves (1).

## 3. A corrected chord for arbitrary weights

Return to the weighted action. On a domain with positive join weight write $g$ for its label and put
$$
B_t=(1-t)I-tR_{g_0^{-1}},\qquad
P(x,y,t)=\nu\!\left(B_t^{-1}\big((1-t)x-tR_{g^{-1}}y\big)\right).
$$
A nonzero kernel vector for $B_t$ would force $t=1/2$ by norms and give a nonzero fixed vector of $R_{g_0^{-1}}$, violating freeness. The vector in parentheses can vanish only if $t=1/2$ and $y=R_gx$. But at that pair the sole positive label is $gg_0\ne g$ by (1). In particular the entire expression is continuous on its domain. The matrix inverse corrects both phase and size in each coordinate.

On replacing the lifts by $(R_a x,R_b y)$ the label becomes $a^{-1}bg$ and the path becomes $R_aP$, by commutativity. The open quotient map on the product of spheres, also after taking its product with the time interval, therefore gives continuous paths downstairs. The endpoints upstairs are $x$ and $R_{g_0g^{-1}}y$. For $y=R_u x$ the label is $ug_0$, so the vector inside the inverse is exactly $B_t x$. Thus the projected rule is stationary on the diagonal.

Let $\lambda_i$ be the join weights downstairs and $\epsilon'=1/(j+2)$. The sets $V_i=\{\lambda_i>\epsilon'\}$ cover. Only the first meets the diagonal, which it contains. The open set $W=\{\lambda_1>1-\epsilon'\}$ contains the diagonal and is disjoint from every other $V_i$. Enlarge each of the other sets to $V_i\cup W$ and use the first rule on $W$. These are disjoint gluings. This gives $\mathrm{TC}^M\le j$ under the full diagonal convention. Path lifting gives $D\le\mathrm{TC}$, and $\mathrm{TC}\le\mathrm{TC}^M$ by definition.

Each original $V_i$ is saturated for the collapse $Q:X^2\to Y$. If $s_i$ is its path rule, the homotopy $Q(x,s_i(x,y,1-t))$ descends to $Q(V_i)$ and contracts its inclusion in $Y$ to the collapsed point. Indeed it fixes the collapsed point whenever present and the restricted quotient remains a quotient after taking the product with the locally compact interval. Thus $\operatorname{cat}(Y)\le j$.

Conversely (1) makes the orbit map $X^2\to J_j/G$ constant on the diagonal. It factors through $Y$. The original covering is its pullback of $J_j\to J_j/G$, since the map on the simultaneous orbit represented by $(x,y)$ sends it to $H(x,y)$ and is a bijection on each fiber. Each categorical open set in $Y$ consequently pulls back to a domain with a section. This gives $D(X)\le\operatorname{cat}(Y)$. Since $j=D(X)$, all four numbers agree.

The argument uses free actions and two inputs. It does not compute the common value for every $d,N$, or establish the monoidal comparison for arbitrary spaces.
