# The common-plane bound in Lemma 3.1

Let $p>5$ be prime, and let $R_1,R_2$ represent distinct conjugacy classes of maximal orders in the rational quaternion algebra $B$ ramified at $p$ and $\infty$. Write $L_i=\{2x-\operatorname{trd}(x):x\in R_i\}$ and use $(v,w)=\operatorname{trd}(v\bar w)/2$, so $(v,v)=N(v)$ is the reduced norm. Suppose that each $L_i$ contains an isometric copy of the same rank-two lattice $P$, saturated in each ambient lattice (the quotient by $P$ is torsion-free). Then the Gram determinant $\Delta$ of $P$ satisfies $\Delta\ge24p$. The following reconstruction gives an index calculation for the step that exchanges the two possible local maximal orders. [Manuscript, Lemma 3.1, fixed source](https://github.com/sugish/gross-lattice-crossings/blob/914f6a12cacd709e932bd2a7d80826f69b2f6351/paper/recognition/sharp-recognition.tex#L229-L322)

## From the Gram matrix to an order index

Choose corresponding bases $v,w$ in the two copies. Put $d=N(v)$, $e=N(w)$, $t=(v,w)$ and $\Delta=de-t^2>0$. If $v=2x-\operatorname{trd}(x)$, then $d=4N(x)-\operatorname{trd}(x)^2$. Thus $\epsilon=d\bmod 2\in\{0,1\}$ has the parity of $\operatorname{trd}(x)$, and $a=(v+\epsilon)/2$ belongs to $R_i$. Define $\eta=e\bmod 2$ and $b=(w+\eta)/2$ in the same way.

The reduced traces of $a,b$ are $\epsilon,\eta$ and their norms are $(d+\epsilon^2)/4,(e+\eta^2)/4$. The mixed relation is

$$
ab+ba=\eta a+\epsilon b-(t+\epsilon\eta)/2,\qquad
t=\epsilon\eta-2\operatorname{trd}(ab).
$$

These integral relations reduce all words in $a,b$ to the span of $1,a,b,ab$. To check independence and the index, start with $1,v,w,vw+t$. The last vector is pure, perpendicular to $v,w$, and has norm $\Delta$. The norm Gram determinant on this basis is $\Delta^2$. The change of basis to $1,a,b,ab$ has determinant $1/16$. In rank four the reduced discriminant of an order is four times the square root of its norm Gram determinant, so for $S=\mathbb Z[a,b]$ we obtain

$$
\operatorname{discrd}(S)=\Delta/4,\qquad
[R_i:S]=\Delta/(4p)=k.
$$

The two sets of generators have the same multiplication table. Their identification extends to a rational algebra isomorphism, which is inner by Skolem–Noether. After conjugating one realization, both maximal orders therefore contain the same $a,b,S$. If $k=1$, they coincide.

## Which local maximal orders survive saturation?

For $k=2,3,4,5$ write $k=\ell^s$. Since $p>5$, $B$ splits at $\ell$, and both maximal orders coincide with $S$ at every other finite prime. Put $A=\mathbb Z_\ell$ and choose coordinates in one maximal order with completion $M_2(A)$. Each of the two embeddings has saturated span $\mathbb Z1+\mathbb Za+\mathbb Zb$, since $R_i/\mathbb Z\simeq L_i$ takes $a,b$ to $v,w$. Consequently the image $D$ of $S_\ell$ modulo $\ell$ in either maximal order has dimension at least three. Its dimension is exactly three since $\ell\mid [R_i:S]$.

The trace pairing $\operatorname{tr}(XY)$ on $M_2(\mathbb F_\ell)$ is nondegenerate, including for $\ell=2$ (the matrix units pair with their transposes). The line $D^\perp=\mathbb F_\ell g$ is stable under left multiplication by $D$. An invertible $g$ would give $\dim(Dg)=3$, so $g$ has rank one. Its image is a line preserved by $D$. Dimension now identifies $D$ with the full upper triangular algebra in an adapted basis.

Lift a matrix with diagonal entries $0,1$ and zero off-diagonal entries from $D$ to $S_\ell$. Its characteristic polynomial has two distinct simple roots modulo $\ell$, even at $\ell=2$. Lifting these roots gives complementary rank-one idempotents in $S_\ell$. They separate the two diagonal entries and the two off-diagonal ideals. The index forces the off-diagonal exponents to sum to $s$. The triangular reduction forces one exponent to vanish. Interchanging coordinates if necessary gives

$$
S_\ell=\begin{pmatrix}A&A\\ \ell^s A&A\end{pmatrix}.
$$

Every local maximal overorder is $\operatorname{End}_A(\Lambda)$ for an $S_\ell$-stable lattice, up to homothety. The idempotents split $\Lambda$ along the two coordinate axes, so the possibilities are $\Lambda_i=Ae_1+\ell^iAe_2$, $0\le i\le s$. In the basis of $\Lambda_i$ the off-diagonal ideals have exponents $i,s-i$. At an interior lattice the reduction of $S_\ell$ therefore has dimension two. Saturation in **each** realization restricts both orders to the endpoints. For $k=4$ this explicitly excludes the middle lattice $\Lambda_1$. [Voight, *Quaternion Algebras*, §§23.4–23.5](https://link.springer.com/chapter/10.1007/978-3-030-56694-4_23)

## One rational element exchanges the endpoints

Take $c=ab-ba=(vw+t)/2$. It has $N(c)=kp$ and $c^2=-kp$. It anticommutes with $v,w$, so conjugation sends $a,b$ to $\epsilon-a,\eta-b$ and normalizes $S$. In the displayed local matrix model the two diagonal entries of a commutator lie in $\ell^s A$ (only the off-diagonal products survive). Its lower-left entry also lies in $\ell^s A$. Hence

$$
c\Lambda_0\subseteq\Lambda_s,\qquad
[\Lambda_0:c\Lambda_0]=\ell^{v_\ell(N(c))}=\ell^s=[\Lambda_0:\Lambda_s].
$$

The inclusion is equality. Applying $c$ a second time gives $-kp\Lambda_0$, homothetic to $\Lambda_0$, so $c$ exchanges the endpoint orders. If the two local choices agree, all completions agree and the global orders are equal. If the choices differ, the same rational element $c$ sends one order to the other at $\ell$ and preserves $S_q$ at every $q\ne\ell$. An order is the intersection in $B$ of its finite localizations, so in this case the two global orders are conjugate. Both possibilities contradict the hypothesis on their types. This exhausts $k<6$ and proves the bound.
