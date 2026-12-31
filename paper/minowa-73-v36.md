# Bounded increments in Minowa’s Problem 7.3

**Paper argument, pending independent external review.** The Klein four group answers [Minowa, Problem 7.3](https://arxiv.org/pdf/2612.15373#page=19)
and [Kishimoto–Minowa, Problem 5.4](https://arxiv.org/pdf/2604.27514#page=12)
affirmatively. We prove a more general formula.

**Theorem.** Suppose a finite group $G$ contains two subgroups of the same
prime order that are not conjugate in $G$. For all $n\ge 1$ and $r\ge 2$,
$$
\mathrm{TC}_r(B_nG)=rn,\qquad
\alpha_G^{(r)}(t)=\lfloor t/r\rfloor .
$$

Here $E_nG=G^{*(n+1)}$ and $B_nG=E_nG/G$ are Milnor’s finite stages.
We use reduced sequential complexity, so a value of $m$ means that
$m+1$ open sets suffice for local sections of evaluation at $r$ equally
spaced times, and fewer do not. We write the counting variable explicitly
in the sequential version of [Minowa’s definition, §6 and §7](https://arxiv.org/pdf/2612.15373#page=16),
$$
\alpha_G^{(r)}(t)=\#\{k\ge 1\mid \mathrm{TC}_r(B_kG)\le t\}.
$$
The second formula follows immediately from the first. In particular
$\alpha_G=\alpha_G^{(2)}$ has increments in $\{0,1\}$, and $G$ has
infinite integral cohomological dimension because it has torsion.

For any such $G$, the space $X=B_nG$ is a connected finite CW complex
of dimension $n$. Hence $\mathrm{TC}_r(X)\le rn$ by
[Basabe–González–Rudyak–Tamaki, Theorem 3.9](https://arxiv.org/pdf/1009.1851#page=7).

## A direct proof for the Klein four group

Let $G=C_2\times C_2$. Pull the two coordinate classes in
$H^1(BG;\mathbb F_2)$ back to $a,b\in H^1(X;\mathbb F_2)$.
Use subscripts for the projections from $X^r$. Consider
$$
\left(\prod_{i=1}^{r-1}(a_i-a_r)^n\right)(b_r-b_1)^n.
$$
This is a product of $rn$ classes vanishing on the diagonal. Map
$(B_nC_2)^r$ into $X^r$ using the first coordinate subgroup in the
first $r-1$ factors and the second in the last. Since
$B_nC_2=\mathbb{RP}^n$, naturality pulls the product back to
$t_1^n\cdots t_r^n\ne 0$, where $t_i$ is the degree-one generator in
factor $i$. The lower bound in the same Theorem 3.9 gives the result.

## Proof for nonconjugate subgroups

Let $A,B\le G$ be the two subgroups of order $p$. Then
$A\cap gBg^{-1}=1$ for every $g\in G$, since a nonidentity element
would generate both subgroups. Set
$$
K=A^{r-1}\times B,\qquad Z=(B_nA)^{r-1}\times B_nB.
$$
The inclusions give a map $Z\to X^r$. Let $c:Z\to BK$ classify the
product principal $K$-cover $(E_nA)^{r-1}\times E_nB\to Z$.

Pull a planner domain back to $U\subset Z$. The planner gives homotopies
among the $r$ coordinate maps $U\to X$. After composition with $X\to BG$,
the images of each based loop are thus conjugate in $G$. By naturality,
these images are the coordinates of its $K$-monodromy, up to conjugation.
One lies in $B$ and the others in $A$ after choosing paths to the
basepoints in the respective subgroup spaces. All are therefore trivial.
This uses the maps to $BG$ even for $n=1$. The covering lifting criterion
gives sections on each path component of $U$, which are open by local
path connectedness.

If $rn$ domains sufficed, a subordinate partition of unity on $Z$ would
give a $K$-equivariant map from the total space of this cover to
$K^{*rn}$. Indeed, write each point as the local section times an element
of $K$ and use these elements as join vertices with the partition weights.
Consequently $c$ would factor up to homotopy through $B_{rn-1}K$,
forcing $c^*$ to vanish in degree $rn$.

For $H=A,B$, the group $H^n(BH;\mathbb F_p)$ is nonzero. The periodic
resolution of $C_p$ alternates generator minus identity with the norm,
both of which act by zero on $\mathbb F_p$. The map $B_nH\to BH$ induces
an injection in degree $n$ because its homotopy fiber $E_nH$ is
$(n-1)$-connected, as in
[Kishimoto–Minowa, Proposition 2.1 and Lemma 2.3](https://arxiv.org/pdf/2604.27514#page=3).
Under $BK\simeq (BA)^{r-1}\times BB$, the map $c$ is the product of
these classifying maps. By the Künneth theorem over $\mathbb F_p$,
the external product of nonzero degree-$n$ classes from the $r$ factors
has nonzero pullback in degree $rn$. This contradiction proves the theorem.

The subgroup argument adapts [Grant–Lupton–Oprea, Theorem 1.1 and §5](https://arxiv.org/pdf/1309.4192#page=13)
and [Farber–Oprea, Theorem 2.1 and §3.4](https://arxiv.org/pdf/1902.10696#page=3)
from $BG$ to finite stages by detecting the product cover in degree $rn$.
We make no priority claim. This proof does not address the lens-space
difference in [Problem 7.2](https://arxiv.org/pdf/2612.15373#page=19).
It gives the limit in Problem 7.6 only for the groups in the theorem.
