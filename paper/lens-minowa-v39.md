# A uniform bound for sequential growth at finite Milnor stages

**Paper proof for review, v39.** We use reduced sectional category. The
proof below uses published Brown–Peterson identities and proves the
comparison for the spaces used here. It does not assume the conditional
conclusion of the [earlier roadmap](lens-bp-roadmap-v36.md). There is
no claim of priority. Section 4 specifies the Lean coverage.

Let $G$ be a nontrivial finite group, $p$ the smallest prime dividing
$|G|$, $E_nG=G^{*(n+1)}$ and $B_nG=E_nG/G$. Put
$$
 T_r(n)=\mathrm{TC}_r(B_nG),\qquad
 \alpha_G^r(t)=\#\{n\ge1:T_r(n)\le t\}.
$$
We follow the variable stage index in
[Kishimoto–Minowa, §5, (5.1) and Problems 5.5–5.6](https://arxiv.org/pdf/2604.27514#page=12).
This reads the stage in the counting set of
[Minowa, Problem 7.6](https://arxiv.org/pdf/2612.15373#page=19)
as the variable being counted. For the trivial group the count is infinite.

**Theorem.** For all $n\ge1$ and $r\ge2$, set
$C_{p,r}=p^r-1+(p+1)p(p-1)$. Then
$$
 0\le rn-T_r(n)
 \le \min\{n,\ 2r+2C_{p,r}\lfloor\log_p n\rfloor\}. \tag{1}
$$
In particular $\alpha_G^r(t)=t/r+O_{p,r}(\log(2+t))$ for fixed $r$,
so the limit in Problem 7.6 is $1/r$. There is also a simultaneous bound
$$
 \limsup_{t\to\infty}\frac{(\log_p t)^2}{t}
 \sup_{r\ge2}\big(\alpha_G^r(t)-\lfloor t/r\rfloor\big)\le1. \tag{2}
$$

The proof tests on products of finite lens spaces. Only one exponent
is rounded to a multiple of a prime power. All but two lens factors
may use the maximum available odd dimension. For a related mod-two
criterion with a common side length see
[Davis, Theorems 1.1 and 2.1](https://arxiv.org/pdf/1801.06006#page=2).

## 1. Pulling planners back to cyclic covers

Choose $H=C_p\le G$, let $D=H^{r-1}$, and use the differences
$\delta(h)_i=h_i h_r^{-1}$ for $i<r$. For each $i$ take a finite
principal $H$-cover $\widetilde Z_i\to Z_i$ of finite complexes with
$\dim Z_i\le n$. Its total space maps $H$-equivariantly to $E_nG$
by extending over free cell orbits, since $E_nG$ is $(n-1)$-connected.
Let $Z=\prod Z_i$. We claim the classifying map
$$
 d:Z\longrightarrow BD
$$
of the product cover followed by $\delta$ factors up to homotopy through
$B_kD$ with $k=T_r(n)$.

Indeed a planner on $(B_nG)^r$ gives a local section of the covering
$(E_nG)^r/\Delta G$ by lifting its path and taking the orbit of the
evaluated tuple. This works also at $n=1$. Use left deck actions.
In coordinates given by choices of lifts of the input points the
fiber labels are $G^r/\Delta G$, with $H^r$ acting by left multiplication.
Explicitly write the evaluated lifts as $g_i^{-1}$ times the chosen
lifts. Changing the evaluated lift right-multiplies the tuple $(g_i)$
by one common element, while changing the chosen lifts by $h_i$ sends
$g_i$ to $h_i g_i$.

There is an $H^r$-map $G^r/\Delta G\to D$ with target action through
$\delta$. A stabilizer has all $h_i\in H$ conjugate in $G$, hence equal.
For a nonidentity element the conjugating element must normalize $H$,
and $N_G(H)/C_G(H)$ has order dividing both $|G|$ and $p-1$. See
[Minowa, Lemma 6.9](https://arxiv.org/pdf/2612.15373#page=18).
Each stabilizer thus lies in $\ker\delta$, so choose one value per
orbit and extend equivariantly. If $f$ is the resulting map and
$z=(z_i)$ the chosen tuple of lifts in the $H$-covers, the section
is $f((g_i)\Delta G)^{-1}\cdot[z]$ in the difference cover
$(\prod_i\widetilde Z_i)/\ker\delta$.
Changing the lifts by $h$ multiplies both $f$ and $[z]$ by
$\delta(h)$, so this expression is independent of the choices.
A subordinate partition of unity gives the classifying factorization
through the quotient of the $(k+1)$-fold join of $D$. This extends the
two-input comparison of [Kishimoto–Minowa, Proposition 3.8](https://arxiv.org/pdf/2604.27514#page=7).

In particular $T_r(n)\ge(r-1)n$. Take $Z_i=B_nH$ for $i<r$ and
the last base a point. The product of the degree-$n$ generators of
the $r-1$ factors of $BD$ over $\mathbb F_p$ pulls back nontrivially.
Indeed $H^n(BH;\mathbb F_p)\ne0$ by the periodic cyclic resolution
and $B_nH\to BH$ is an $n$-equivalence, hence injective on cohomology
in degree $n$. See [Kishimoto–Minowa, proof of Proposition 2.1](https://arxiv.org/pdf/2604.27514#page=3).
The upper bound $T_r(n)\le rn$ follows by dimension.

## 2. A test with one rounded exponent

Write $w_i=(p-1)p^{i-1}$ and $W=\sum_{i=1}^r w_i=p^r-1$.
Let $B=\lfloor(n-1)/2\rfloor$. Suppose $A,b\ge1$, set
$s=\nu_p\binom{A+b}{b}$, and take a power $M$ of $p$ satisfying
$$
 M\mid A,\qquad M>s w_2,\qquad
 (b\bmod M)+s w_2<M .
$$
Use the indices
$$
 m_r=A+s w_1,\qquad m_1=b+s w_2,\qquad
 m_i=B\quad(2\le i<r).
$$
Assume $m_r,m_1\le B$ and $B\ge s w_{i+1}$ for $2\le i<r$.
Our test gives
$$
 T_r(n)\ge 2J,\qquad
 J=A+b+\sum_{2\le i<r}(B-s w_{i+1}). \tag{3}
$$

Take $Z_i=S^{2m_i+1}/H$ with its scalar cover. Use the standard
$p$-local complex orientation of $BP$ and write $X_i$ for the pullback
of the cyclic character class $x\in BP^2(BH)$. The cap and external
products below use homotopy-associative, homotopy-commutative
multiplication, available at every prime. See
[Basterra–Mandell, Theorem 1.1](https://arxiv.org/pdf/1101.0023#page=1).
Put
$$
 P=(X_1-X_r)^{A+b}
       \prod_{2\le i<r}(X_i-X_r)^{B-s w_{i+1}}.
$$
The formal difference $F(X_i,[-1]_F X_r)$ is $X_i-X_r$ times a power
series of constant term one, by substitution $X_i=X_r$ and the linear
term. This series evaluates to a unit on the finite complex $Z$ by
nilpotence of the positive-degree variables. Thus nonvanishing of $P$
implies the product of the same powers of the coordinate Chern classes
of $BD$ pulls back nontrivially. Section 1 then proves (3), since
connective $BP$ has $BP^{2J}(B_kD)=0$ if $k<2J$.

**The homology calculation.** Use
[Johnson–Wilson, (2.4)–(2.15)](https://math.jhu.edu/~wsw/papers2/math/25-BP-p-groups-J5W-1985.pdf#page=5)
with generators $z_i\in\widetilde{BP}_{2i-1}(BH)$, $z_i=0$ for
$i\le0$, and $x\cap z_{i+1}=z_i$. Each $z_{m_i+1}$ lifts to $Z_i$.
Indeed $Z_i$ is the $(2m_i+1)$-skeleton of the infinite lens model
of $BH$ as in [Kishimoto–Minowa, §4](https://arxiv.org/pdf/2604.27514#page=10).
Attaching only cells in dimensions $\ge2m_i+2$ leaves relative
$BP$ homology zero through degree $2m_i+1$ by connectivity, first on
finite skeleta and then by the homology colimit.

Cap $P$ with the external product of these lifts, push to $(BH)^r$,
and collapse the fat wedge. By the cap-product formula a monomial of
exponents $a_i$ contributes its coefficient times the external-product
image of
$$
 [1+e_1,\ldots,1+e_r]=\bigotimes_i z_{1+e_i},\qquad e_i=m_i-a_i .
$$
Every Chern class is even, and the resulting individual homology
degrees are odd with zero coefficient summand. Thus a negative $e_i$
kills the term. We only use the external product homomorphism, with
no Künneth isomorphism or injectivity assumption.

For a surviving term write $a_1=b+q$ and
$a_i=B-s w_{i+1}-h_i$ with $h_i\ge0$ for $2\le i<r$. Then
$$
 e_1=s w_2-q,\qquad
 e_r=s w_1+q-\sum h_i,\qquad e_i=s w_{i+1}+h_i .
$$
In particular $-s w_1\le q\le s w_2$. We use the dimension vanishing
of [Johnson–Wilson–Yan, Lemma 2.4](https://math.jhu.edu/~wsw/papers2/math/27-p-group-2-J6WYan1-1994.pdf#page=4)
at $v_0=p$. In a tensor of length $l$ the power $p^t$ kills a term
if $\sum e_i<t(p^l-1)$, since its dimension is $l+2\sum e_i$.
Only lengths one and two are needed to discard terms.

* For $q>0$ the quotient of $\binom{A+b}{b+q}$ by the central choice
  $\binom{A+b}{b}$ is $A(A-1)\cdots(A-q+1)/((b+1)\cdots(b+q))$.
  Write $M=p^u$. The numerator has valuation at least
  $u+\nu_p((q-1)!)$. The denominator avoids multiples of $M$ and
  has at most $1+\lfloor(q-1)/p^i\rfloor$ multiples of $p^i$ for
  $1\le i<u$. Thus the coefficient has valuation at least $s+1$.
  This kills the tensor on factors $1,r$ alone since
  $e_1+e_r\le s(p^2-1)$.
* For $q=-h<0$ the quotient is
  $\binom{b}{h}/\binom{A+h}{h}$. The denominator is a unit at $p$
  because $h<M$ and $M\mid A$. Thus the coefficient is divisible by
  $p^s$. This also holds for $q=0$. Unless $q=0$ and every $h_i=0$,
  we have $e_r<s(p-1)$, so the last factor alone is killed.

In the unique remaining term the coefficient is $p^s$ times a unit.
Reorder the tensor factors as $r,1,2,\ldots,r-1$.
[Johnson–Wilson–Yan, Corollary 2.9](https://math.jhu.edu/~wsw/papers2/math/27-p-group-2-J6WYan1-1994.pdf#page=7)
gives $p^s[1+s w_1,\ldots,1+s w_r]=\pm v_r^s[1,\ldots,1]$,
also immediate for $s=0$. The image of the bottom tensor is the
toral class with annihilator $(p,v_1,\ldots,v_{r-1})$. We use the
Conner–Floyd theorem as proved by Ravenel–Wilson and by Mitchell,
as recorded in [Johnson–Wilson–Yan, p. 122, immediately before
Corollary 2.9](https://math.jhu.edu/~wsw/papers2/math/27-p-group-2-J6WYan1-1994.pdf#page=6).
See also [Johnson–Wilson, Theorem 1.1](https://math.jhu.edu/~wsw/papers2/math/25-BP-p-groups-J5W-1985.pdf#page=3).
The [correction on p. 119](https://math.jhu.edu/~wsw/papers2/math/27-p-group-2-J6WYan1-1994.pdf#page=3)
concerns an attempted alternative proof in Section 6 of the earlier
paper. Our argument uses the established annihilator theorem directly.
The toral class therefore survives multiplication by $v_r^s$. This
proves (3) including $p=2$.

## 3. Choice of parameters and the counting estimate

Put $L=\lfloor\log_p n\rfloor$ and $C=C_{p,r}$. If $B\le CL$,
the already proved bound $rn-T_r(n)\le n\le2CL+2$ suffices.
Otherwise let $M$ be the least power of $p$ strictly above $w_2 L$ and set
$$
 A=M\left\lfloor\frac{B-w_1L}{M}\right\rfloor,\quad
 b_0=B-w_2L,\quad
 b=\min\{b_0,\ M(\lfloor b_0/M\rfloor+1)-1-w_2L\}.
$$
The second choice only backs away from the next multiple of $M$ when
necessary. Writing $b_0=Mh+u$ with $0\le u<M$ gives
$b=Mh+\min(u,M-1-w_2L)$ in the same block. Hence $B-b\le2w_2 L$
and $(b\bmod M)+w_2L<M$.
For $L\ge1$ we have $M\le p w_2L$ and $B-A\le w_1 L+M-1$.
If $L=0$ then $M=1$ and $A=b=B$. Thus $A,b\ge1$. The factorial
valuation formula gives $s\le L$ since $A+b\le2B<n$. All hypotheses
of (3) hold, and
$$
 rB-J\le (w_1+2w_2+W-w_1-w_2)L+M-1
 \le CL .
$$
As $n-2B\le2$, (1) follows.

For $t\ge1$ any counted stage has $n\le t/(r-1)\le t$. Therefore
$$
 0\le\alpha_G^r(t)-\lfloor t/r\rfloor
 \le 1+\min\left\{\frac{t}{r(r-1)},\
             2+\frac{2C_{p,r}}r\lfloor\log_p t\rfloor\right\}.
$$
For sufficiently large $t$ let $z=\log_p t$ and $R=z-4\log_p z$.
When $r\le R$, the second estimate is $O_p(1+t/z^3)$ since
$p^r\le t/z^4$ and $C_{p,r}=O_p(p^r)$. Otherwise use the first
estimate with $r(r-1)\ge R(R-1)$ and $R(R-1)/z^2\to1$.
This proves (2) without monotonicity assumptions.

**Scope.** The comparison and detection above are proved for the
specified finite groups, with no additional topological hypothesis.
For fixed $p$, (2) is uniform over the group order and
the number of inputs. They do not imply bounded increments of the
counting function.

## 4. What the machine proof uses

The input `Test` in [LensBPTest42](../lean/GrossCrossings/Directional/LensBPTest42.lean)
is (3) with $M=p^u$. To see how it supplies
[`Detects`](../lean/GrossCrossings/Directional/LensMilnor39.lean), put
$b=A$ in (3). Then $s=\nu_p\binom{2A}{A}$, $b\bmod M=0$ and
$s w_2\le sW<M$. The box inequalities in `Detects` give
$B\ge A+s w_{i+1}$ for $0\le i<r$. Thus every summand with $2\le i<r$
is at least $A$, and $J\ge2A+(r-2)A=rA$. For $r=2$ the sum is empty.
The positive-stage dimension bounds $n\le T_r(n)\le rn$ and `Test`
therefore imply the fixed-$r$ limit in Lean, without monotonicity.

The [fusion](../lean/GrossCrossings/Directional/LensFusion40.lean)
and [orbit-label](../lean/GrossCrossings/Directional/LensOrbit40.lean)
arguments in Section 1 also have finite-group proofs in Lean. The
topological interpretation, BP nonvanishing in (3) and the stronger
uniform estimate (2) are paper arguments. The
[integer checks](check-lens-minowa-v39.mjs) test the valuation and
rounding steps only.
