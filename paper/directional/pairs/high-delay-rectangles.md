# Repeated neighbours in the original rows

Use the notation of [the translation estimate](high-delay-shifts.md),
but now **every translation is zero**. Put $Q=P^{1/2}$,
$H=P^{0.249875}$, $J_0=P^{0.24975}$, $T=P^{0.250125}$,
$P^{0.3754}\le U\le\sqrt{2P}$, $V=P/U$, $X=U/T$ and $Y=V/T$.
Write $A_r(u,v)$ for the nonnegative contribution of row $r$
to $a_{uv}$ before the factor $P/\mathcal M$, restricting to
$(uv,q)=1$. The discarded mass saves a power by
[the nonunit estimate](strip-balanced-characters.md#1-a-projection-identity).
The support gives $U\le u<2U$, $V/2\le v\le2V$ in our block.

**Proposition.** Fix a row with modulus $q$. The number of ordered
quadruples $u_1\ne u_2$, $v_1\ne v_2$ with all four entries
$A_r(u_i,v_j)>0$ is
$$
 \ll P^{o(1)}\left(J_0^2+\frac UQ J_0 H\right)
 \ll M_r P^{o(1)} .                                           \tag{1}
$$
This includes arbitrary odd prime powers and composite moduli.
Thus in a squared column sum for the full sequence we may discard
same-row pairs having a second common neighbour. This leaves
same-row pairs with exactly one common neighbour and correlations
across different rows.

## 1. A multiplicative and an additive identity

Each corner has a unique input $j_{ij}$ with
$$
 u_i v_j\equiv-4j_{ij}^2\bmod q,\qquad 4H<j_{ij}<5H,
 \qquad C_r(j_{ij})=1 .
$$
Indeed $100H^2=o(q)$, and all four inputs are units. The two
diagonal products satisfy
$$
               j_{12}j_{21}\equiv \zeta j_{11}j_{22}\bmod q,
                      \qquad \zeta^2\equiv1\bmod q.
$$
There are $2^{\omega(q)}$ choices for $\zeta$ by CRT and simple
lifting at odd primes. Given $j_{11},j_{22}$ and this root, the
positive integer product on the left is fixed if it occurs, since
it is less than $q$. Thus there are $P^{o(1)}$ choices of
$(j_{12},j_{21})$. We need no choice of a global sign.

Set $h=u_2-u_1$, $z=v_2-v_1$. The common window has length
$O(QH)$, so $|h|\ll X$, $|z|\ll Y$. The alternating sum of the
four congruences now gives an equality **in the integers**,
$$
        hz=-4(j_{11}^2-j_{12}^2-j_{21}^2+j_{22}^2),             \tag{2}
$$
as both sides are $O(H^2)=o(q)$ by $XY=H^2$. The left side is
nonzero. The four inputs therefore give only $P^{o(1)}$ choices
of the two differences by divisor counting.

## 2. Counting the positions

Put $D=(q,h,z)$. The residues $u_1z,hv_1,u_1v_1$ are all fixed
modulo $q$. Multiplying the middle one by $u_1$ and using the last
one determines $u_1$ modulo $q/(q,h)$ because $v_1$ is a unit.
The first one determines it modulo $q/(q,z)$. Their least common
multiple is $q/D$. Thus there are $O(1+UD/q)$ choices of $u_1$.
For each, $v_1$ is determined modulo $q$ by $u_1v_1$, and its
window has length $O(Y)=o(q)$.

We have $D\ll X\ll H$ and $D\mid j_{11}^2-j_{22}^2$ since the
diagonal products agree modulo $D$. Summing the term with $D$
over the two inputs is bounded, up to $P^{o(1)}$, by
$$
 \sum_{\substack{d\mid q\\d\ll X}}d
 \sum_{\substack{j_{11}\ \mathrm{allowed}\\(j_{11},q)=1}}
 \#\{4H<j_{22}<5H:j_{22}^2\equiv j_{11}^2\bmod d\}
 \ll P^{o(1)} J_0 H.
$$
Here each count is at most $2^{\omega(d)}(1+H/d)$ and there are
$O(J_0)$ allowed inputs. This proves (1).

## 3. Exact scope in the bilinear problem

Define $B_r(u,v)$ by the corresponding summand of $b_{uv}$ before
normalization, with no unit restriction, and $G_r=A_r-B_r$.
For fixed $|\alpha_u|\le1$, Cauchy in $v$ reduces the bilinear
estimate to bounding the squared column sum
$$
 \mathcal E=\sum_v\left|\sum_{r,u}\alpha_u G_r(u,v)\right|^2.
$$
For example $\mathcal E=o(\mathcal M^2/(V\log^2 P))$ would suffice
for $o(P/\log P)$ in this block with $|\beta_v|\le1$.
Write $d_r(u,u')$ for the number of $v$ with both $A_r(u,v)$ and
$A_r(u',v)$ positive. Then
$$
\begin{aligned}
 \mathcal E
 &=\sum_{r\ne s}\sum_{u,u',v}
       \alpha_u\overline{\alpha_{u'}}G_r(u,v)G_s(u',v)\\
 &\quad+\sum_r
   \sum_{\substack{u\ne u'\\ d_r(u,u')=1}}
     \alpha_u\overline{\alpha_{u'}}\sum_v A_r(u,v) A_r(u',v)
   +O(\mathcal M P^{o(1)}).                                  \tag{3}
\end{aligned}
$$
Indeed there are $O(M_rP^{o(1)})$ positive entries per row,
each $O(1)$ by uniqueness of $j$, counting the factorizations
of the original inputs. This treats $u=u'$ in the same-row $A_r$
term. For distinct $u,u'$ and $d_r\ge2$ use
$d_r\le d_r(d_r-1)$ and apply (1). The $B_r$ entries in any one
column sum to $O(XJ_0/Q)=o(1)$, by the window and the definition
of $b$. Their total over the block is $O(UYJ_0/Q)=O(M_r)$.
This treats all same-row terms involving $B_r$.

After Cauchy and normalization the error in (3) costs at most
$P^{1+o(1)}\sqrt{V/\mathcal M}\le P^{1-0.0000125+o(1)}$.
Both displayed sums in (3) still require control. In particular
the argument does not replace their evaluation by a count of
nondegenerate rectangles alone.

## 4. Offsets and choice of orientation

One can discard the following additional parts of the squared sums
at total cost $O(P^{1-0.0000125+o(1)})$ after Cauchy and normalization.
In each case the offsets may be prescribed separately for each
ordered pair of rows, including nonconsecutive offsets.

* In (3) discard $P^{0.124475}$ values of $h=u'-u$ in each
  same-row term, and $P^{0.1244125}$ in each different-row term.
* Alternatively, apply Cauchy on the **shorter** side, estimating
  $\sum_u|\sum_{r,v}\beta_vG_r(u,v)|^2$. Put $X=P^x$. Discard
  $P^{0.24935-x/2}$ values of $z=v'-v$ in each different-row term.
  For $U\le P^{0.49965}$ the **entire** same-row contribution may
  be discarded. For larger $U$ one may still discard the repeated
  neighbours and $P^{0.124475}$ same-row offsets.

These are separate reductions. Bounds for the terms left in one
orientation do not follow by removing the other list as well.

**Same row, isolated neighbours.** In the last sum of (3) fix a
nonzero $h$. Subtract the two congruences to see that
$\|hv/q\|\ll H^2/Q$. The window gives $v=3q^2/u+O(Y)$, so
$$
                 \|3qh/u\|\ll H^2/Q.
$$
There are $O(U H^2/Q)$ possible $u$. In fact $3qh/u$ is of size
$\asymp A=Q|h|/U$, with derivative of magnitude $\asymp A/U$.
Here $A\gg 1$ and $A\ll Q/T=H$. Each of $O(A)$ integer targets
gives $O(1+UH^2/(QA))$ choices, and $H\ll U H^2/Q$. Each pair
has only one common neighbour. The same argument applies upon
switching $u,v$, replacing $U$ by $V$ in the needed range
$U>P^{0.49965}$. Now $A=Q|z|/V$ need not be bounded below by
a constant. Nonzero integer targets still number $O(A)$, while
the zero target requires $|z|\ll VH^2/Q^2\le P^{0.0001}$ up to
a constant. Counting these offsets trivially costs
$O(VP^{0.0001})$ in total per row, which is admissible.
Repeated neighbours satisfy (1) in either orientation,
since they count the same ordered rectangles. The same-row
comparison terms after switching cost
$O(M_r(1+YJ_0/Q)P^{o(1)})$ by the reasoning in §3. For
$U>P^{0.49965}$ one has $YJ_0/Q\ll1$.

**Different rows.** For a pair of distinct row indices $r,s$,
shared $v$ and fixed $h$ imply
$$
                h=(Z_s/Z_r-1)u+O(X).
$$
Indeed both $uv$ and $(u+h)v$ lie in their respective windows.
Since $|Z_s/Z_r-1|\gg|s-r|/R$ by the quartic formula, the
possible $u$ occupy an interval of length $O(XR/|s-r|)$.
Uniformly in $u$,
$$
        \sum_v|G_r(u,v)|\ll P^{o(1)}\sqrt H.                      \tag{4}
$$
For $A_r$ use [the individual modulus bound](high-count.md)
at modulus $u$, which is a unit in the input and odd whenever it
contributes. The main term $M_r/u$ is $O(P^{0.124225})$.
For $B_r$ use $YJ_0/Q\le P^{0.124225}$. Each entry of $G_s$
is bounded, so after summing $s\ne r$, one offset per pair
costs at most $P^{o(1)}XR\sqrt H=U P^{-0.0001875+o(1)}$.

For shared $u$ and fixed $z$ the interval for $v$ has length
$O(YR/|s-r|)$. This time
$$
        \sum_u|G_r(u,v)|\ll P^{o(1)}\sqrt X.                      \tag{5}
$$
Indeed any two distinct inputs in this column give a nonzero
$h$ with $|h|\ll X$. For each $h$ the difference of their two
squares is fixed as an integer by its residue, and nonzero since
$v$ is a unit and $0<|h|<q$. Each possible input pair determines
its positions since $v$ is a unit and the window has width $O(X)$
in $u$. Thus if there are $D_v$ positive entries then
$D_v(D_v-1)\ll XP^{o(1)}$. The comparison term costs $O(XJ_0/Q)$.
This gives cost $V P^{-0.125125+x/2+o(1)}$ per offset after
summing $s\ne r$.

In each of the four offset bounds multiplying by the indicated
number of offsets and summing $r$ costs at most
$K U P^{0.124225+o(1)}$ in the original order or
$K V P^{0.124225+o(1)}$ in the reversed order.
Multiplication by $V/\mathcal M^2$ or $U/\mathcal M^2$, respectively,
gives $P^{-0.000025+o(1)}$ in the squared relative estimate.

Finally, in the reversed order the sum of all same-row squares
is $\ll \mathcal M\sqrt H\,P^{o(1)}$ by (4) and the total mass
estimate in §3. Multiplication by $U/\mathcal M^2$ gives
$P^{-0.0000375+o(1)}$ or better if $U\le P^{0.49965}$.
