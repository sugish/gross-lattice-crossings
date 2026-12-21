# A sign relation amplified by selection of the first four arrivals

In the signed torsion model the first four labels approach a uniform
sample in [total variation](poisson-signs.md#6-the-signs-selected-by-the-first-arrivals).
There is still a statistic that detects selection. The four sign rows
are about $JM/4$ times as likely to satisfy a signed linear relation as
four uniformly sampled distinct labels, where $M$ is the number of labels
and $J=1-16/(3\pi^2)$. Both probabilities tend to zero.

## 1. Result

Use the [torsion model](poisson-signs.md#1-model-and-statement).
The local orders $N_1,\ldots,N_m\ge3$ are pairwise coprime, the $U_i$
are independent uniform points of the indicated exact orders in a
unit-area flat torus, and $t$ is a fixed or independent two-torsion
shift. For a sign row $\sigma$ with first entry $+1$, put

$$
 M=2^{m-1},\qquad X_\sigma=t+\sum_i \sigma_iU_i,\qquad
 Z_\sigma=\pi M d(X_\sigma,0)^2 .
$$

Write $Z_{(a)}$ for the $a$-th smallest value with corresponding label
$\Sigma^a$. Use any deterministic rule to break ties.
All conclusions apply uniformly on a fixed compact family of shapes
and also after averaging the shape with full Haar probability. In the
latter case the condition on the shift is given the shape. These results
concern the random torsion inputs. An arithmetic application needs an
additional transfer argument.

Let $E$ be the event that there exist $\beta_a\in\{-1,1\}$ with

$$
 \sum_{a=1}^4\beta_a\Sigma^a_i=0\qquad(1\le i\le m).
 \tag{1}
$$

Since the first column is positive, (1) says that two of the rows
have the same sum as the other two. It implies a corresponding relation
among their torus points. In the **modular variant**, replace each equality
in (1) by equality modulo $N_i$. These are exactly the signed relations
of the four torus points by coprimality and $2t=0$. Only order four
can distinguish the two variants.

For example, on the square torus take $t=0$, local orders $(3,4,5,7)$
and $U_i=(0,1/N_i)$. The eight centered vertical coordinates in
increasing order of distance, multiplied by $420$, are
$11,-31,59,101,-109,-151,179,-199$. The first four sign rows are
$(+--+),(++++),(+-+-),(++--)$. They have rank four, yet their
alternating sum is $(0,-4,0,0)$, giving the modular relation.
[The finite checks](check_poisson_signs.py) also compare the two
events by enumerating the signed torsion points on a skew torus.

Put

$$
 q_m=(3/4)^{m-1},\qquad
 C=\begin{cases}
 3&\text{for (1)},\\
 3+\mathbf1_{\{4\in\{N_i\}\}}&\text{for the modular variant}.
 \end{cases}
$$

**Theorem.** In the corresponding variant,

$$
 \Pr(E)\sim\frac{CJ}{4}\,q_m,\qquad
 \Pr(Z_{(4)}\le x\mid E)\longrightarrow
    1-e^{-x}(1+x+x^2/2)\quad (x\ge0).
 \tag{2}
$$

In particular the fourth arrival conditional on $E$ has a limiting
Gamma distribution of shape three and rate one.

There is also a conditional description of the labels. Generate
independent columns of four fair signs conditioned on column sum
zero, or sum zero modulo $N_i$ in the modular variant. Normalize each
row by its first sign. Write $\overline w$ for the expectation in this
experiment of any deterministic test $|w|\le1$ on ordered lists of four
labels. Allow repeated labels in the experiment. For each fixed
$x\in[0,\infty]$,

$$
 \mathbb E\left[w(\Sigma^1,\ldots,\Sigma^4)
        \mathbf1_{\{Z_{(4)}\le x\}}\mid E\right]
 = \overline w\int_0^x e^{-u}u^2\,du/2+o(1)
 \tag{3}
$$

uniformly over the tests. At $x=\infty$ this is convergence in total
variation to the finite experiment.

For four uniformly sampled distinct labels the corresponding probability
is asymptotic to $C(3/8)^{m-1}$. Indeed for (1) there are three possible
partitions into pairs. Each admits six patterns per free column.
The modular variant multiplies the count by $8/6$ if a free column has
order four or allows one more equation if the first column has order
four. The intersections of different equations and the lists with a
repetition have at most four patterns per ordinary free column, by
projection of a rank-two section. Dividing by $(M)_4$ proves the claim.
Together with (2) it gives the factor $JM/4$.

## 2. A marked factorial measure

Take $r=4+s$ with $s$ fixed. In an ordered list of $r$ distinct labels,
require the **first four in the list** to satisfy the indicated relation,
without yet putting the list in arrival order. Weight by $w$ on those
four labels. Sum over such lists and take expectation, recording the $r$
arrival times.

We use [the weighted factorial estimate (G)](poisson-rates.md#fixed-order-on-larger-windows).
For clarity about its geometric input, if the window is $[0,2v]$,
$1\le v\le M^{1/16}$, shapes whose shortest vector has length at most
$6\sqrt{2v/(\pi M)}$ have probability $O(v/M)$ under the full Haar law.
On such shapes $j$ independent Haar coordinates still have hit probability
at most $(2v/M)^j$. The additional small-ball test for an exceptional
column costs $O_r(mv/M)$ on averaging. The resulting error
$O_r(v^{r+1} M^{-1+o(1)})$ is absorbed by $O_r(v^{r-1}(5/8)^m)$
because $v^2M^{-1+o(1)}\le M^{-7/8+o(1)}$. This is the point where
control of the cusp enters the argument.

Let $\nu$ denote Lebesgue measure on $(\mathbb R^2)^3$ pushed forward by

$$
 (u,v,z)\longmapsto
 \pi(\|u\|^2,\|v\|^2,\|z\|^2,\|u+v+z\|^2).
$$

It satisfies $\nu([0,x]^4)=Jx^3$ by the
[disk overlap calculation](poisson-signs.md#8-the-first-correction-to-the-poisson-moments).
It is invariant under all permutations of the four coordinates by
signed substitution with Jacobian of absolute value one. Each diagonal
has measure zero since equality of two squared norms is a nontrivial
polynomial equation.

On boxes in $[0,2v]^r$ the expected measure just defined equals

$$
 C q_m\,\overline w\,\nu\otimes dx_5\cdots dx_r
     +O_r\big(v^{r-1}(5/8)^m\big).
 \tag{4}
$$

Here and below constants for a compact family may depend on the family.
To see (4), use the relation indicator times $w$ as the label weight
in (G). We may count all orientations of each row and divide by $2^r$,
evaluating the weight after normalizing first signs. A relation on
these four rows is invariant under flipping any row since the coefficients
are allowed to vary.

The full-dimensional term of (G) has weight supported on a proportion
$O((3/8)^m)$ of the arrays. Its contribution fits the error of (4).
If a relation term of (G) and the selected equation are inequivalent,
the ordinary columns satisfy two independent equations and admit at most
$2^{r-2}$ choices by coordinate projection. The one possible order-four
column costs only a constant. Thus these terms, including any multiplicity
from simultaneous relations, cost $O_r(v^{r-1}2^{-m})$.

For each of the eight matching hyperplanes on the four rows, orient the
rows to make the relation all plus. This orientation change preserves
normalized labels. There are six patterns per column on the four rows,
except that the modular variant permits eight for a column of order
four. In (1) the two extra patterns there are excluded even though (G)
uses the modular equation. An array with a different exact equation
was already covered by the two-equation bound. The other $s$ entries
are free in every column. Thus the weighted count with its scaling is

$$
 \frac{8\cdot6^m\cdot2^{sm}}{2^r M^{r-1}}
      (8/6)^{C-3}\overline w
       = Cq_m\,\overline w .
$$

By symmetry of the disks and annuli the joint volume is the measure
in (4). On fixed bounded regions, after division by $q_m$, the
approximation with error $o(1)$ extends to sets with null boundary
under this measure. Approximate them by boxes and dominate the errors
for general weights by the positive measure with $w=1$.

## 3. Requiring the first four arrivals

Fix $x>0$. For each list let $u$ be the maximum of the first four
times. Require the first four to be strictly increasing, $u\le x$,
and no other label in $[0,u]$. The error due to ties is $o(q_m)$ by
(4) for $s=0,1$ and the null diagonal property. In particular a tie at
the fourth place is covered by taking one extra label.

Use truncated inclusion-exclusion for the number of other labels in
$[0,u]$. For each fixed $s$, the term for $s$ other labels, divided
by $q_m$, is within $o(1)$ of

$$
 \frac{C\overline w}{24}
 \int_0^x\frac{(-u)^s}{s!}\,3J u^2\,du .
$$

Indeed the other $s$ times give volume $u^s$, the ordered list counts
each choice $s!$ times and strict ordering of the four times gives
the factor $1/24$. The absolute error of truncation is bounded by
the next term with positive sign and $w=1$ by the alternating binomial
identity. Letting the truncation order tend to infinity gives

$$
 q_m^{-1}\mathbb E[\mathbf1_E\,w(\Sigma^1,\ldots,\Sigma^4)
                         \mathbf1_{\{Z_{(4)}\le x\}}]
 = \frac{CJ}{4}\,\overline w\int_0^x e^{-u}u^2\,du/2+o(1).
 \tag{5}
$$

## 4. A relative tail bound

To pass to $x=\infty$ we need an error small relative to $q_m$.
Write $N_v$ for the number of arrivals in $[0,v]$ and $(n)_h$ for a
falling factorial. For $1\le v\le M^{1/16}$, (G) with unit weight gives

$$
 \mathbb E(N_v)_h=v^h+O_h(q_m v^{h-1})
 \qquad(1\le h\le16).
$$

Write $\sum^{\rm rel}_{2v}$ for summation over ordered distinct
quadruples satisfying the relation with all four times at most $2v$.
For each term let $n$ count the other labels in $[0,v]$. By (4),

$$
 \mathbb E\sum^{\rm rel}_{2v}(n)_s
 = C q_m J (2v)^3 v^s+O_s\big((5/8)^m v^{s+3}\big),
 \qquad 0\le s\le16.
 \tag{6}
$$

For $P$ Poisson of mean $v$, $\mathbb E(P-v)^{16}=O(v^8)$ by
expanding $\exp(v(e^z-1-z))$ at zero. Write $(n-v)^{16}$ in falling
factorials. The coefficient of $(n)_s$ is $O(v^{16-s})$. On
$E$ with $v<Z_{(4)}\le2v$, at least one term in the sum has $n=0$.
Using the Poisson central moment for the main term of (6) gives

$$
 \Pr(E,\ v<Z_{(4)}\le2v)
 \le v^{-16}\mathbb E\sum^{\rm rel}_{2v}(n-v)^{16}
 \ll q_m v^{-5}+(5/8)^m v^3 .
$$

Sum over dyadic $v$ starting at $x\ge1$ up to $M^{1/16}$. The second
term contributes $o(q_m)$ because $(5/6)2^{3/16}<1$. At $v=M^{1/16}$
the unweighted moments and the same centering give

$$
 \Pr(N_v\le3)\ll v^{-8}+q_m/v=o(q_m).
$$

It follows that
$\lim_{x\to\infty}\limsup_{m\to\infty}q_m^{-1}\Pr(E,Z_{(4)}>x)=0$.
Taking $x\to\infty$ in (5) and then conditioning proves (2) and (3).

## 5. What the signs reveal

In the comparison experiment each ordinary column chooses one of the
three partitions into two pairs uniformly, with equal signs in a pair.
The product for any fixed pair of rows has mean $-1/3$. Normalizing
the rows changes each pair product by a constant sign across all columns.
The possible exceptional column affects at most one raw summand.
Thus by (3), conditional on $E$,

$$
 \left(\frac1m\left|\sum_i\Sigma_i^a\Sigma_i^b\right|\right)_
                {1\le a<b\le4}
 \ \longrightarrow\ (1/3,\ldots,1/3)
 \quad\text{in probability}.
$$

The unconditional absolute averages converge to zero by the
[overlap central limit theorem](poisson-signs.md#6-the-signs-selected-by-the-first-arrivals).
The positive conditional limit detects the structure of the rare
quadruples even after all four labels have been selected by distance.
