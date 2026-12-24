# A larger change in the probability of a perfect score

Use [the independent-marginals experiment](three-universality-v17.md),
including its hypotheses on $p,m,r,x$ and its short-plane choice on
$E=\{\lambda_2\le u_0\}$. Here indices start at one. For $1\le h<m$
write

$$
 W_h=\prod_{i=1}^h w_i,\qquad w_i=\frac{q_i^2}{q_i+1},
 \qquad A_h=W_h/2.
$$

**Claim.** There is a rule preserving all conditional marginals of
$m-h$ marks and dominating half the independent law. It increases the
conditional all-in-plane probability on $E$ from $B$ to $(1+A_h)B$.
For any law with the same marginals and any specified plane given the
lattice, the all-in-plane probability is at most
$B\prod_{i\le h}(1+w_i)$. The ratio of this upper bound to our value
is at most

$$
  2\prod_{i\le h}(1+1/w_i)
  =2\prod_{i\le h}\frac{1-q_i^{-3}}{1-q_i^{-1}}
  \ll \log q_h
$$

by Mertens' product theorem. The upper bound just discards the first
$h$ constraints. This comparison concerns a fixed plane conditional
on the lattice. It makes no optimality claim about intermediate scores.

For fixed $x\ge1$, $h\log m/m\to\alpha<\infty$ and
$2^{r-1}/(m\log m)\to\lambda\in(0,\infty)$, this rule gives

$$
 F_r=(1+o(1))F_r^*+
 (1+o(1))\frac{A_h S_r}{2\zeta(3)\kappa_3^2}.
$$

The logarithmic rate for any fixed $x>0$ is still
$\max(0,\log(\lambda e/2)+\alpha)$. The larger coefficient matters
below exponential scale. In particular $A_h\ge 2^{h-1}h!$.

## Construction and proof

Use the same signed correction $D_h$ as in
[§2 of the construction](three-universality-v17.md#2-a-finite-construction-with-unequal-probabilities).
On $E$ assign to each pattern $S$ of outside coordinates the probability
$B(\prod_{i\in S}w_i+A_hD_h(|S|))$ and leave the conditional law given
the pattern unchanged. Off $E$ keep the reference law. Cylinder
cancellation is linear in the multiplier, so the marginals are exact.

For $s=|S|\ge h$, monotonicity and $w_i\ge2i$ give

$$
 \prod_{i\in S} w_i\ \ge\ W_h\,2^{s-h}s!/h!.
$$

Since $h!|D_h(s)|\le s!$, the relative change at each such pattern is
at most $2^{h-s-1}$. For $0<s<h$ there is no change. This proves the
domination and the asserted empty-pattern increment. Furthermore
$2^{h-1}h!\le A_h\le q_m^h$ gives $\log(A_h)/m\to\alpha$ by the
factorial estimate and $q_m=O(m\log m)$. The sandwich in
[§3](three-universality-v17.md#3-proof-of-the-rate-and-the-coefficient)
therefore applies with $A_h$ for every fixed $x>0$.

For the finer formula it remains to bound the nonempty corrections.
On $E$ let $a\le u_0^2$ be the saturated plane area. Conditional on
a nonempty pattern, for each **fixed** label the normal coordinate of
its sum, in units of the spacing $1/a$, is uniform on reduced fractions
of denominator $Q=\prod_{i\in S}q_i$ modulo one. Each nonzero normal
residue has $q_i^2$ preimages and the Chinese remainder theorem gives
the assertion for the sum. A hit requires distance at most $ua$ from
an integer. At most $2\lfloor uaQ\rfloor$ reduced residues qualify, so
the conditional hit probability is at most

$$
 2ua\,Q/\varphi(Q) \le \frac{2x^{1/3}}{\kappa_3 M}(3/2)^s.
$$

The same bound holds for the conditional expectation of $(Y)_r/(M)_r$
by testing only the first label of each ordered tuple. No independence
between labels is used. For $1\le s\le m/16$, use $|D_h(s)|\le2^s$ and

$$
 \sum_{s\le m/16}\binom ms3^s
 \le 8^{m/16}(1+3/8)^m=o(M).
$$

After multiplication by $A_h B(M)_r\Pr(E)$ and the hit bound, this
part is $o(A_h S_r)$ since $\Pr(E)\asymp M^{-2}$. For $s>m/16$ the
relative bound is $o(1)$ uniformly since $h=o(m)$, giving $o(F_r^*)$.
For $x\ge1$ all labels hit on the empty pattern on $E$. Its increment
is exactly $A_h B(M)_r\Pr(E)$, giving the claimed formula by the
short-plane asymptotic.

[WindowAmplification.lean](../../../lean/GrossCrossings/Directional/WindowAmplification.lean)
uses zero-based indices with $h=d+1$. The theorems `cylinder_eq`,
`total`, `relative` and `dominates` check the finite identities and bounds.
`gain_rate` assumes the limits of $h/m$, $h\log h/m$ and $h\log Q_m/m$
for an upper bound $Q_m$ on the first $h$ odds. Here one takes $Q_m=q_m$.
The prime estimates, incidence geometry and the asymptotic estimates
for the two pattern ranges are paper arguments.
