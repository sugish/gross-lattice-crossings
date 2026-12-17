# The same good bases for many powers of a multiplier

Use the [rotation definitions](high-limit-rotation.md#1-statements).
Put $R=P^{1/8}$ and
$$
 0.25025<\alpha\le1,\qquad P^\alpha\le A\le P,\qquad
 s=\min(0.06,16\alpha-4),\qquad \delta=(s-0.004)/32 .
$$
Let $I=I(P)\ge1$ be integer valued with $\log I=o(\log P)$.

**Theorem.** Except for $O(AP^{-2\delta+o(1)})$ integers $1\le k\le A$,
simultaneously for every $1\le i\le I$,
$$
                   Q(k^i)\sim B_P,\qquad F(k^i)=o(B_P).              \tag{1}
$$
In fact we may prescribe up to $P^{o(1)}$ families of pairs
$(a_r,i_r)$ indexed by the rows, with $(a_r,q(r))=1$ and
$1\le|i_r|\le I$. Within a family use $\lambda_r=a_r k^{i_r}$
in row $r$, switching the row off if $(k,q(r))>1$, and taking
negative powers in the unit group. The same conclusions hold
simultaneously for all prescribed families. The families must be
chosen independently of $k$.

For instance one can take all unit twists by fixed nonzero rationals
in a given finite list, and all positive powers through $\log P$.
A fixed numerator or denominator is a unit eventually by roughness.
The result also applies to almost all **prime** bases $k\le A$,
by the prime number theorem and the power saving in the exception
count. The theorem does not identify any particular good base or
give a conclusion about the original unrotated lattice problem.

## 1. The intermediate conductors of the multiplier character

We first record a bound for the same multiplier vector in every row.
Given $\sum_{k\le A}|\xi_k|^2\le A$ put
$$
 L_\psi=\frac1A\sum_{1\le k\le A}\xi_k\overline{\psi(k)},\qquad
 B=P^{0.02}=R^{0.16}.
$$
Write $K=|\mathcal R|=R^{1-o(1)}$. Then
$$
 \frac1K\sum_r\sum_{\substack{\psi\bmod q(r)\\
                 B<\operatorname{cond}(\psi)\le R}}
                  |L_\psi|^2\ll P^{-0.02+o(1)} .                    \tag{2}
$$
The saving here does not shrink with the fixed roughness exponent.

Indeed if $\psi$ is induced by $\psi^*$ of conductor $f$, expand
the additional unit restriction by Möbius inversion. The terms for
$d\mid q$ with $(d,f)=1$ are, up to scalars of modulus at most one,
$$
               \frac1A\sum_{m\le A/d}\xi_{dm}\overline{\psi^*(m)}.
$$
Cauchy over these divisors costs $O_\kappa(1)$ since
$P^-(q)>R^\kappa$ and $q\asymp R^4$.
Each fixed $B<f\le R$ dividing some $q$ occurs in
$O_\kappa(R/f)$ rows. To see this, at a prime divisor of $f$ the
polynomial $13X^4+2X^2-3$ has at most four roots, all simple for
large $P$. Indeed its derivative is $4X(13X^2+1)$, and neither
$X=0$ nor $13X^2=-1$ is a root outside a fixed finite set of
primes, by
$13(13X^4+2X^2-3)=(13X^2+1)^2-40$.
Simple lifting and CRT thus give $O_\kappa(1)$ classes modulo
$f$, and the rows lie in an interval of length $O(R)$.

For fixed $d$ apply the primitive character large sieve
in the [small-conductor argument](high-lower-rotations.md#3-small-nonprincipal-conductors)
to coefficients $\xi_{dm}$. Explicitly,
$$
 \sum_{f\le R}\sum_{\psi^*\bmod f}^{*}
     \left|\sum_{m\le A/d}\xi_{dm}\overline{\psi^*(m)}\right|^2
       \ll (R^2+A/d)\sum_{m\le A/d}|\xi_{dm}|^2 .
$$
Here the star selects primitive characters. As in that argument
their additive frequencies have reduced denominator $f$,
with spacing at least $R^{-2}$ across distinct frequencies.
Bessel on each modulus and the arc supremum bound with degree
$\lfloor A/d\rfloor$ give the displayed inequality.
Each primitive character has at most one lift to a row. Bound
its row multiplicity by $O_\kappa(R/B)$ and sum over $d$,
discarding empty sums:
$$
 \frac{R}{KB A^2}
 \sum_{d\le A}(R^2+A/d)\sum_{m\le A/d}|\xi_{dm}|^2
 \ll \frac{R}{KB A}\sum_{k\le A}\tau(k)|\xi_k|^2
 \ll P^{-0.02+o(1)} .
$$
This proves (2) for the imprimitive characters directly.

## 2. Applying the three conductor ranges

Fix one of the families. The principal contribution to the prime
count is $(1+o(1))B_P$ uniformly in $k\le A$, since the switched-off
rows are exactly those for $k$, by the
[principal term estimate](high-lower-rotations.md#4-duality-and-the-common-set-of-multipliers).
Write $g=\operatorname{cond}(\chi^2)$. The
[prime projection (1)](high-lower-square.md)
removes the nonprincipal terms with $g\le P^{0.3328}$ at cost
$o(B_P)$ uniformly, since it permits arbitrary multipliers in
each row. Every remaining character for the primes, and every
character of the signed test, has $g>P^{0.312}$.

On units, the multiplier contributes
$\overline{\chi(a_r)}\,\overline{\psi(k)}$ with
$\psi=\chi^{i_r}\bmod q$. The extension of $\psi$ by zero imposes
the required convention on nonunits. For a fixed row the number
of preimages of $\psi$ is at most
$|i_r|^{\omega(q)}=P^{o(1)}$ by cyclicity at odd prime powers.
We separate the conductor $f$ of $\psi$, which may now be much
smaller than $g$.

* For $f\le B$ the number of original characters in the row
  is at most $P^{o(1)}\sum_{f\mid q,\ f\le B}\varphi(f)
  \le R^{0.16+o(1)}\le R^{0.18}$. The
  [sparse character estimate](strip-character-order.md)
  therefore gives total cost $o(B_P)$ uniformly in $k$.
  Its scalar factors are allowed to depend on $r,\chi$,
  and it bounds the absolute sum over the integer input.
  This applies both to the prime indicator and to the bounded
  signed coefficient $D_P$. It covers even $\chi^{i_r}=\chi_0$.

* For $B<f\le R$ apply the
  [duality argument](high-lower-rotations.md#4-duality-and-the-common-set-of-multipliers)
  with $L_\psi$ and the extra phase $\overline{\chi(a_r)}$.
  In that notation the row factors $U_\chi(t)/J$ are uniformly
  bounded and $\sum_\chi|X_\chi(t)/(\varphi(q)H)|^2\ll1$.
  Cauchy across rows and characters with (2), allowing the
  $P^{o(1)}$ preimages, costs $P^{-0.01+o(1)}$ after division
  by $P$.

* For $f>R$ use [the pooled fourth moment](high-limit-pooled.md)
  on $L_\psi$. Averaging over rows and summing over the original
  characters gives fourth moment $\ll R^{-s+o(1)}$ by the same
  preimage bound. Hölder uses the unchanged fourth moment
  $\ll P^{0.0005+o(1)}$ for $U_\chi(t)/J$ and the second moment
  above. The normalized cost is
  $P^{0.000125+o(1)}R^{-s/4}=P^{-\delta+o(1)}$.

The last two estimates bound root mean square over $k\le A$
by duality, since $\xi$ was arbitrary in its normalized ball.
The constants are uniform over all prescribed families.
As $\delta\le0.00175<0.01$, the unnormalized errors in those
ranges have root mean square $O(P^{1-\delta+o(1)})$.
Test against $P/L^2$ and take a union bound. The uniform
$o(B_P)$ terms need no power independent of $\kappa$.
This proves (1) and the stated extension.
