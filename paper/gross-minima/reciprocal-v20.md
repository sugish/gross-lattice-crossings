# Reading the paired return phase

This note concerns the **full denominators** in [equation (8) of the
return theorem](return-v19.md#transforming-the-large-denominators).
The Lean results are exact identities. The averaging problem below is open.

## What the five Lean files prove

Write $e(z)=\exp(2\pi i z)$ and $e_q(z)=e(z/q)$. Take two blocks with
$D=4AB-u^2>0$ and $E=4A'B'-u'^2>0$, with positive diagonal halves,
odd $u,u'$ and $(A,u)=(A',u')=1$. Assume $(D,E)=1$. For unit
frequencies $j\bmod D$ and $k\bmod E$, put $g=jE-kD\ne0$. This is
the signed gap called `h` in Lean. Here $k$ denotes the second frequency,
and both divisor quotients in (8) are one. Write $M=Bx^2-uxy+Ay^2$
and $L$ for the analogous half norm of the second dual vector.
Use $\chi_q(a)=(a/q)$ for the Jacobi symbol at odd $q$ and bars for
inverses in the indicated modulus. Set

$$
 S_D(j,M)=\chi_D(2j)\chi_D(2A)\,e_D(-2M\overline{2j}).
$$

The normalization $D^{-1/2}$, Gauss root $\epsilon_D$ and Fourier
weights are kept outside $S_D$. With the **second** factor conjugated,

$$
 S_D(j,M)\overline{S_E(k,L)}
 =
 \underbrace{\chi_{DE}(g)\,
 e_{|g|}\!\left(\operatorname{sgn}(g)
 (ME\overline D+LD\overline E)\right)}_{\text{finite part}}
 \ e\!\left(-\frac{ME^2+LD^2}{gDE}\right).
$$

All declarations below are in `GrossCrossings.Directional.ReciprocalGap`.

| File | Entry point and role |
|---|---|
| [ReciprocalGap](../../lean/GrossCrossings/Directional/ReciprocalGap.lean) | `integer_pair` clears denominators with four integer inverse witnesses. |
| [ReciprocalPhase](../../lean/GrossCrossings/Directional/ReciprocalPhase.lean) | `paired` gives the additive phase for unrestricted numerators at modulus $2\lvert g\rvert$. `gap_coprime` proves both inverses exist. |
| [ReciprocalJacobi](../../lean/GrossCrossings/Directional/ReciprocalJacobi.lean) | `paired_jacobi` combines the four symbols. Both determinants are $3\bmod 4$, so reciprocity cancels the sign of $-kD\bmod E$. |
| [ReciprocalEven](../../lean/GrossCrossings/Directional/ReciprocalEven.lean) | `norm_even` and `signed_even` give the displayed formula with half norms. |
| [ReciprocalSign](../../lean/GrossCrossings/Directional/ReciprocalSign.lean) | `small_jacobi`, `finite_period` and `finite_unit_gap` isolate the finite part. |

For $|g|=2^v r$ with $r$ odd, the sign equals
$\chi_8(DE)^v\chi_r(DE)$, where $\chi_8$ is the supplementary
character for two. Thus for fixed $g,M,L$ the finite part depends
only on $D,E$ modulo $8|g|$. At $|g|=1$ it is one, with the continuous
exponential still present.

## How much room is there for averaging?

Write $\sigma\asymp R^{-\beta}$ for the window called $h$ in the return
theorem, with $R=P^{1/3}$ and $\beta=3\alpha$. For frequencies within
$1/N$ choose the gap lift with $|g|\le DE/N$. Since
$D,E\asymp R^2$ and $N=R^3\sigma$, the gap range extends to
$|g|\ll R/\sigma$. The determinants lie in an interval of length
$O(R^2\sigma)$. At the top gap scale, this length divided by the
period $8|g|$ is $O(R\sigma^2)=O(R^{1-2\beta})$. It tends to zero
already for $\alpha>1/6$, including the current frontier $4/21$.
Even when the interval is long enough, the entries producing its
determinants vary over lengths $R\sigma$ and $R\sqrt{\sigma}$.

A natural first test is to group by $z=E\overline D\bmod |g|$.
The phase in this variable is $Mz+L\overline z$ up to the gap sign,
and $\chi_r(DE)=\chi_r(z)$ since $D$ is a unit. The actual sum weights
these ratios by block multiplicities, moving half norms, the Fourier
weights and the continuous exponential. Periodicity alone gives no
equidistribution of that weighted family. Even for a complete period,
if $|g|$ is an odd square and both half norms are multiples of $|g|$,
the finite part is identically one.

The next estimate would have to separate these resonances and control
the remaining **weighted**, often incomplete sums. The term to improve
in (11) is $1/(R^2\sigma^{7/2})$. The
[coefficient-uniform obstruction](return-v19.md#6-why-an-estimate-uniform-in-the-coefficients-cannot-save-the-factor-r)
explains why spacing alone cannot do this. Pairs with shared determinant
factors and terms at proper divisors of the determinants also require
separate treatment before any exponent improvement can be claimed.
