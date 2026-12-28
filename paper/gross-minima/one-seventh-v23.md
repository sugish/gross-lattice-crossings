# When does a fraction acquire an integer partner?

Fix any $0<a<b$. The [Lean theorem](../../lean/GrossCrossings/Directional/PartnerLaw.lean)
concerns the probability of at least one **actual integer partner**.
It includes every primitive block, every unit numerator at the full
denominator, and the cross terms between blocks of equal determinant.

| Window scale $x\asymp R^{1+\eta}$ | Limit of the probability |
| --- | --- |
| $\eta<1/7$ | $0$ |
| $\eta=1/7$ | Not specified by this theorem |
| $\eta>1/7$ | $1$ |

Both limits hold for every fixed rectangular box of positive volume,
every parity, and every nonzero nonnegative smooth compactly supported
test. There is no auxiliary moment or distribution assumption.
In particular the sparse and dense cases in the
[earlier conditional formulation](partner-scale-v22.md) now have one
entry point, `PartnerLaw.threshold` in `GrossCrossings.Directional`.

## What is sampled

Write $h=kR^{-6/7}$ for a fixed $k>0$, $H=Rh$, $U=R\sqrt h$,
$T=H^2U$. The box uses half-open coordinates
$((a_1-R)/H,(a_2-R)/H,u/U)\in\Omega$.
Let $C$ be the symmetric matrix with even diagonal $a_1,a_2$,
odd off-diagonal $u$, and $\gcd(a_1,a_2,u)=1$. Use $D=|\det C|$.
For large $R$ the determinant is positive by
[the signed bounds](../../lean/GrossCrossings/Directional/PartnerSieveBounds.lean).
Let $S$ consist of all occurring determinants and let $m_D$ count
the blocks of determinant $D$.

For a fixed parity $\rho$ and test $\phi$, put
$$
 A_D(j/D)=\frac1D\sum_{C:\det C=D}\ \sum_{v\equiv\rho\bmod 2}
 \phi(v/U)e\left(\frac{j\, v^t\operatorname{adj}(C)v}{2D}\right),
 \qquad e(t)=\exp(2\pi i t).
$$
Take $0\le j<D$ with weights $W_{D,j}=D|A_D(j/D)|^2$ on units
and zero elsewhere. The [intrinsic definition](../../lean/GrossCrossings/Directional/FullDFTInvariant.lean)
uses the entire integer plane. Every finite set containing the support
gives exactly the same weights.

The integer count and its weighted hit probability are
$$
 K_{D,j}=\sum_{\substack{E\in S\\(D,E)=1}}m_E
 \#\{n\in\mathbb Z:(n,E)=1,\ ax<Ej-Dn\le bx\},
 \qquad
 P_R=\frac{\sum_{D,j} W_{D,j}\,\mathbf1_{K_{D,j}>0}}{\sum_{D,j} W_{D,j}} .
$$
The ratio $x/R^{1+\eta}$ need only stay between two fixed positive
constants eventually. The integer $n$ is unrestricted apart from
coprimality and the indicated half-open gap. The theorem holds for
all real $\eta\ne1/7$. When $\eta>1$ the count is eventually
[positive on every row](../../lean/GrossCrossings/Directional/PartnerGridScaleOccupied.lean).

## How the proof closes

For $k=1$, $T=R^{6/7}$, and $\delta=x/R^2$, so that
$\delta T\asymp R^{\eta-1/7}$. The following bounds explain why this
change of scale survives the arithmetic weights. All constants may
depend on the fixed box and test.

1. [Source fourth moment](../../lean/GrossCrossings/Directional/FullDFTFinal.lean).
   The [integer energy estimate](../../lean/GrossCrossings/Directional/FullEnergy.lean)
   and the [finite Fourier expansion and tail](../../lean/GrossCrossings/Directional/FullDFTSource.lean)
   give [one block](../../lean/GrossCrossings/Directional/FullEnergyScale.lean)
   and then every determinant, with
   $D^{-1}\sum_j W_{D,j}^2\ll_\epsilon R^\epsilon h^2m_D^4$.
2. [Source mass](../../lean/GrossCrossings/Directional/SourceMassRect.lean).
   Select a subrectangle away from equal diagonals and zero shear,
   remove collisions of different diagonal products and avoid small
   prime factors. The remaining fibres have at most four blocks.
   The lower bound for the full nonnegative sum is
   $\sum W_{D,j}\gg R^2hT/\log R$.
3. [Partner mass](../../lean/GrossCrossings/Directional/PartnerSieveMass.lean).
   For every occurring $D$, at least a constant times $T/\log R$
   blocks have determinant coprime to $D$. In each shear interval
   each odd prime forbids at most two residue classes.
   The [uniform error bound](../../lean/GrossCrossings/Directional/PartnerSieveUniform.lean)
   absorbs the inclusion-exclusion error. Totient weighting costs
   at most one more logarithm.
4. [Sparse side](../../lean/GrossCrossings/Directional/PartnerSparseBox.lean).
   Count possible integer gaps before applying Cauchy on the grid.
   The factor $\sqrt{\delta T}$ absorbs all subpower losses.
5. [Dense side](../../lean/GrossCrossings/Directional/PartnerDenseBox.lean).
   For $1/7<\eta\le1$ use a fixed test inside the interval.
   The [grid variance](../../lean/GrossCrossings/Directional/PartnerGridScale.lean)
   and [multiplicity bound](../../lean/GrossCrossings/Directional/PartnerSieveSecond.lean)
   give a [weighted error](../../lean/GrossCrossings/Directional/PartnerDenseTransfer.lean)
   saving $(\delta T)^{-1/2}$ up to subpowers. This forces the
   weight of empty rows to vanish.
6. [Comparable windows](../../lean/GrossCrossings/Directional/PartnerComparable.lean)
   follow by a finite covering argument.
   [Fixed dilation](../../lean/GrossCrossings/Directional/FullDFTScaledLaw.lean)
   gives every $k>0$, including $k=2^{2/7}$ for $R=(2P)^{1/3}$,
   $h=P^{-2/7}$.

## Verification and scope

From `lean/` run

~~~sh
lake build GrossCrossings
lake env lean -DwarningAsError=true Audit.lean
~~~

The [audit](../../lean/Audit.lean) inspects the transitive dependencies
of each theorem in the new modules, allowing only `propext`,
`Classical.choice` and `Quot.sound`. For the exact signature, use

~~~lean
import GrossCrossings.Directional.PartnerLaw
#print GrossCrossings.Directional.PartnerLaw.threshold
#print axioms GrossCrossings.Directional.PartnerLaw.threshold
~~~

The theorem controls presence. The [continuous comparison law](law-v22.md)
describes a different observable. Neither resolves the signed
[two-coefficient sum](diagonal-v20.md#6-what-remains) needed for a
return result at primes. The exponent $2/7$ in that question remains open.
For that problem see the [narrower arc estimate](thinner-arcs-v23.md)
and the [height law for two positive energies](height-law-v23.md).
