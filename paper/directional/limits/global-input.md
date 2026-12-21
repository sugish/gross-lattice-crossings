# From finite ramification to a rational algebra equivalence

[`SameRamification.lean`](../../../global-lean/SameRamification.lean) proves
the following statement. Let $a,b,c,d$ be positive integers. Suppose
$(-a,-b)$ and $(-c,-d)$ are division algebras over exactly the same
$\mathbb Q_\ell$, including the test at $\ell=2$. Then the two algebras
are isomorphic over $\mathbb Q$. Positivity fixes their real type.
There is no lower bound on a prime in this statement.

## Source and versions

The external links below use Tau Ceti `v4.38.0-rc2` at
[`234714a1`](https://github.com/TauCetiProject/TauCeti/tree/234714a1a489a8e5fb9e014c0882eb7973da31ee).
The [toolchain](https://github.com/TauCetiProject/TauCeti/blob/234714a1a489a8e5fb9e014c0882eb7973da31ee/lean-toolchain) is Lean 4.38.0-rc2 and the
[manifest](https://github.com/TauCetiProject/TauCeti/blob/234714a1a489a8e5fb9e014c0882eb7973da31ee/lake-manifest.json) pins mathlib at `3b556f81`.
The [original package](../../../lean/lakefile.toml) uses mathlib
`0df444a3` and [Lean 4.33.1](../../../lean/lean-toolchain). These
environments have separate builds. The combined build imports the
[Gross lattice sources](../../../global-lean/) into Lean 4.38.0-rc2.

The [ramification API](https://github.com/TauCetiProject/TauCeti/blob/234714a1a489a8e5fb9e014c0882eb7973da31ee/TauCeti/NumberTheory/Quaternion/Ramification/Basic.lean#L220-L228)
deduces equal local ramification from an algebra equivalence. A search
for `IsRamifiedAtPrime`, `ramifiedFinitePlaces` and `quaternionClass_eq_iff`
did not locate the converse as a single theorem. Tau Ceti supplies
Hasse–Minkowski for [isotropy](https://github.com/TauCetiProject/TauCeti/blob/234714a1a489a8e5fb9e014c0882eb7973da31ee/TauCeti/NumberTheory/QuadraticForm/Global/Isotropy.lean#L95-L104)
and [isometry](https://github.com/TauCetiProject/TauCeti/blob/234714a1a489a8e5fb9e014c0882eb7973da31ee/TauCeti/NumberTheory/QuadraticForm/Global/Isometry.lean#L141-L162), including
[a rational version](https://github.com/TauCetiProject/TauCeti/blob/234714a1a489a8e5fb9e014c0882eb7973da31ee/TauCeti/NumberTheory/QuadraticForm/Global/Rat.lean#L73-L86) using the fields
$\mathbb Q_\ell$. The proof here uses the corresponding classification
by invariants, avoiding the construction of local isometries.

## Proof in terms of the external declarations

Write $u=-a$ and $v=-b$ as rational units and use the presentation
$P(u,v)=\langle-u,-v,uv\rangle$. The
[four fields of `GlobalFormInvariants`](https://github.com/TauCetiProject/TauCeti/blob/234714a1a489a8e5fb9e014c0882eb7973da31ee/TauCeti/NumberTheory/QuadraticForm/Global/Invariants.lean#L85-L100)
are computed as follows.

* Rank is three. The plain discriminant is the square class of
  $(-u)(-v)(uv)=(uv)^2$, hence zero in the additive square-class group.
* At a prime $\ell$, [`hilbertSymbol_eq_neg_one_iff_forall_isUnit`](https://github.com/TauCetiProject/TauCeti/blob/234714a1a489a8e5fb9e014c0882eb7973da31ee/TauCeti/NumberTheory/HilbertSymbol/Basic.lean#L239-L244)
  converts the division test to the sign $-1$. For a finite place $w$,
  [`isRamifiedAtPrime_natGenerator_iff`](https://github.com/TauCetiProject/TauCeti/blob/234714a1a489a8e5fb9e014c0882eb7973da31ee/TauCeti/NumberTheory/Quaternion/Ramification/Basic.lean#L359-L365)
  performs the change of indexing at the prime below $w$.
  [`finiteHasse_eq_localHasse_baseChange`](https://github.com/TauCetiProject/TauCeti/blob/234714a1a489a8e5fb9e014c0882eb7973da31ee/TauCeti/NumberTheory/QuadraticForm/Global/FiniteHasse.lean#L92-L103)
  and [`localHasse_mk_neg_neg_mul`](https://github.com/TauCetiProject/TauCeti/blob/234714a1a489a8e5fb9e014c0882eb7973da31ee/TauCeti/NumberTheory/LocalField/QuadraticForm/Brauer.lean#L61-L68)
  give $(u,v)_w(-1,-1)_w$. The second factor is independent of the presentation.
  The [scaled ternary calculations](https://github.com/TauCetiProject/TauCeti/blob/234714a1a489a8e5fb9e014c0882eb7973da31ee/TauCeti/NumberTheory/QuadraticForm/Global/Rank/Three.lean#L41-L90)
  are private, so the file proves the two unscaled identities directly.
* The real positive index is three by
  [`realPositiveIndex_eq_sigPos_rat`](https://github.com/TauCetiProject/TauCeti/blob/234714a1a489a8e5fb9e014c0882eb7973da31ee/TauCeti/NumberTheory/QuadraticForm/Global/Rat.lean#L53-L62)
  and positivity of all three diagonal coefficients.

Equal data imply equal classes by
[`RegularFormClass.globalInvariants_injective`](https://github.com/TauCetiProject/TauCeti/blob/234714a1a489a8e5fb9e014c0882eb7973da31ee/TauCeti/NumberTheory/QuadraticForm/Global/CompleteInvariant.lean#L138-L151).
Applying [`hasseInvariant_mk_neg_neg_mul`](https://github.com/TauCetiProject/TauCeti/blob/234714a1a489a8e5fb9e014c0882eb7973da31ee/TauCeti/LinearAlgebra/QuadraticForm/RegularFormClass/Hasse/Basic.lean#L302-L310)
gives equal products $[(u,v)]\cdot[(-1,-1)]$ in the rational Brauer group.
Right cancellation and [`quaternionClass_eq_iff`](https://github.com/TauCetiProject/TauCeti/blob/234714a1a489a8e5fb9e014c0882eb7973da31ee/TauCeti/Algebra/Quaternion/BrauerClass.lean#L174-L182)
give the required `Nonempty` algebra equivalence.

## From a specified algebra to the cutoff

[Intrinsic](../../../global-lean/Intrinsic.lean) starts from the dimension,
center and division sets of the given rational subalgebra of the Hamilton
quaternions. It produces a symbol presentation internally.
[ArbitraryModel](../../../global-lean/ArbitraryModel.lean) applies the
classification just proved to every trace-basis order. At primes
$p\ge138240$ this gives the previously required rational equivalence.
At $p\ge1468408$ the maximum over the specified algebra equals the
matrix cutoff and is attained. See the
[combined build and axiom audit](../../../global-lean/README.md).
