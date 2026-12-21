import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.LocalField.QuadraticForm.Brauer
import TauCeti.NumberTheory.QuadraticForm.Global.CompleteInvariant
import TauCeti.NumberTheory.QuadraticForm.Global.Rat
import TauCeti.NumberTheory.Quaternion.Ramification.Basic

/-!
# Definite rational quaternion symbols with the same finite ramification

Standalone file targeting TauCetiProject/TauCeti v4.38.0-rc2 at
234714a1a489a8e5fb9e014c0882eb7973da31ee.

The pure norm presentation has global discriminant one modulo squares.
Its finite Hasse signs determine its isometry class once all three
coefficients are positive. The Brauer-valued Hasse invariant of this
class recovers the quaternion class up to a fixed factor.
-/

noncomputable section

open IsDedekindDomain NumberField
open TauCeti
open TauCeti.NumberField.QuadraticForm (GlobalFormInvariants)
open TauCeti.QuaternionAlgebra

namespace GrossCrossings.Directional.GrossBridge

section PureNorm

variable {K : Type*} [Field K]

private abbrev purePresentation (a b : Kˣ) : RegularFormPresentation K :=
  ⟨3, ![-a, -b, a * b]⟩

private abbrev pureClass (a b : Kˣ) : RegularFormClass K :=
  Quotient.mk (regularFormSetoid K) (purePresentation a b)

variable [NumberField K]

private theorem pure_discr (a b : Kˣ) :
    (pureClass a b).globalInvariants.discr = 0 := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  rw [RegularFormClass.discr_globalInvariants, RegularFormClass.discr_mk]
  apply (squareClass_eq_zero_iff _).mpr
  refine ⟨a * b, ?_⟩
  change (∏ i : Fin 3, ![-a, -b, a * b] i) = (a * b) * (a * b)
  rw [Fin.prod_univ_three]
  apply Units.ext
  simp

-- Work over a general number field so the algebra structure used here is
-- the one defining the completion at v.
private theorem pure_finiteHasse (a b : Kˣ) (v : HeightOneSpectrum (𝓞 K)) :
    (pureClass a b).globalInvariants.finiteHasse v =
      hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b) *
        hilbertSymbol (-1 : (v.adicCompletion K)ˣ) (-1) := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let : Invertible (2 : v.adicCompletion K) := invertibleOfNonzero two_ne_zero
  have hp : (purePresentation a b).baseChange (v.adicCompletion K) =
      purePresentation (v.unitAtFinitePlace a) (v.unitAtFinitePlace b) := by
    rw [RegularFormPresentation.baseChange_def]
    dsimp only [purePresentation]
    congr 1
    funext i
    fin_cases i <;> apply Units.ext <;> simp
  rw [RegularFormClass.globalInvariants_mk, _root_.QuadraticForm.globalInvariants_finiteHasse,
    _root_.QuadraticForm.finiteHasse_eq_localHasse_baseChange, formClass_presentedForm,
    RegularFormClass.baseChange_mk, hp]
  exact RegularFormClass.localHasse_mk_neg_neg_mul (v.unitAtFinitePlace a) (v.unitAtFinitePlace b)

end PureNorm

private theorem pure_realPositiveIndex (a b : ℚˣ) (ha : (a : ℚ) < 0) (hb : (b : ℚ) < 0)
    (w : {w : InfinitePlace ℚ // w.IsReal}) :
    (pureClass a b).globalInvariants.realPositiveIndex w = 3 := by
  rw [RegularFormClass.globalInvariants_mk, _root_.QuadraticForm.globalInvariants_realPositiveIndex,
    _root_.QuadraticForm.realPositiveIndex_eq_sigPos_rat, presentedForm_eq_weightedSumSquares_coe,
    _root_.QuadraticForm.sigPos_weightedSumSquares]
  have hpos : {i : Fin 3 | 0 < ((![-a, -b, a * b] i : ℚˣ) : ℚ)} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro i
    fin_cases i
    · exact neg_pos.mpr ha
    · exact neg_pos.mpr hb
    · exact mul_pos_of_neg_of_neg ha hb
  rw [hpos]
  simp

private theorem pureClass_eq (a b c d : ℚˣ)
    (ha : (a : ℚ) < 0) (hb : (b : ℚ) < 0) (hc : (c : ℚ) < 0) (hd : (d : ℚ) < 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 ℚ), IsRamifiedAt a b v ↔ IsRamifiedAt c d v) :
    pureClass a b = pureClass c d := by
  apply RegularFormClass.globalInvariants_injective
  refine GlobalFormInvariants.ext ?_ ?_ (funext fun v => ?_) (funext fun w => ?_)
  · rw [RegularFormClass.rank_globalInvariants, RegularFormClass.rank_globalInvariants,
      RegularFormClass.rank_mk, RegularFormClass.rank_mk]
  · rw [pure_discr, pure_discr]
  · rw [pure_finiteHasse, pure_finiteHasse]
    by_cases hv : IsRamifiedAt a b v
    · rw [isRamifiedAt_def.mp hv, isRamifiedAt_def.mp ((h v).mp hv)]
    · rw [not_isRamifiedAt_iff.mp hv, not_isRamifiedAt_iff.mp (mt (h v).mpr hv)]
  · rw [pure_realPositiveIndex a b ha hb, pure_realPositiveIndex c d hc hd]

private def negUnit (n : ℕ) (hn : 0 < n) : ℚˣ :=
  Units.mk0 (-(n : ℚ)) (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne'))

private theorem negUnit_neg (n : ℕ) (hn : 0 < n) : (negUnit n hn : ℚ) < 0 :=
  neg_lt_zero.mpr (Nat.cast_pos.mpr hn)

private theorem ramified_negUnit_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (ℓ : ℕ) [Fact ℓ.Prime] :
    IsRamifiedAtPrime (negUnit a ha) (negUnit b hb) ℓ ↔
      ∀ x : QuaternionAlgebra ℚ_[ℓ] (-(a : ℚ_[ℓ])) 0 (-(b : ℚ_[ℓ])), x ≠ 0 → IsUnit x := by
  let : Invertible (2 : ℚ_[ℓ]) := invertibleOfNonzero two_ne_zero
  have hmap (n : ℕ) (hn : 0 < n) :
      (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom (negUnit n hn) : ℚ_[ℓ]) = -(n : ℚ_[ℓ]) := by
    change algebraMap ℚ ℚ_[ℓ] (-(n : ℚ)) = _
    rw [map_neg, map_natCast]
  rw [isRamifiedAtPrime_def, hilbertSymbol_eq_neg_one_iff_forall_isUnit, hmap, hmap]

/-- Two definite symbols with positive natural parameters are isomorphic over ℚ
if they are division algebras at exactly the same finite primes. -/
theorem same_ramification {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d)
    (h : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      (∀ x : QuaternionAlgebra ℚ_[ℓ] (-(a : ℚ_[ℓ])) 0 (-(b : ℚ_[ℓ])), x ≠ 0 → IsUnit x) ↔
      (∀ x : QuaternionAlgebra ℚ_[ℓ] (-(c : ℚ_[ℓ])) 0 (-(d : ℚ_[ℓ])), x ≠ 0 → IsUnit x)) :
    Nonempty (QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(b : ℚ)) ≃ₐ[ℚ]
      QuaternionAlgebra ℚ (-(c : ℚ)) 0 (-(d : ℚ))) := by
  let : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  have hfin (v : HeightOneSpectrum (𝓞 ℚ)) :
      IsRamifiedAt (negUnit a ha) (negUnit b hb) v ↔
        IsRamifiedAt (negUnit c hc) (negUnit d hd) v := by
    rw [← isRamifiedAtPrime_natGenerator_iff, ← isRamifiedAtPrime_natGenerator_iff,
      ramified_negUnit_iff, ramified_negUnit_iff]
    exact h (Rat.HeightOneSpectrum.natGenerator v)
  have heq := pureClass_eq _ _ _ _ (negUnit_neg a ha) (negUnit_neg b hb)
    (negUnit_neg c hc) (negUnit_neg d hd) hfin
  have hbrauer := congrArg RegularFormClass.hasseInvariant heq
  rw [RegularFormClass.hasseInvariant_mk_neg_neg_mul,
    RegularFormClass.hasseInvariant_mk_neg_neg_mul] at hbrauer
  exact (TauCeti.BrauerGroup.quaternionClass_eq_iff (negUnit a ha) (negUnit b hb)
    (negUnit c hc) (negUnit d hd)).mp (mul_right_cancel hbrauer)

end GrossCrossings.Directional.GrossBridge

end
