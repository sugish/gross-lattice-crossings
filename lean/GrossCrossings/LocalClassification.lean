import GrossCrossings.QuaternionBaseChange
import GrossCrossings.RealPlace
import GrossCrossings.PadicDivision
import GrossCrossings.OddLocalSolubility
import GrossCrossings.DyadicSplit
import GrossCrossings.SplitCriterion

/-! Direct local classification of the rational algebra containing the two orders. -/

namespace GrossCrossings.LocalClassification

open scoped TensorProduct

private def changeParameter {K : Type*} [Field K] {a b : K} (h : a = b) :
    QuaternionAlgebra K (-15) 0 a ≃ₐ[K] QuaternionAlgebra K (-15) 0 b := by
  subst b
  exact AlgEquiv.refl

private noncomputable def baseChange (K : Type*) [Field K] [CharZero K] (p : ℕ) :
    (K ⊗[ℚ] Ambient.AlgebraAt (p : ℤ)) ≃ₐ[K] QuaternionAlgebra K (-15) 0 (-(p : K)) :=
  (QuaternionBaseChange.algebraEquiv K (p : ℤ)).trans
    (changeParameter (congrArg Neg.neg (Int.cast_natCast p)))

private theorem transfer_units {K A B : Type*} [Field K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (h : ∀ b : B, b ≠ 0 → IsUnit b) :
    ∀ a : A, a ≠ 0 → IsUnit a := by
  intro a ha
  have hn : e a ≠ 0 := by simpa using ha
  simpa using (h (e a) hn).map e.symm

/-- The actual scalar extensions of the rational algebra of discriminant p:
all nonzero elements are invertible over the reals and over ℚ_p, and every
other finite completion is isomorphic as an algebra to the two-by-two matrix ring. -/
theorem all_places (p : ℕ) [Fact p.Prime] (hp : 59 ≤ p)
    (hr : p % 15 = 11 ∨ p % 15 = 14) :
    (∀ a : ℝ ⊗[ℚ] Ambient.AlgebraAt (p : ℤ), a ≠ 0 → IsUnit a) ∧
    (∀ a : ℚ_[p] ⊗[ℚ] Ambient.AlgebraAt (p : ℤ), a ≠ 0 → IsUnit a) ∧
    (∀ (q : ℕ) [Fact q.Prime], q ≠ p →
      Nonempty ((ℚ_[q] ⊗[ℚ] Ambient.AlgebraAt (p : ℤ)) ≃ₐ[ℚ_[q]]
        Matrix (Fin 2) (Fin 2) ℚ_[q])) := by
  have hpos : 0 < p := by omega
  refine ⟨transfer_units (baseChange ℝ p) (fun _ h => RealPlace.isUnit_of_ne_zero
    (by exact_mod_cast hpos) h),
    transfer_units (baseChange ℚ_[p] p) (fun _ h => PadicDivision.isUnit_of_ne_zero hp hr h), ?_⟩
  intro q _ hqp
  have hb : -(p : ℚ_[q]) ≠ 0 := by exact neg_ne_zero.mpr (by exact_mod_cast hpos.ne')
  by_cases htwo : q = 2
  · subst q
    exact ⟨(baseChange ℚ_[2] p).trans (DyadicSplit.matrixEquiv _ hb)⟩
  · obtain ⟨x,y,h⟩ := OddLocalSolubility.exists_solution p (Fact.out : p.Prime) hr htwo hqp
    exact ⟨(baseChange ℚ_[q] p).trans (SplitCriterion.of_conic (by norm_num) hb
      (by simpa only [neg_mul, sub_eq_add_neg] using h))⟩

end GrossCrossings.LocalClassification
