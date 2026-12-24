import GrossCrossings.Directional.HaarUnfold
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# The first-column stabilizer in the integral determinant-one group

The left cosets of H parametrize exactly the first columns. The inverse
matrix gives a Bézout witness, so all those columns are primitive. Only
surjectivity onto primitive columns uses the completion input. In dimension
one this input would be false, since the negative unit cannot occur.
-/

namespace GrossCrossings.Directional.HaarStabilizer

open HaarUnfold

noncomputable section

variable {n : ℕ}

/-- The standard vector with a one in coordinate zero. -/
def axis (n : ℕ) : Fin (n+1) → ℝ := Pi.single 0 1

/-- The subgroup fixing the first vector, acting on the left. -/
def H (n : ℕ) : Subgroup (Γ (n+1)) := MulAction.stabilizer (Γ (n+1)) (axis n)

private def integralMatrix (g : Γ n) : Matrix.SpecialLinearGroup (Fin n) ℤ :=
  Classical.choose g.property

private theorem integralMatrix_spec (g : Γ n) :
    Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (integralMatrix g) = g.val :=
  Classical.choose_spec g.property

def firstCol (g : Γ (n+1)) : Fin (n+1) → ℤ := fun i => integralMatrix g i 0

theorem firstCol_cast (g : Γ (n+1)) (i : Fin (n+1)) :
    (firstCol g i : ℝ) = g.val i 0 :=
  congrArg (fun A : G (n+1) => A i 0) (integralMatrix_spec g)

theorem firstCol_primitive (g : Γ (n+1)) :
    ∃ w : Fin (n+1) → ℤ, ∑ i, w i * firstCol g i = 1 := by
  let A := integralMatrix g
  refine ⟨fun i => A⁻¹ 0 i, ?_⟩
  change (∑ i, (A⁻¹).val 0 i * A.val i 0) = 1
  rw [← Matrix.mul_apply, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq]

theorem axis_action (g : Γ (n+1)) :
    g • axis n = fun i => g.val i 0 := by
  rw [axis, Subgroup.smul_def, Matrix.SpecialLinearGroup.smul_def,
    Matrix.smul_eq_mulVec, Matrix.mulVec_single_one]
  rfl

theorem mem_H_iff (g : Γ (n+1)) :
    g ∈ H n ↔ (fun i => g.val i 0) = axis n := by
  rw [H, MulAction.mem_stabilizer_iff, axis_action]

theorem coset_eq_iff (g h : Γ (n+1)) :
    (QuotientGroup.mk g : Γ (n+1) ⧸ H n) = QuotientGroup.mk h ↔ firstCol g = firstCol h := by
  have he : ((QuotientGroup.mk g : Γ (n+1) ⧸ H n) = QuotientGroup.mk h) ↔
      g • axis n = h • axis n :=
    (MulAction.injective_ofQuotientStabilizer (Γ (n+1)) (axis n)).eq_iff.symm
  rw [he, axis_action, axis_action]
  constructor
  · intro e
    funext i
    apply Int.cast_injective (α := ℝ)
    rw [firstCol_cast, firstCol_cast]
    exact congrFun e i
  · intro e
    funext i
    simp only [← firstCol_cast, e]

def cosetColumn (q : Γ (n+1) ⧸ H n) : Fin (n+1) → ℤ := firstCol q.out

@[simp] theorem cosetColumn_mk (g : Γ (n+1)) :
    cosetColumn (QuotientGroup.mk g : Γ (n+1) ⧸ H n) = firstCol g :=
  (coset_eq_iff _ _).mp (QuotientGroup.out_eq' _)

theorem cosetColumn_injective :
    Function.Injective (cosetColumn (n := n)) := by
  intro p q h
  have h' := (coset_eq_iff p.out q.out).mpr h
  simpa only [QuotientGroup.out_eq'] using h'

/-- Without a completion theorem, the available columns still have a
canonical parametrization by left cosets. -/
def rangeEquiv (n : ℕ) :
    (Γ (n+1) ⧸ H n) ≃ Set.range (firstCol (n := n)) :=
  Equiv.ofBijective (fun q => ⟨cosetColumn q, q.out, rfl⟩)
    ⟨fun _ _ h => cosetColumn_injective (congrArg Subtype.val h), by
      rintro ⟨_, g, rfl⟩
      exact ⟨QuotientGroup.mk g, Subtype.ext (cosetColumn_mk g)⟩⟩

def Complete (n : ℕ) : Prop :=
  ∀ v : Fin (n+1) → ℤ, (∃ w : Fin (n+1) → ℤ, ∑ i, w i * v i = 1) →
    ∃ g : Γ (n+1), firstCol g = v

theorem complete_of_int (h : ∀ v : Fin (n+1) → ℤ,
    (∃ w : Fin (n+1) → ℤ, ∑ i, w i * v i = 1) →
      ∃ A : Matrix.SpecialLinearGroup (Fin (n+1)) ℤ, ∀ i, A i 0 = v i) :
    Complete n := by
  intro v hv
  obtain ⟨A, hA⟩ := h v hv
  let g : Γ (n+1) := ⟨Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) A, A, rfl⟩
  refine ⟨g, ?_⟩
  funext i
  apply Int.cast_injective (α := ℝ)
  rw [firstCol_cast, ← hA i]
  rfl

/-- A completion hypothesis is used only to reach all primitive vectors. -/
def equiv (h : Complete n) :
    (Γ (n+1) ⧸ H n) ≃ {v : Fin (n+1) → ℤ //
      ∃ w : Fin (n+1) → ℤ, ∑ i, w i * v i = 1} :=
  Equiv.ofBijective (fun q => ⟨cosetColumn q, firstCol_primitive q.out⟩)
    ⟨fun _ _ e => cosetColumn_injective (congrArg Subtype.val e), by
      rintro ⟨v, hv⟩
      obtain ⟨g, hg⟩ := h v hv
      exact ⟨QuotientGroup.mk g, Subtype.ext ((cosetColumn_mk g).trans hg)⟩⟩

@[simp] theorem equiv_mk (h : Complete n) (g : Γ (n+1)) :
    (equiv h (QuotientGroup.mk g : Γ (n+1) ⧸ H n)).val = firstCol g :=
  cosetColumn_mk g

end

end GrossCrossings.Directional.HaarStabilizer
