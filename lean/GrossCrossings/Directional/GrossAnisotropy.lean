import GrossCrossings.Directional.GrossBridge
import GrossCrossings.Directional.OrderHensel
import GrossCrossings.Directional.AdmissibleAnisotropy

/-!
# Anisotropy of the trace form at the prime discriminant

Completing the square in the coordinate of the unit avoids any choice
of square roots or any integral division by two.
-/

namespace GrossCrossings.Directional.GrossBridge

open Matrix GrossModel OrderSubring OrderGram

variable {p : ℕ} {S : Subring H}

private theorem trace_unit_entry (O : TraceBasis p S) : O.T 0 0 = 2 := by
  have h : (O.T 0 0 : ℝ) = traceGram (basisMatrix O.basis) 0 0 :=
    congrArg (fun A : Matrix Four Four ℝ => A 0 0) O.trace_eq
  apply Int.cast_injective (α := ℝ)
  rw [h]
  simp [traceGram, Matrix.mul_apply, basisMatrix, columns, O.first_eq_one,
    coords, Fin.sum_univ_succ]
  change (1:ℝ)*1 + (0*0 + (0*0 + 0*0)) = 1
  norm_num

/-- Twice the trace form is the square of the trace plus the
ternary Gross form on the last three coordinates. -/
theorem trace_complete_square {K : Type*} [CommRing K]
    (O : TraceBasis p S) (w : Four → K) :
    (2 * w 0 + ∑ i : Fin 3, (O.T 0 i.succ : K) * w i.succ)^2 +
      (fun i : Fin 3 => w i.succ) ⬝ᵥ
        ((integralGram O.T).map (fun z => (z : K)) *ᵥ fun i : Fin 3 => w i.succ)
      = 2 * (w ⬝ᵥ (O.T.map (fun z => (z : K)) *ᵥ w)) := by
  have sym (i : Four) : O.T i 0 = O.T 0 i :=
    congrArg (fun A : Matrix Four Four ℤ => A 0 i) (order_symmetric O)
  simp [dotProduct, Matrix.mulVec, integralGram, Fin.sum_univ_succ,
    trace_unit_entry O, sym]
  ring

/-- Transport the absence of nontrivial zeros from admissible
ternary Gram matrices to the trace basis of an actual order. -/
theorem trace_zero_of_admissible {K : Type*} [Field K] [CharZero K]
    (hp : 0 < p) (O : TraceBasis p S)
    (han : ∀ {N : Mat}, Admissible p N → ∀ {x : Fin 3 → K} {a : K},
      a^2 + x ⬝ᵥ (N.adjugate.map (fun z => (z : K)) *ᵥ x) = 0 → a = 0 ∧ x = 0)
    {w : Four → K} (hw : w ⬝ᵥ (O.T.map (fun z => (z : K)) *ᵥ w) = 0) :
    w = 0 := by
  obtain ⟨N,hN,hg⟩ := polar_exists hp O.toOrderBasis
  change integralGram O.T = N.adjugate at hg
  have h := trace_complete_square O w
  rw [hw, mul_zero, hg] at h
  obtain ⟨ha,hx⟩ := han hN h
  have hz (i : Fin 3) : w i.succ = 0 := congrFun hx i
  funext i
  refine Fin.cases ?_ (fun j => hz j) i
  simpa [hz] using ha

/-- At the real place the form is positive definite. Here the
discriminant parameter only needs to be positive. -/
theorem order_positive_real (hp : 0 < p) (O : TraceBasis p S)
    {w : Four → ℝ} (hw : w ≠ 0) :
    0 < w ⬝ᵥ (O.T.map (fun z => (z : ℝ)) *ᵥ w) := by
  have hd : (basisMatrix O.basis).det ≠ 0 := by
    have h := discr_real p _ _ O.trace_eq O.discriminant
    rw [traceGram_det] at h
    intro he
    rw [he, mul_zero, zero_pow (by decide)] at h
    exact (show (p : ℝ)^2 ≠ 0 by positivity) h.symm
  let y := basisMatrix O.basis *ᵥ w
  have hy : y ≠ 0 := by
    intro h
    apply hw
    apply Matrix.mulVec_injective_of_det_ne_zero hd
    rw [mulVec_zero]
    exact h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  have hpos : 0 < y ⬝ᵥ y :=
    Finset.sum_pos' (fun j _ => mul_self_nonneg (y j))
      ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩
  rw [O.trace_eq, traceGram, smul_mulVec, dotProduct_smul,
    ← mulVec_mulVec, dotProduct_transpose_mulVec, smul_eq_mul]
  exact mul_pos (by norm_num) hpos

theorem order_anisotropic_real (hp : 0 < p) (O : TraceBasis p S) :
    ¬∃ w : Four → ℝ, w ≠ 0 ∧ w ⬝ᵥ (O.T.map (fun z => (z : ℝ)) *ᵥ w) = 0 := by
  rintro ⟨w,hw,h⟩
  exact (order_positive_real hp O hw).ne' h

variable [Fact p.Prime]

/-- At the reduced discriminant the only zero is the origin. -/
theorem order_padic_zero (hs : 138240 ≤ p) (O : TraceBasis p S)
    {w : Four → ℚ_[p]} (h : w ⬝ᵥ (O.T.map (fun z => (z : ℚ_[p])) *ᵥ w) = 0) :
    w = 0 := by
  exact trace_zero_of_admissible (by omega) O (fun hN => admissible_anisotropic hs hN) h

/-- The negative counterpart of the Hensel theorem. -/
theorem order_anisotropic_padic (hs : 138240 ≤ p) (O : TraceBasis p S) :
    ¬∃ w : Four → ℚ_[p], w ≠ 0 ∧ w ⬝ᵥ (O.T.map (fun z => (z : ℚ_[p])) *ᵥ w) = 0 := by
  rintro ⟨w,hw,h⟩
  exact hw (order_padic_zero hs O h)

/-- For the trace basis of the order this characterizes all finite
places at once, including the place above two. -/
theorem order_isotropic_padic_iff {l : ℕ} [Fact l.Prime]
    (hs : 138240 ≤ p) (O : TraceBasis p S) :
    (∃ w : Four → ℚ_[l], w ≠ 0 ∧ w ⬝ᵥ (O.T.map (fun z => (z : ℚ_[l])) *ᵥ w) = 0)
      ↔ l ≠ p := by
  constructor
  · intro h he
    subst l
    exact order_anisotropic_padic hs O h
  · intro hl
    exact order_isotropic_padic (Fact.out : p.Prime) hl O

end GrossCrossings.Directional.GrossBridge
