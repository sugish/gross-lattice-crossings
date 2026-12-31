import GrossCrossings.Directional.LensRep33
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod

/-! # Direct sums and common character shifts of equivariant families -/

namespace GrossCrossings.Directional.LensRep33

open LensSphere31

variable {p : ℕ} [NeZero p] {I J K M : Type}
    {a : I → ℕ} {b : J → ℕ} {c : K → ℕ} {d : M → ℕ}

/-- Take the two given equivariant families on complementary coordinate blocks. -/
theorem Rel.sum (h : Rel p a b) (h' : Rel p c d) :
    Rel p (Sum.elim a c) (Sum.elim b d) := by
  obtain ⟨U, hU, hu⟩ := h
  obtain ⟨V, hV, hv⟩ := h'
  let W (x : S p) := (LinearEquiv.sumArrowLequivProdArrow I K ℂ ℂ).trans
    (((U x).prodCongr (V x)).trans (LinearEquiv.sumArrowLequivProdArrow J M ℂ ℂ).symm)
  refine ⟨W, ?_, ?_⟩
  · have hl : Continuous (fun t : S p × (I ⊕ K → ℂ) => (t.1, fun i : I => t.2 (.inl i))) :=
      continuous_fst.prodMk (continuous_pi fun i =>
        (continuous_apply (Sum.inl i : I ⊕ K)).comp continuous_snd)
    have hr : Continuous (fun t : S p × (I ⊕ K → ℂ) => (t.1, fun i : K => t.2 (.inr i))) :=
      continuous_fst.prodMk (continuous_pi fun i =>
        (continuous_apply (Sum.inr i : I ⊕ K)).comp continuous_snd)
    apply continuous_pi
    rintro (j | m)
    · exact (continuous_apply j).comp (hU.comp hl)
    · exact (continuous_apply m).comp (hV.comp hr)
  · intro w x v
    funext i
    cases i with
    | inl j => exact congrFun (hu w x (fun i => v (.inl i))) j
    | inr m => exact congrFun (hv w x (fun i => v (.inr i))) m

private theorem act_shift (a : I → ℕ) (n : ℕ) (z : ℂ) (v : I → ℂ) :
    act (fun i => a i + n) z v = z ^ n • act a z v := by
  funext i
  simp only [act, Pi.smul_apply, smul_eq_mul, pow_add, mul_comm _ (z ^ n), mul_assoc]

/-- A common character factor commutes with each complex linear map. -/
theorem Rel.shift (h : Rel p a b) (n : ℕ) :
    Rel p (fun i => a i + n) (fun i => b i + n) := by
  obtain ⟨U, hU, hu⟩ := h
  refine ⟨U, hU, ?_⟩
  intro w x v
  rw [act_shift, act_shift, map_smul, hu]

theorem mark_sum [Fintype I] [Fintype K] (a : I → ℕ) (c : K → ℕ) :
    mark (Sum.elim a c) = mark a + mark c := by
  simp [mark, Fintype.sum_sum_type]

theorem mark_shift [Fintype I] (a : I → ℕ) (n : ℕ) :
    mark (fun i => a i + n) = mark a * Polynomial.X ^ n := by
  simp only [mark, pow_add, Finset.sum_mul]

#print axioms Rel.sum
#print axioms Rel.shift
#print axioms mark_sum
#print axioms mark_shift

end GrossCrossings.Directional.LensRep33
