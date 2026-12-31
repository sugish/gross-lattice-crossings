import Mathlib.Analysis.InnerProductSpace.Continuous

/-! # Transport between nearby complex unit vectors

The correction has rank at most one. Its norm estimate gives injectivity
when the two unit vectors are less than one unit apart.
-/

noncomputable section

namespace GrossCrossings.Directional.LensTransport31

abbrev S (E : Type*) [NormedAddCommGroup E] := ↥(Metric.sphere (0 : E) 1)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Change the component along `u` to the same coefficient along `v`. -/
def A (u v : S E) (z : E) : E :=
  z + inner ℂ (u : E) z • ((v : E) - (u : E))

theorem continuous_A_apply {X : Type*} [TopologicalSpace X] {u v : X → S E} {z : X → E}
    (hu : Continuous u) (hv : Continuous v) (hz : Continuous z) :
    Continuous fun x => A (u x) (v x) (z x) :=
  hz.add (((continuous_subtype_val.comp hu).inner (𝕜 := ℂ) hz).smul
    ((continuous_subtype_val.comp hv).sub (continuous_subtype_val.comp hu)))

theorem continuous_A : Continuous (fun t : S E × S E × E => A t.1 t.2.1 t.2.2) :=
  continuous_A_apply continuous_fst continuous_snd.fst continuous_snd.snd

theorem A_self (u v : S E) : A u v (u : E) = (v : E) := by
  have hu : inner ℂ (u : E) (u : E) = 1 :=
    inner_self_eq_one_of_norm_eq_one (mem_sphere_zero_iff_norm.mp u.property)
  rw [A, hu, one_smul, ← add_sub_assoc, add_sub_cancel_left]

theorem A_same (u : S E) (z : E) : A u u z = z := by
  simp [A]

theorem A_smul (u v : S E) (c : ℂ) (z : E) : A u v (c • z) = c • A u v z := by
  rw [A, A, inner_smul_right, mul_smul, smul_add]

theorem norm_A_sub_le (u v : S E) (z : E) :
    ‖A u v z - z‖ ≤ ‖z‖ * dist u v := by
  rw [A, add_sub_cancel_left, norm_smul, dist_comm]
  change _ ≤ ‖z‖ * dist (v : E) (u : E)
  rw [dist_eq_norm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [mem_sphere_zero_iff_norm.mp u.property, one_mul] using
    (norm_inner_le_norm (𝕜 := ℂ) (u : E) z)

theorem A_ne_zero {u v : S E} {z : E} (h : dist u v < 1) (hz : z ≠ 0) :
    A u v z ≠ 0 := by
  have hlt : ‖A u v z - z‖ < ‖z‖ := by
    apply (norm_A_sub_le u v z).trans_lt
    simpa only [mul_one] using mul_lt_mul_of_pos_left h (norm_pos_iff.mpr hz)
  intro he
  rw [he, zero_sub, norm_neg] at hlt
  exact lt_irrefl _ hlt

theorem A_injective {u v : S E} (h : dist u v < 1) : Function.Injective (A u v) := by
  intro x y hxy
  by_contra hne
  apply A_ne_zero h (sub_ne_zero.mpr hne)
  rw [A, inner_sub_right, sub_smul, sub_add_sub_comm]
  exact sub_eq_zero.mpr hxy

#print axioms continuous_A
#print axioms A_self
#print axioms A_smul
#print axioms A_ne_zero
#print axioms A_injective

end GrossCrossings.Directional.LensTransport31
