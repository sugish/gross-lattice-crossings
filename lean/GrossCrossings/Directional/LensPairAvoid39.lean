import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! Avoid simultaneous zeros of two maps perturbed by a common complex tag. -/

namespace GrossCrossings.Directional.LensPairAvoid39

/-- The bad pairs lie in a smooth image parametrized by the base point,
one real time, and one complex scalar. -/
theorem dense {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (hdim : Module.finrank ℝ E + 3 < Module.finrank ℝ (F × F))
    (f g : E × ℝ → F) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    Dense {A : F × F | ∀ (x : E) (t : ℝ) (z : ℂ), z ≠ 0 →
      f (x, t) + z • A.1 ≠ 0 ∨ g (x, t) + z • A.2 ≠ 0} := by
  let H (w : (E × ℝ) × ℂ) := (w.2 • (-f w.1), w.2 • (-g w.1))
  have hH : ContDiff ℝ 1 H :=
    (contDiff_snd.smul (hf.comp contDiff_fst).neg).prodMk
      (contDiff_snd.smul (hg.comp contDiff_fst).neg)
  have hd : Module.finrank ℝ ((E × ℝ) × ℂ) < Module.finrank ℝ (F × F) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
      Complex.finrank_real_complex, Nat.add_assoc]
    exact hdim
  apply (hH.dense_compl_range_of_finrank_lt_finrank hd).mono
  rintro ⟨a, b⟩ hab x t z hz
  by_cases ha : f (x, t) + z • a = 0
  · right
    intro hb
    apply hab
    refine ⟨((x, t), z⁻¹), ?_⟩
    change (z⁻¹ • (-f (x, t)), z⁻¹ • (-g (x, t))) = (a, b)
    rw [eq_neg_of_add_eq_zero_left ha, eq_neg_of_add_eq_zero_left hb, neg_neg, neg_neg,
      inv_smul_smul₀ hz, inv_smul_smul₀ hz]
  · exact Or.inl ha

local notation "V" n:arg => EuclideanSpace ℂ (Fin n)

/-- For two complex input vectors and two output vectors the dimension
condition already holds when the output dimension increases by one. -/
theorem dim_iff (q n : ℕ) :
    Module.finrank ℝ (V q × V q) + 3 < Module.finrank ℝ (V n × V n) ↔ q < n := by
  simp only [Module.finrank_prod, finrank_real_of_complex, finrank_euclideanSpace_fin]
  omega

/-- Specialization to the ambient spaces of the scalar sphere actions. -/
theorem dense_lens {q n : ℕ} (hq : q < n)
    (f g : (V q × V q) × ℝ → V n) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    Dense {A : V n × V n | ∀ (x : V q × V q) (t : ℝ) (z : ℂ), z ≠ 0 →
      f (x, t) + z • A.1 ≠ 0 ∨ g (x, t) + z • A.2 ≠ 0} :=
  dense ((dim_iff q n).mpr hq) f g hf hg

#print axioms dense
#print axioms dim_iff
#print axioms dense_lens

end GrossCrossings.Directional.LensPairAvoid39
