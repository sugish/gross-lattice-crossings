import GrossCrossings.Directional.LensAvoid31
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace GrossCrossings.Directional.LensDouble37

private abbrev Params (E : Type*) := E × ℝ × ℝ × ℝ × ℂ

/-- A dense set of affine perturbations avoids two distinct zeros with
the same nonzero complex multiplier. Using independent inverse parameters
keeps the parametrization of the bad pairs smooth everywhere. -/
theorem dense {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (hdim : Module.finrank ℝ E + 5 < Module.finrank ℝ (F × F))
    (g : E × ℝ → F) (hg : ContDiff ℝ 1 g) :
    Dense {ab : F × F | ∀ (x : E) (t u : ℝ) (z : ℂ), t ≠ u → z ≠ 0 →
      g (x, t) + z • (ab.1 + t • ab.2) ≠ 0 ∨ g (x, u) + z • (ab.1 + u • ab.2) ≠ 0} := by
  let f (w : Params E) := w.2.2.2.2 • (-g (w.1, w.2.1))
  let h (w : Params E) := w.2.2.2.2 • (-g (w.1, w.2.2.1))
  let B (w : Params E) := w.2.2.2.1 • (f w - h w)
  let H (w : Params E) := (f w - w.2.1 • B w, B w)
  have ht : ContDiff ℝ 1 (fun w : Params E => w.2.1) := contDiff_snd.fst
  have hu : ContDiff ℝ 1 (fun w : Params E => w.2.2.1) := contDiff_snd.snd.fst
  have hs : ContDiff ℝ 1 (fun w : Params E => w.2.2.2.1) := contDiff_snd.snd.snd.fst
  have hv : ContDiff ℝ 1 (fun w : Params E => w.2.2.2.2) := contDiff_snd.snd.snd.snd
  have hf : ContDiff ℝ 1 f := hv.smul (hg.comp (contDiff_fst.prodMk ht)).neg
  have hh : ContDiff ℝ 1 h := hv.smul (hg.comp (contDiff_fst.prodMk hu)).neg
  have hB : ContDiff ℝ 1 B := hs.smul (hf.sub hh)
  have hH : ContDiff ℝ 1 H := (hf.sub (ht.smul hB)).prodMk hB
  have hd : Module.finrank ℝ (Params E) < Module.finrank ℝ (F × F) := by
    unfold Params
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_self, Complex.finrank_real_complex]
    exact hdim
  apply (hH.dense_compl_range_of_finrank_lt_finrank hd).mono
  rintro ⟨a, b⟩ hab x t u z htu hz
  by_cases h₁ : g (x, t) + z • (a + t • b) = 0
  · right
    intro h₂
    apply hab
    let w : Params E := (x, t, u, (t-u)⁻¹, z⁻¹)
    have ht' : f w = a + t • b := by
      change z⁻¹ • (-g (x, t)) = _
      rw [eq_neg_of_add_eq_zero_left h₁, neg_neg, inv_smul_smul₀ hz]
    have hu' : h w = a + u • b := by
      change z⁻¹ • (-g (x, u)) = _
      rw [eq_neg_of_add_eq_zero_left h₂, neg_neg, inv_smul_smul₀ hz]
    have hb : B w = b := by
      change (t-u)⁻¹ • (f w - h w) = b
      rw [ht', hu', add_sub_add_left_eq_sub, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.mpr htu)]
    refine ⟨w, ?_⟩
    change (f w - t • B w, B w) = (a, b)
    rw [ht', hb, add_sub_cancel_right]
  · exact Or.inl h₁

#print axioms dense

end GrossCrossings.Directional.LensDouble37
