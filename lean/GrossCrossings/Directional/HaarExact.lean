import GrossCrossings.Directional.HaarDomain
import GrossCrossings.Directional.WindowBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Exact orbit representatives and the determinant rescaling of a column -/

namespace GrossCrossings.Directional.HaarExact
open MeasureTheory HaarDomain WindowBasis
open scoped ENNReal
noncomputable section

/-- Every right orbit has a unique representative, even on chart boundaries.
The same domain works for every measure. -/
theorem exists_domain (n : ℕ) [MeasurableSpace (G n)] [BorelSpace (G n)] :
    ∃ D : Set (G n), MeasurableSet D ∧
      (∀ g : G n, ∃! γ : Γ n, g * γ.val ∈ D) ∧
      ∀ μ : Measure (G n), IsFundamentalDomain (Γ n).op D μ := by
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  let : SecondCountableTopology (G n) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology
  have hc := (Γ n).isQuotientCoveringMap (discrete n)
  let : ContinuousConstSMul (Γ n).op (G n) := hc.toContinuousConstSMul
  obtain ⟨D,hD,hx⟩ := transversal hc.disjoint
  refine ⟨D,hD,?_,fun _ => IsFundamentalDomain.mk' hD.nullMeasurableSet hx⟩
  intro g
  obtain ⟨γ,hγ,hu⟩ := hx g
  refine ⟨⟨γ.val.unop,γ.property⟩,hγ,?_⟩
  intro δ hδ
  have he := hu (⟨MulOpposite.op δ.val,δ.property⟩ : (Γ n).op) hδ
  exact Subtype.ext (congrArg (fun x : (Γ n).op => x.val.unop) he)

variable {n : ℕ} {t : ℝ}

/-- The reciprocal (n+1)-st root multiplies the pushforward volume by t. -/
theorem scale_map (n : ℕ) (ht : 0 < t) :
    Measure.map (fun x : E (n+1) => t ^ (-(((n+1:ℕ):ℝ)⁻¹)) • x) volume =
      ENNReal.ofReal t • (volume : Measure (E (n+1))) := by
  let r := t ^ (-(((n+1:ℕ):ℝ)⁻¹))
  have hr : 0 < r := Real.rpow_pos_of_pos ht _
  have he : r ^ (n+1) = t⁻¹ := by
    unfold r
    rw [Real.rpow_neg ht.le, inv_pow,
      Real.rpow_inv_natCast_pow ht.le (Nat.succ_ne_zero n)]
  change Measure.map (r • ·) (volume : Measure (E (n+1))) = _
  rw [Measure.map_addHaar_smul volume hr.ne', finrank_euclideanSpace, Fintype.card_fin,
    he, inv_inv, abs_of_pos ht]

/-- The rescaling identity holds without any finiteness assumption on the
nonnegative integral. -/
theorem scale {f : E (n+1) → ℝ≥0∞} (hf : Measurable f) (ht : 0 < t) :
    (∫⁻ x : E (n+1), f (t ^ (-(((n+1:ℕ):ℝ)⁻¹)) • x)) =
      ENNReal.ofReal t * ∫⁻ x, f x := by
  rw [← lintegral_map hf (measurable_const_smul _), scale_map n ht,
    lintegral_smul_measure, smul_eq_mul]

end
end GrossCrossings.Directional.HaarExact
