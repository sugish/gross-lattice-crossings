import ExplicitInput
import ResidueCount

/-!
# Square summability of the full residue family
All ordinates, including coincident ones, are counted once after combining
their coefficients. No enumeration of the real line is needed.
-/
noncomputable section
namespace Variance
open GrossTail24 Multiplicity24 GrossSeries24 ResidueCount
open scoped Classical

def V : ℝ := ∑' t : ℝ, ‖b t‖ ^ 2

/-- Every nonzero coefficient appears as soon as its ordinate is in range.
At zero we use the independent real nonvanishing argument. -/
theorem mem {t r : ℝ} (ht : |t| ≤ r) (hb : b t ≠ 0) : t ∈ Spectrum.F r := by
  have hn : t ≠ 0 := by
    rintro rfl
    apply hb
    simpa [b, point] using Central24.four_real_zero (σ := 1 / 2) (by norm_num)
  refine Spectrum.mem_iff.mpr ⟨ht, hn, point t, im_point _, by norm_num, by norm_num, ?_⟩
  by_contra! h
  have hzero (χ : Char24) : analyticOrderNatAt (entireL χ) (point t) = 0 :=
    (tendsto_sub_mul_logDeriv_entireL χ (s := point t)).1.mpr (h χ)
  apply hb
  simp [b, four, coeff, hzero]

/-- Uniform energy on the truncations bounds every finite subsum on ℝ. -/
theorem summable (hm : GlueSeries.BinBound Spectrum.F b) :
    Summable (fun t : ℝ => ‖b t‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := hm
  obtain ⟨D, _, hD⟩ := MovingSeries.energy (F := Spectrum.F) b hC h
  refine summable_of_sum_le (c := D) (fun _ => sq_nonneg _) ?_
  intro s
  let r := ∑ t ∈ s, |t|
  have hr : 0 ≤ r := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hs : s.filter (fun t => ‖b t‖ ^ 2 ≠ 0) ⊆ Spectrum.F r := by
    intro t ht
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ht
    apply mem (Finset.single_le_sum (f := fun t : ℝ => |t|) (fun _ _ => abs_nonneg _) h1)
    intro he
    exact h2 (by simp [he])
  calc
    _ = ∑ t ∈ s with ‖b t‖ ^ 2 ≠ 0, ‖b t‖ ^ 2 := by rw [Finset.sum_filter_ne_zero]
    _ ≤ ∑ t ∈ Spectrum.F r, ‖b t‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := hD r hr

/-- A single nonzero combined residue makes the variance strictly positive. -/
theorem pos (hm : GlueSeries.BinBound Spectrum.F b) {γ : ℝ} (hb : b γ ≠ 0) : 0 < V := by
  exact (pow_pos (norm_pos_iff.mpr hb) 2).trans_le
    ((summable hm).le_tsum γ (fun _ _ => sq_nonneg _))

end Variance
end

#print axioms Variance.mem
#print axioms Variance.summable
#print axioms Variance.pos
