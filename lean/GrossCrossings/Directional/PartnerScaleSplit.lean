import GrossCrossings.Directional.PartnerScaleMajorant

/-!
# Exact finite split of the centered partner count

The small divisors can be summed over the same interval on every row,
because the sample and its main term vanish separately outside that row.
The large divisors remain on their original finite support.
-/

namespace GrossCrossings.Directional.PartnerScale
open Finset ArithmeticFunction PartnerPoisson MeasureTheory
open scoped ArithmeticFunction.Moebius

variable (s : Finset ℕ) (m : ℕ → ℕ) (D : ℕ)

theorem partners_off_row {b : ℕ} (hpos : ∀ E ∈ s, 0 < E) (hb : b ∉ rowDivisors s D) :
    partners s D b = ∅ := by
  rw [← slice_partners s D b hpos]
  refine eq_empty_iff_forall_notMem.mpr ?_
  intro E hE
  exact hb (mem_biUnion.mpr ⟨E, (mem_filter.mp hE).1, (mem_filter.mp hE).2⟩)

/-- The cutoff is inclusive on the common small interval and strict on
the finite tail. There is no lower bound on the cutoff. -/
theorem centered_eq_split (j : ZMod D) (P : ℕ) {x R A B : ℝ} {ψ : ℝ → ℝ}
    (hx : 0 < x) (hR : 0 < R) (hpos : ∀ E ∈ s, 0 < E)
    (hsupp : ∀ t, ψ t ≠ 0 → A ≤ t ∧ t ≤ B) :
    PartnerIncidence.smooth s m x R ψ D j.val - smoothMean s m x R (∫ z, ψ z) D =
      (∑ b ∈ Icc 1 P, (μ b : ℝ) * (sample s b (x / R ^ 2) ψ m j -
        mainTerm s D b (x / R ^ 2) ψ m)) +
      ∑ b ∈ (rowDivisors s D).filter (P < ·), (μ b : ℝ) *
        (sample s b (x / R ^ 2) ψ m j - mainTerm s D b (x / R ^ 2) ψ m) := by
  rw [centered_eq_sum_sample s m D j hx hR hpos hsupp]
  let f (b : ℕ) := (μ b : ℝ) * (sample s b (x / R ^ 2) ψ m j -
    mainTerm s D b (x / R ^ 2) ψ m)
  have hsplit : (∑ b ∈ rowDivisors s D with b ≤ P, f b) +
      (∑ b ∈ rowDivisors s D with P < b, f b) = ∑ b ∈ rowDivisors s D, f b := by
    simpa only [not_le] using sum_filter_add_sum_filter_not (rowDivisors s D)
      (fun b : ℕ => b ≤ P) f
  have hsub : (rowDivisors s D).filter (· ≤ P) ⊆ Icc 1 P := by
    intro b hb
    obtain ⟨hm, hle⟩ := mem_filter.mp hb
    obtain ⟨E, _, hd⟩ := mem_biUnion.mp hm
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, hle⟩
  have hsmall : (∑ b ∈ rowDivisors s D with b ≤ P, f b) = ∑ b ∈ Icc 1 P, f b := by
    refine sum_subset hsub ?_
    intro b hb hn
    have hoff : b ∉ rowDivisors s D := fun h => hn (mem_filter.mpr ⟨h, (mem_Icc.mp hb).2⟩)
    simp [f, sample, mainTerm, partners_off_row s D hpos hoff]
  rw [hsmall] at hsplit
  exact hsplit.symm

end GrossCrossings.Directional.PartnerScale
