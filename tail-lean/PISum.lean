import GrossConclusion
import PITerms

/-!
# A scaled error at the heights actually used suffices
The stronger all-x, all-T estimate is unnecessary for the application.
-/
noncomputable section
namespace FromPI
open GrossTail24 ExplicitInput Filter Topology ResidueCount Variance
open Asymptotics GrossCrossings.Directional.Tail

def Matched : Prop := ∀ (χ : Char24) (d : ℕ), 1 ≤ d → negligible (err χ) d

theorem average (h : Matched) (a d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun u : ℝ => (Real.exp (-u/2) : ℂ) *
      ave a (fun χ => err χ ((d:ℝ)*Real.exp u) (Real.exp u))) atTop (𝓝 0) := by
  unfold Matched negligible at h
  have hl := (tendsto_finsetSum Finset.univ fun (χ : Char24) _ =>
    (h χ d hd).const_mul (χ (a : ZMod 24)⁻¹)).const_mul (8 : ℂ)⁻¹
  simp only [mul_zero, Finset.sum_const_zero] at hl
  refine hl.congr' ?_
  filter_upwards with u
  change (8 : ℂ)⁻¹ * (∑ χ : Char24, χ (a : ZMod 24)⁻¹ *
    ((Real.exp (-u/2) : ℂ) * err χ (d * Real.exp u) (Real.exp u))) =
      (Real.exp (-u/2) : ℂ) * ave a (fun χ => err χ (d * Real.exp u) (Real.exp u))
  rw [ave, mul_left_comm (Real.exp (-u/2) : ℂ)]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun χ _ => mul_left_comm _ _ _

theorem row_limit (h : Matched) (a d : ℕ) (ha : a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23)
    (hd : 1 ≤ d) : LongWindows.Row a d := by
  refine (average h a d hd).congr' ?_
  filter_upwards with u
  rw [split_ave, ave_main a ha, LongWindows.part, ← ave_zero a d hd]
  simp only [LogSubstitution.f, Complex.ofReal_mul]
  ring

theorem normalized (h : Matched) {γ : ℝ} (hγ : 0 < γ) (hb : b γ ≠ 0) :
    UniformFourier.Approx TailObservable.Y b (Real.log 21) γ V := by
  obtain ⟨C,hC,hm⟩ := VerifiedZeros.bins
  obtain ⟨V',_,ha⟩ := LongWindows.approx hC (hm Spectrum.F) (half_pos hγ)
    (Quantitative.in_dyadic hγ hb)
    (row_limit h _ _ (by decide) (by decide)) (row_limit h _ _ (by decide) (by decide))
    (row_limit h _ _ (by decide) (by decide)) (row_limit h _ _ (by decide) (by decide))
  exact Quantitative.sharpen ha

theorem ordinary (h : Matched) (a : ℕ) (ha : a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23) :
    (fun y => (piLT a y : ℝ) - AbelPrime.Li y / 8) =O[atTop]
      (fun y => Real.sqrt y * Real.log y) := by
  obtain ⟨C,hC,ho⟩ := VerifiedZeros.bins
  have hb := Spectrum.bin hC (ho Spectrum.F) (a : ZMod 24) 1 (by decide) (by decide)
  exact PrimeTransfer.prime_isBigO a ha
    (PsiGrowth.psi a (LogGrowth.signal_bound hb) (row_limit h a 1 ha le_rfl))

end FromPI
end
#print axioms FromPI.normalized
#print axioms FromPI.ordinary
