import Mathlib

/-!
# Individual orders from a local counting estimate

The parentheses and half-open windows agree with Zeta23.ThmE.NcountL.
A finite support condition is necessary for the use of finsum. On a
compact rectangle it follows from meromorphicity alone, including if the
function is locally zero (then the order converted to a natural is zero).
-/

noncomputable section

namespace LocalMultiplicity
open Filter Set

variable {F : ℂ → ℂ}

/-- The nontrivial zeros in a right-closed interval of length one. -/
def window (F : ℂ → ℂ) (t : ℝ) : Set ℂ :=
  {ρ : ℂ | (F ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1) ∧ t < ρ.im ∧ ρ.im ≤ t + 1}

/-- The normalization of the local estimate in Zeta23.ThmE.localCountChi. -/
def LocalBound (F : ℂ → ℂ) : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ,
    (((∑ᶠ ρ ∈ window F t, (analyticOrderAt F ρ).toNat) : ℕ) : ℝ) ≤ A * Real.log (|t| + 3)

def FiniteWeights (F : ℂ → ℂ) : Prop :=
  ∀ t, (window F t ∩ Function.support (fun z => (analyticOrderAt F z).toNat)).Finite

/-- All the weights that actually contribute to the local count lie in the
support of the divisor in a compact rectangle. -/
theorem finiteWeights_of_meromorphic (hF : MeromorphicOn F univ) : FiniteWeights F := by
  intro t
  let K := (Icc (0:ℝ) 1) ×ℂ (Icc t (t + 1))
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hFK : MeromorphicOn F K := fun z _ => hF z (mem_univ z)
  apply ((MeromorphicOn.divisor F K).finiteSupport hK).subset
  rintro ρ ⟨⟨⟨_, hr, hr'⟩, hi, hi'⟩, hρ⟩
  have hmem : ρ ∈ K := ⟨⟨hr.le, hr'.le⟩, hi.le, hi'⟩
  change (analyticOrderAt F ρ).toNat ≠ 0 at hρ
  have ha : AnalyticAt ℂ F ρ := by
    by_contra h
    apply hρ
    rw [analyticOrderAt_eq_zero.mpr (.inl h)]
    simp
  rw [Function.mem_support, MeromorphicOn.divisor_apply hFK hmem, ha.meromorphicOrderAt_eq]
  have hne : analyticOrderAt F ρ ≠ ⊤ := by
    intro h
    exact hρ (by simp [h])
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hn] at hρ ⊢
  simpa using hρ

/-- A point need not be a zero. At a nonzero point its order is zero. -/
theorem order_le_window (hfin : FiniteWeights F) (γ : ℝ) :
    (analyticOrderAt F (1/2 + (γ:ℂ)*Complex.I)).toNat ≤
      ∑ᶠ ρ ∈ window F (γ-1), (analyticOrderAt F ρ).toNat := by
  let z : ℂ := 1/2 + (γ:ℂ)*Complex.I
  by_cases hz : (analyticOrderAt F z).toNat = 0
  · exact hz.le.trans (Nat.zero_le _)
  have hzero : F z = 0 := by
    by_contra h
    apply hz
    rw [analyticOrderAt_eq_zero.mpr (.inr h)]
    simp
  have hzre : z.re = 1/2 := by norm_num [z]
  have hzim : z.im = γ := by norm_num [z]
  have hw : z ∈ window F (γ-1) := by
    exact ⟨⟨hzero, by linarith, by linarith⟩, by linarith, by linarith⟩
  rw [finsum_mem_eq_sum _ (hfin (γ-1))]
  exact Finset.single_le_sum (f := fun ρ => (analyticOrderAt F ρ).toNat)
    (fun _ _ => Nat.zero_le _) ((hfin (γ-1)).mem_toFinset.mpr ⟨hw, hz⟩)

/-- The constant K can be chosen to be twice the local counting constant.
The conclusion is uniform in all ordinates γ in (T, 2T]. -/
theorem bound_of_finiteWeights (hfin : FiniteWeights F) (hcount : LocalBound F) :
    ∃ K > 0, ∀ᶠ T : ℝ in atTop, ∀ γ : ℝ, T < γ → γ ≤ 2 * T →
      ((analyticOrderAt F (1/2 + (γ:ℂ)*Complex.I)).toNat : ℝ) ≤ K * Real.log T := by
  obtain ⟨A, hA, H⟩ := hcount
  refine ⟨2 * A, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (3:ℝ)] with T hT
  intro γ hγ hγ'
  have hu : |γ - 1| + 3 ≤ T ^ 2 := by
    rw [abs_of_nonneg (by linarith : 0 ≤ γ - 1)]
    nlinarith
  have hl := Real.log_le_log (by positivity) hu
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  calc
    _ ≤ (((∑ᶠ ρ ∈ window F (γ-1), (analyticOrderAt F ρ).toNat) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (order_le_window hfin γ)
    _ ≤ A * Real.log (|γ - 1| + 3) := H (γ-1)
    _ ≤ A * (2 * Real.log T) := mul_le_mul_of_nonneg_left hl (by linarith)
    _ = _ := by ring

theorem window_bound (hfin : ∀ t, (window F t).Finite) (hcount : LocalBound F) :
    ∃ K > 0, ∀ᶠ T : ℝ in atTop, ∀ γ : ℝ, T < γ → γ ≤ 2 * T →
      ((analyticOrderAt F (1/2 + (γ:ℂ)*Complex.I)).toNat : ℝ) ≤ K * Real.log T :=
  bound_of_finiteWeights (fun t => (hfin t).subset inter_subset_left) hcount

theorem meromorphic_bound (hF : MeromorphicOn F univ) (hcount : LocalBound F) :
    ∃ K > 0, ∀ᶠ T : ℝ in atTop, ∀ γ : ℝ, T < γ → γ ≤ 2 * T →
      ((analyticOrderAt F (1/2 + (γ:ℂ)*Complex.I)).toNat : ℝ) ≤ K * Real.log T :=
  bound_of_finiteWeights (finiteWeights_of_meromorphic hF) hcount

theorem analytic_bound (hF : AnalyticOnNhd ℂ F univ) (hcount : LocalBound F) :
    ∃ K > 0, ∀ᶠ T : ℝ in atTop, ∀ γ : ℝ, T < γ → γ ≤ 2 * T →
      ((analyticOrderAt F (1/2 + (γ:ℂ)*Complex.I)).toNat : ℝ) ≤ K * Real.log T :=
  meromorphic_bound hF.meromorphicOn hcount

end LocalMultiplicity
end

#print axioms LocalMultiplicity.finiteWeights_of_meromorphic
#print axioms LocalMultiplicity.order_le_window
#print axioms LocalMultiplicity.bound_of_finiteWeights
#print axioms LocalMultiplicity.window_bound
#print axioms LocalMultiplicity.meromorphic_bound
#print axioms LocalMultiplicity.analytic_bound
