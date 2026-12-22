import GrossCrossings.Directional.SignFiberObserved
import GrossCrossings.Directional.SignFiberBoundary

/-!
# One prime window, two scales of the observed shape

The location and the edge law require no limiting rounding phase.
A phase limit fixes the mixing weight and the factorial moment limit.
No positivity is required of any of the finitely many initial moments.
The two local row hypotheses, one for each fixed cutoff and the second
uniform on the edge interval, are analytic inputs on the actual samples.
-/

namespace GrossCrossings.Directional.SignFiberSynthesis

open MeasureTheory Filter Topology Real Set SignFiberExperiment SignFiberGridMoment
  SignFiberWindow SignFiberPrime SignFiberAssemblyLink SignFiberWindowLaw
  SignFiberObserved SignFiberLocation

noncomputable section

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {ν : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (ν n)]
  {a : ℕ} {k m R : ℕ → ℕ} {T : ℕ → ℝ} {y : ℝ}

/-- A sequence of experiments may have no tuples at small indices.
The law is eventually a probability measure. Changing the other indices
does not change any integral limit. -/
theorem limit_of_excess
    (E : ∀ n, Sample (Ω n) (k n))
    (he : MomentEstimates ν (fun n ↦ Y (E n)) (fun n ↦ Z (E n)) R T)
    (hy : 0 ≤ y)
    (hl : Tendsto (fun n => SignFiberCrossing.C (R n) * T n) atTop (𝓝 y)) :
    Tendsto (fun n => total (ν n) (Y (E n)) (R n)) atTop (𝓝 (1+y)) ∧
    Tendsto (observed ν E R 2) atTop (𝓝 (y / (1+y))) ∧
    WeakLaw (fun n => law (ν n) (Y (E n)) (Z (E n)) (R n)) (y / (1+y)) := by
  let P (n : ℕ) := 0 < total (ν n) (Y (E n)) (R n)
  obtain ⟨_, h₂⟩ := he 2 (by norm_num)
  have hp : ∀ᶠ n in atTop, P n :=
    (SignFiberShape.bounds (by norm_num) h₂).mono fun _ hn =>
      (SignFiberInverse.calibration (SignFiberShape.F_mem (by norm_num)) hn).1
  obtain ⟨n₀,h₀⟩ := hp.exists
  let i (n : ℕ) := if P n then n else n₀
  have hi (n : ℕ) : P (i n) := by
    unfold i
    split
    · assumption
    · exact h₀
  let μ (n : ℕ) := law (ν n) (Y (E n)) (Z (E n)) (R n)
  let μ' (n : ℕ) := μ (i n)
  let inst : ∀ n, IsProbabilityMeasure (μ' n) := fun n =>
    law_probability (SignFiberExperiment.weight_integrable (E (i n)) (ν (i n)) (R (i n)))
      (hi n) (hz (E (i n)))
  have hs (n : ℕ) : ∀ᵐ x ∂μ' n, 0 ≤ x :=
    law_nonneg _ _ (hz (E (i n))) (hz₀ (E (i n)) (ν (i n)))
  have hm : SignFiberWeak.MomentInput μ' R T := by
    intro z hz'
    obtain ⟨ε, hd⟩ := he z hz'
    refine ⟨_, _, ε, hd, ?_⟩
    filter_upwards [hp] with n hn
    simp only [μ', i, if_pos hn]
    exact law_Iic (SignFiberExperiment.weight_integrable (E n) (ν n) (R n)) hn (hz (E n)) z
  obtain ⟨ht,hw⟩ := of_excess hs hm h₂ hy hl
  refine ⟨ht, (inverse_iff he _).mpr ?_, ?_⟩
  · rw [one_sub_div (by positivity), add_sub_cancel_right]
    simpa only [one_div] using ht.inv₀ (by positivity)
  · intro f hf b hb
    refine (hw f hf b hb).congr' ?_
    filter_upwards [hp] with n hn
    have hin : i n = n := if_pos hn
    change (∫ x, f x ∂μ (i n)) = (∫ x, f x ∂μ n)
    rw [hin]

/-- Both limits use the same radius, sign count, shifted prime list and
local parameters. Only the second implication uses phase convergence.
The analytic estimates are not consequences of sample measurability. -/
theorem window (h : SignFiberPNT.PNT) (hc : AtCenter (q a) m)
    (hr : Tendsto R atTop atTop) (j : ℤ)
    (E : ∀ n, Sample (Ω n) (size m R j n - 1)) :
    Tendsto (fun r => (2 : ℝ) ^ (r - 1) / ((m r : ℝ) * log (m r))) atTop (𝓝 dStar) ∧
    ∃ δ c : ℝ,
      (SignFiberUniformRows.Local (blocks m R j) (prob a) R δ c
        (fun n => truncated (ν n) (Y (E n)) (Z (E n)) (R n)) →
        SignFiberBoundary.Conclusion R
          (fun n => truncated (ν n) (Y (E n)) (Z (E n)) (R n))) ∧
      (LocalRows ν (fun n ↦ Y (E n)) (fun n ↦ Z (E n)) a m R j δ c →
        ∀ b : ℝ, Tendsto (fun n ↦ phase (q a) m (R n)) atTop (𝓝 b) →
          Tendsto (fun n => total (ν n) (Y (E n)) (R n)) atTop (𝓝 (1 + excess j b)) ∧
          Tendsto (observed ν E R 2) atTop (𝓝 (excess j b / (1 + excess j b))) ∧
          WeakLaw (fun n => law (ν n) (Y (E n)) (Z (E n)) (R n))
            (excess j b / (1 + excess j b))) := by
  have hs := SignFiberUnified.prime_scale h a
  obtain ⟨δ,c,v,H⟩ := prime_setup h hc hr j
  refine ⟨first_location (q_strictMono a) (fun i => (q_prime a i).pos) hs hc,
    δ, c, SignFiberBoundary.of_local h hc hr H, ?_⟩
  intro hrows b hb
  exact limit_of_excess E (moments_of_rows hc hr H hrows) (exp_pos _).le
    (prime_grid hs hc hr hb j)

end
end GrossCrossings.Directional.SignFiberSynthesis
