import GrossCrossings.Directional.SignFiberExperiment
import GrossCrossings.Directional.SignFiberAssemblyLink
import GrossCrossings.Directional.SignFiberInverse

/-!
# Observing the prime window in the signed-hit experiment

Every count below tests actual integer translates in the given basis.
The radii are positive and may vary with n. No calibration equation for
the radius is needed in these implications. The analytic hypotheses must
hold for the chosen radii. For the disk with parameter x, the conversion
to a normalized squared-distance test is SignFiberExperiment.pass_iff_normalized.

The forward theorem uses the local row estimates. The inverse theorems
allow any score sequence and use the two moment estimates. They do not
infer either family of estimates from measurability of the experiment.
-/

namespace GrossCrossings.Directional.SignFiberObserved

open MeasureTheory Filter Topology Real Set SignFiberExperiment SignFiberPrime
  SignFiberAssemblyLink SignFiberAssemblyRate SignFiberLocation SignFiberGridMoment

noncomputable section

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {ν : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (ν n)]
  {a : ℕ} {k m R : ℕ → ℕ} {j : ℤ} {T : ℕ → ℝ} {b δ c v : ℝ}

/-- The natural subtraction needed to index the first sign makes no
change to the intended input count once the shifted size is positive. -/
theorem input_count (hc : SignFiberWindow.AtCenter (q a) m)
    (hr : Tendsto R atTop atTop) (j : ℤ) :
    ∀ᶠ n in atTop, size m R j n - 1 + 1 = size m R j n := by
  filter_upwards [(size_atTop hc hr j).eventually_ge_atTop 1] with n hn
  exact Nat.sub_add_cancel hn

/-- The observed quantity is the mass of a closed interval under the law
biased by ordered distinct hits. Every sample point retains its multiplicity. -/
def observed (ν : ∀ n, Measure (Ω n)) (E : ∀ n, Sample (Ω n) (k n))
    (R : ℕ → ℕ) (z : ℝ) (n : ℕ) : ℝ :=
  (law (ν n) (Y (E n)) (Z (E n)) (R n)).real (Iic z)

section Inverse

variable {E : ∀ n, Sample (Ω n) (k n)}

private theorem ratio_eventually
    (he : MomentEstimates ν (fun n ↦ Y (E n)) (fun n ↦ Z (E n)) R T) (z : ℝ) :
    observed ν E R z =ᶠ[atTop] fun n ↦
      truncated (ν n) (Y (E n)) (Z (E n)) (R n) z / total (ν n) (Y (E n)) (R n) := by
  obtain ⟨_, h⟩ := he 2 (by norm_num)
  filter_upwards [SignFiberShape.bounds (by norm_num) h] with n hn
  have hpos := (SignFiberInverse.calibration (SignFiberShape.F_mem (by norm_num)) hn).1
  exact law_Iic (SignFiberExperiment.weight_integrable (E n) (ν n) (R n))
    hpos (hz (E n)) z

/-- A single observation at two recovers the reciprocal of the full moment.
Positivity of the moment eventually follows from the estimates. -/
theorem inverse_iff
    (he : MomentEstimates ν (fun n ↦ Y (E n)) (fun n ↦ Z (E n)) R T) (l : ℝ) :
    Tendsto (observed ν E R 2) atTop (𝓝 l) ↔
      Tendsto (fun n ↦ 1 / total (ν n) (Y (E n)) (R n)) atTop (𝓝 (1 - l)) := by
  obtain ⟨_, h⟩ := he 2 (by norm_num)
  exact (tendsto_congr' (ratio_eventually he 2)).trans (SignFiberInverse.inverse_iff h l)

/-- For a limiting proportion below one, recover the finite moment limit. -/
theorem finite_iff_moment
    (he : MomentEstimates ν (fun n ↦ Y (E n)) (fun n ↦ Z (E n)) R T)
    {l : ℝ} (hl : l < 1) :
    Tendsto (observed ν E R 2) atTop (𝓝 l) ↔
      Tendsto (fun n ↦ total (ν n) (Y (E n)) (R n)) atTop (𝓝 (1 / (1 - l))) := by
  obtain ⟨_, h⟩ := he 2 (by norm_num)
  exact (tendsto_congr' (ratio_eventually he 2)).trans (SignFiberInverse.finite_iff_moment h hl)

/-- Proportion one corresponds exactly to divergence to positive infinity. -/
theorem infinite_iff_moment
    (he : MomentEstimates ν (fun n ↦ Y (E n)) (fun n ↦ Z (E n)) R T) :
    Tendsto (observed ν E R 2) atTop (𝓝 1) ↔
      Tendsto (fun n ↦ total (ν n) (Y (E n)) (R n)) atTop atTop := by
  obtain ⟨_, h⟩ := he 2 (by norm_num)
  exact (tendsto_congr' (ratio_eventually he 2)).trans (SignFiberInverse.infinite_iff_moment h)

/-- The same observation determines every finite nonnegative cutoff. -/
theorem recovers_profile
    (he : MomentEstimates ν (fun n ↦ Y (E n)) (fun n ↦ Z (E n)) R T)
    {l : ℝ} (hl : Tendsto (observed ν E R 2) atTop (𝓝 l)) {z : ℝ} (hZ : 0 ≤ z) :
    Tendsto (observed ν E R z) atTop (𝓝 (l * SignFiberClipped.F z)) := by
  obtain ⟨_, h⟩ := he 2 (by norm_num)
  obtain ⟨_, h'⟩ := he z hZ
  exact (SignFiberInverse.recovers_profile h hZ h' (hl.congr' (ratio_eventually he 2))).congr'
    (ratio_eventually he z).symm

end Inverse

/-- Under the local arithmetic and analytic inputs this is the joint law
of the actual count Y and normalized shortest length Z. The input length
is eventually the shifted grid size, including for negative shifts. -/
theorem joint (h : SignFiberPNT.PNT) (hc : SignFiberWindow.AtCenter (q a) m)
    (hr : Tendsto R atTop atTop)
    (hb : Tendsto (fun n ↦ SignFiberWindow.phase (q a) m (R n)) atTop (𝓝 b))
    (j : ℤ) (E : ∀ n, Sample (Ω n) (size m R j n - 1))
    (htot : ∀ n, 0 < total (ν n) (Y (E n)) (R n))
    (H : Weights (blocks m R j) (prob a) R δ c v)
    (hrows : LocalRows ν (fun n ↦ Y (E n)) (fun n ↦ Z (E n)) a m R j δ c) :
    (∀ᶠ n in atTop, size m R j n - 1 + 1 = size m R j n) ∧
    Tendsto (fun r ↦ (2 : ℝ) ^ (r - 1) / ((m r : ℝ) * log (m r))) atTop (𝓝 dStar) ∧
    0 ≤ b ∧ b ≤ 1 ∧
    Tendsto (fun n ↦ total (ν n) (Y (E n)) (R n)) atTop
      (𝓝 (1 + SignFiberWindow.excess j b)) ∧
    SignFiberWindowLaw.WeakLaw
      (fun n ↦ law (ν n) (Y (E n)) (Z (E n)) (R n))
      (SignFiberWindow.excess j b / (1 + SignFiberWindow.excess j b)) := by
  refine ⟨input_count hc hr j, ?_⟩
  exact joint_of_rows h hc hr hb j
    (fun n ↦ SignFiberExperiment.weight_integrable (E n) (ν n) (R n)) htot
    (fun n ↦ hz (E n)) (fun n ↦ hz₀ (E n) (ν n)) H hrows

/-- In the shifted prime window the directly observed fraction at two
converges to the finite component of the biased shape law. -/
theorem prime_observation (h : SignFiberPNT.PNT) (hc : SignFiberWindow.AtCenter (q a) m)
    (hr : Tendsto R atTop atTop)
    (hb : Tendsto (fun n ↦ SignFiberWindow.phase (q a) m (R n)) atTop (𝓝 b))
    (j : ℤ) (E : ∀ n, Sample (Ω n) (size m R j n - 1))
    (htot : ∀ n, 0 < total (ν n) (Y (E n)) (R n))
    (H : Weights (blocks m R j) (prob a) R δ c v)
    (hrows : LocalRows ν (fun n ↦ Y (E n)) (fun n ↦ Z (E n)) a m R j δ c) :
    Tendsto (observed ν E R 2) atTop
      (𝓝 (SignFiberWindow.excess j b / (1 + SignFiberWindow.excess j b))) := by
  have hm := (joint h hc hr hb j E htot H hrows).2.2.2.2.1
  have he := moments_of_rows hc hr H hrows
  have hp : 0 < SignFiberWindow.excess j b := exp_pos _
  have hi := hm.inv₀ (by positivity)
  apply (inverse_iff he _).mpr
  rw [show 1 - SignFiberWindow.excess j b / (1 + SignFiberWindow.excess j b) =
      1 / (1 + SignFiberWindow.excess j b) by
        rw [one_sub_div (by positivity), add_sub_cancel_right]]
  simpa only [one_div] using hi

end

end GrossCrossings.Directional.SignFiberObserved
