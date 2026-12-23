import GrossCrossings.Directional.SignFiberGeneralWeights
import GrossCrossings.Directional.SignFiberGeneralPower
import GrossCrossings.Directional.SignFiberGridMoment

/-!
# Selected entries at either critical window

The offsets need only be bounded. The coefficient A in the crossing
can be the full geometric weight or the weight beyond the diameter.
The actual experiment must still identify its two moments with the
integrated rows and supply the local bounds in those rows.
-/

namespace GrossCrossings.Directional.SignFiberGeneral

open Filter Topology Finset Real MeasureTheory SignFiberCrossing SignFiberLocation
  SignFiberRounding SignFiberAssembly SignFiberAssemblyRate
noncomputable section

variable {p m R k : ℕ → ℕ} {A : ℕ → ℝ} {a c B : ℝ}

/-- The same critical ratio holds throughout any bounded neighborhood
of the interpolated center. No phase limit is needed. -/
theorem Scale.nearby (h : Scale p c) (ha : Power A a) (hm : Cross p A m)
    (hr : Tendsto R atTop atTop)
    (hk : ∀ᶠ i in atTop, |(k i:ℝ) - μ p A m (R i)| ≤ B) :
    Tendsto k atTop atTop ∧
    Tendsto (fun i => (2:ℝ)^(R i-1) / ((k i : ℝ) * log (k i))) atTop (𝓝 (c*dStar)) := by
  have hx : Tendsto (fun i => (m (R i):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((h.escape hm).comp hr)
  have hb : ∀ᶠ i in atTop, (m (R i):ℝ) + (-B-1) ≤ k i ∧ (k i:ℝ) ≤ (m (R i):ℝ) + B := by
    filter_upwards [hk, hr.eventually hm] with i hi hj
    obtain ⟨h₁,h₂⟩ := abs_le.mp hi
    obtain ⟨h₃,h₄⟩ := center_mem hj
    unfold μ at h₁ h₂
    constructor <;> linarith
  have hkt : Tendsto k atTop atTop := by
    refine tendsto_atTop.mpr fun j => ?_
    filter_upwards [hb, hx.eventually_ge_atTop ((j:ℝ)+B+1)] with i hi hj
    exact Nat.cast_le (α := ℝ) |>.mp (by linarith [hi.1] : (j:ℝ) ≤ k i)
  refine ⟨hkt,?_⟩
  have ht : Tendsto (fun i => ((k i:ℝ) * log (k i)) /
      ((m (R i):ℝ) * log (m (R i)))) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (SignFiberShift.translate_scale hx (-B-1)) (SignFiberShift.translate_scale hx B) ?_ ?_
    · filter_upwards [hb, hx.eventually_gt_atTop 1, hx.eventually_gt_atTop (B+2)]
        with i hi hx₁ hx₂
      have hl := log_pos hx₁
      have hp : 1 < (m (R i):ℝ) + (-B-1) := by linarith
      exact div_le_div_of_nonneg_right
        (mul_le_mul hi.1 (log_le_log (zero_lt_one.trans hp) hi.1) (log_pos hp).le
          (Nat.cast_nonneg _)) (by positivity)
    · filter_upwards [hb, hx.eventually_gt_atTop 1, hkt.eventually_gt_atTop 1]
        with i hi hx₁ hx₂
      have hl := log_pos hx₁
      have hp : 1 < (k i : ℝ) := by exact_mod_cast hx₂
      exact div_le_div_of_nonneg_right
        (mul_le_mul hi.2 (log_le_log (zero_lt_one.trans hp) hi.2) (log_pos hp).le
          ((Nat.cast_nonneg _).trans hi.2)) (by positivity)
  have hu := ((h.location ha hm).comp hr).div ht one_ne_zero
  rw [div_one] at hu
  refine hu.congr' ?_
  filter_upwards [hx.eventually_gt_atTop 1] with i hi
  exact div_div_div_cancel_right₀ (mul_pos (zero_lt_one.trans hi) (log_pos hi)).ne' _ _

/-- Both windows admit a common tail tilt and cutoff for all truncations
of the experiment along the given sequence. Local probabilities need
only be bounded above by the selected ones. -/
theorem Scale.nearby_weights (h : Scale p c) (ha : Power A a) (hm : Cross p A m)
    (hr : Tendsto R atTop atTop)
    (hk : ∀ᶠ i in atTop, |(k i:ℝ) - μ p A m (R i)| ≤ B) {α : ℕ → ℕ → ℝ}
    (hα : ∀ᶠ i in atTop, ∀ j ∈ range (k i), 0 ≤ α i j ∧ α i j ≤ 1 / ((p j:ℝ) + 1)) :
    ∃ δ γ v, Weights (fun i => range (k i)) α R δ γ v := by
  obtain ⟨hkt,hs⟩ := h.nearby ha hm hr hk
  exact h.weights hkt hs hα

def selected (p : ℕ → ℕ) (_i j : ℕ) := 1 / ((p j:ℝ)+1)

/-- On the selected list the assembled score is the very same finite
product that defines both interpolated centers. -/
theorem selected_score (p : ℕ → ℕ) (i r : ℕ) {k : ℕ} (hk : 0 < k) :
    SignFiberFormula.score (range k) (selected p i) r = T p (2^(r-1)) k := by
  rw [SignFiberFormula.score, card_range, T_eq p _ hk, P]
  refine congrArg (· / (2:ℝ)^(k-1)) (prod_congr rfl fun j _ => ?_)
  unfold selected
  field_simp
  ring

variable {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
  {ν : ∀ i, Measure (Ω i)} {X : ∀ i, Ω i → ℕ} {Z : ∀ i, Ω i → ℝ}
  {δ γ v : ℝ}

/-- The empirical identification and local bounds are explicit. The
cutoffs may have different error constants and starting indices. -/
def SelectedRows (ν : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℕ) (Z : ∀ i, Ω i → ℝ)
    (p k R : ℕ → ℕ) (δ γ : ℝ) : Prop :=
  ∀ z : ℝ, 0 ≤ z → ∃ (L : Rates γ) (D : ℕ → ℕ) (cut all : ℕ → Data ℕ),
    ∀ᶠ i in atTop,
      Rows L (range (k i)) (R i) (D i) δ z (cut i) (all i) ∧
      SignFiberGridMoment.truncated (ν i) (X i) (Z i) (R i) z =
        value (range (k i)) (selected p i) (cut i) ∧
      SignFiberGridMoment.total (ν i) (X i) (R i) =
        value (range (k i)) (selected p i) (all i)

/-- Existing assembly applied without the prime enumeration or any
restriction to the two extremal lists. -/
theorem moments_of_selected (hk : Tendsto k atTop atTop) (hr : Tendsto R atTop atTop)
    (hw : Weights (fun i => range (k i)) (selected p) R δ γ v)
    (hrows : SelectedRows ν X Z p k R δ γ) :
    SignFiberGridMoment.MomentEstimates ν X Z R (fun i => T p (2^(R i-1)) (k i)) := by
  intro z hz
  obtain ⟨L,D,cut,all,he⟩ := hrows z hz
  have ht := estimates_of_rates (cut := cut) (full := all) (D := D) L hw
    (by simpa only [card_range] using hk) hr hz (he.mono fun _ hi => hi.1)
  refine ⟨_,ht.grows,ht.small,?_,?_,?_⟩
  · filter_upwards [hk.eventually_gt_atTop 0, ht.nonneg] with i hi hi'
    rwa [← selected_score p i _ hi]
  · filter_upwards [he, hk.eventually_gt_atTop 0, ht.restricted] with i hi hk' hi'
    rw [hi.2.1, ← selected_score p i _ hk']
    exact hi'
  · filter_upwards [he, hk.eventually_gt_atTop 0, ht.total] with i hi hk' hi'
    rw [hi.2.2, ← selected_score p i _ hk']
    exact hi'

/-- Choose the three parameters before the local data. Apply this with
full_power at the first center or edge_power at the second. -/
theorem Scale.selected_assembly (h : Scale p c) (ha : Power A a) (hm : Cross p A m)
    (hr : Tendsto R atTop atTop)
    (hk : ∀ᶠ i in atTop, |(k i:ℝ) - μ p A m (R i)| ≤ B) :
    ∃ δ γ v, Weights (fun i => range (k i)) (selected p) R δ γ v ∧
      ∀ {S : ℕ → Type*} [∀ i, MeasurableSpace (S i)]
        {η : ∀ i, Measure (S i)} {Y : ∀ i, S i → ℕ} {z : ∀ i, S i → ℝ},
        SelectedRows η Y z p k R δ γ →
        SignFiberGridMoment.MomentEstimates η Y z R (fun i => T p (2^(R i-1)) (k i)) := by
  obtain ⟨δ,γ,v,hw⟩ := h.nearby_weights ha hm hr hk (α := selected p)
    (Eventually.of_forall fun _ _ _ => ⟨by unfold selected; positivity, le_rfl⟩)
  exact ⟨δ,γ,v,hw,fun {_} _ {_} {_} {_} => moments_of_selected (h.nearby ha hm hr hk).1 hr hw⟩

end
end GrossCrossings.Directional.SignFiberGeneral
