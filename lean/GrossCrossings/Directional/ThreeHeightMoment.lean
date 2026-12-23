import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A truncated height moment from a cusp tail

The hypotheses are an upper tail for the scalar cutoff and a pointwise
majorant for the height. The proof first treats the second moment on
dyadic sublevel sets, including the critical logarithmic loss. All higher
moments then follow by taking out a bounded factor.
-/

namespace GrossCrossings.Directional.ThreeHeightMoment

open MeasureTheory Real

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {D h : X → ℝ} {A C H : ℝ}

/-- The cutoff has an upper tail of order `(1 + log T) / T^2`. -/
def Tail (μ : Measure X) (D : X → ℝ) (C : ℝ) : Prop :=
  ∀ T : ℝ, 1 ≤ T → μ.real {x | T < D x} ≤ C * (1 + log T) / T ^ 2

omit [IsProbabilityMeasure μ] in
/-- The upper half of the product-cusp formula suffices. -/
theorem tail_of_product {c z : ℝ} (hc : 1 ≤ c) (hz : 0 < z)
    (ht : ∀ T : ℝ, 1 ≤ T →
      μ.real {x | T < D x} - (1 + 2 * log T) / (z * T ^ 2) ≤ log c / (z * T ^ 2)) :
    Tail μ D ((2 + log c) / z) := by
  intro T hT
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  refine (sub_le_iff_le_add.mp (ht T hT)).trans ?_
  field_simp
  nlinarith [mul_nonneg (log_nonneg hc) (log_nonneg hT)]

theorem integrable_height (hD : Measurable D) (hh : Measurable h) (hA : 0 ≤ A)
    (hp : ∀ x, 0 ≤ h x) (hb : ∀ x, h x ≤ A * D x)
    (d : ℕ) (H : ℝ) :
    IntegrableOn (fun x => h x ^ d) {x | D x ≤ H} μ := by
  apply Integrable.of_bound (hh.pow_const d).aestronglyMeasurable ((A * H) ^ d)
  filter_upwards [ae_restrict_mem (measurableSet_le hD measurable_const)] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hp x) _)]
  exact pow_le_pow_left₀ (hp x) ((hb x).trans (mul_le_mul_of_nonneg_left hx hA)) _

/-- Adding a dyadic shell costs its upper height squared times the tail at
its lower endpoint. Atoms at the lower endpoint are already counted. -/
theorem add_shell (hD : Measurable D) (hh : Measurable h) (hA : 0 ≤ A)
    (hp : ∀ x, 0 ≤ h x) (hb : ∀ x, h x ≤ A * D x) (hH : 0 ≤ H) :
    (∫ x in {x | D x ≤ 2 * H}, h x ^ 2 ∂μ) ≤
      (∫ x in {x | D x ≤ H}, h x ^ 2 ∂μ) + (A * (2 * H)) ^ 2 * μ.real {x | H < D x} := by
  let S := {x | H < D x ∧ D x ≤ 2 * H}
  have hm : MeasurableSet S :=
    (measurableSet_lt measurable_const hD).inter (measurableSet_le hD measurable_const)
  have hd : Disjoint {x | D x ≤ H} S := by
    exact Set.disjoint_left.mpr fun _ hx hx' => hx'.1.not_ge hx
  have he : {x | D x ≤ 2 * H} = {x | D x ≤ H} ∪ S := by
    ext x
    simp only [Set.mem_ofPred_eq, S, Set.mem_union]
    constructor
    · exact fun hx => (le_or_gt (D x) H).imp_right fun h' => ⟨h', hx⟩
    · exact fun hx => hx.elim (fun h' => h'.trans (by linarith)) And.right
  have hs : IntegrableOn (fun x => h x ^ 2) S μ :=
    (integrable_height hD hh hA hp hb 2 (2 * H)).mono_set
      (fun _ hx => hx.2)
  rw [he, setIntegral_union hd hm (integrable_height hD hh hA hp hb 2 H) hs]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∫ _x in S, (A * (2 * H)) ^ 2 ∂μ := by
      apply setIntegral_mono_on hs (integrable_const _).integrableOn hm
      intro x hx
      exact pow_le_pow_left₀ (hp x) ((hb x).trans (mul_le_mul_of_nonneg_left hx.2 hA)) _
    _ = (A * (2 * H)) ^ 2 * μ.real S := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono (fun _ hx => hx.1)) (sq_nonneg _)

/-- Every shell contributes at most a linear function of its index.
This keeps the argument valid for the borderline second moment. -/
theorem dyadic (hD : Measurable D) (hh : Measurable h) (hA : 0 ≤ A)
    (hp : ∀ x, 0 ≤ h x) (hb : ∀ x, h x ≤ A * D x) (hC : 0 ≤ C)
    (ht : Tail μ D C) (n : ℕ) :
    (∫ x in {x | D x ≤ 2 ^ n}, h x ^ 2 ∂μ) ≤
      4 * A ^ 2 * (1 + C) * ((n : ℝ) + 1) ^ 2 := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_add, one_pow, mul_one]
    calc
      _ ≤ ∫ _x in {x | D x ≤ 1}, A ^ 2 ∂μ := by
        apply setIntegral_mono_on (integrable_height hD hh hA hp hb 2 1)
          (integrable_const _).integrableOn (measurableSet_le hD measurable_const)
        intro x hx
        exact pow_le_pow_left₀ (hp x) ((hb x).trans (mul_le_of_le_one_right hA hx)) _
      _ = μ.real {x | D x ≤ 1} * A ^ 2 := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * A ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact (measureReal_mono (Set.subset_univ _)).trans (by simp)
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg A) hC]
  | succ n ih =>
    have hpow : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hT : 0 < (2 : ℝ) ^ n := by positivity
    have hlog : log ((2 : ℝ) ^ n) ≤ n := by
      rw [log_pow]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _)
        (by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
    have hstep : (A * (2 * 2 ^ n)) ^ 2 * μ.real {x | 2 ^ n < D x} ≤
        4 * A ^ 2 * (1 + C) * (1 + n) := by
      calc
        _ ≤ (A * (2 * 2 ^ n)) ^ 2 * (C * (1 + log (2 ^ n)) / (2 ^ n) ^ 2) :=
          mul_le_mul_of_nonneg_left (ht _ hpow) (sq_nonneg _)
        _ = 4 * A ^ 2 * C * (1 + log (2 ^ n)) := by
          field_simp
          ring
        _ ≤ _ := by
          have hln := log_nonneg hpow
          exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            (by linarith) (by linarith) (by positivity)
    rw [pow_succ' (2 : ℝ), Nat.cast_succ]
    refine (add_shell hD hh hA hp hb hT.le).trans ((add_le_add ih hstep).trans ?_)
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- A dyadic cover with an explicit bound on its number of shells. -/
theorem cover (hH : 2 ≤ H) :
    ∃ n : ℕ, 2 * H ≤ (2 : ℝ) ^ n ∧
      (n : ℝ) + 1 ≤ 2 * log (2 * H) / log 2 := by
  have hH0 : 0 < H := by linarith
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hlH : 2 * log 2 ≤ log (2 * H) := by
    rw [log_mul (by norm_num) hH0.ne']
    linarith [log_le_log (by norm_num) hH]
  let r := log (2 * H) / log 2
  have hr : 2 ≤ r := (le_div_iff₀ hl).mpr hlH
  refine ⟨⌊r⌋₊ + 1, ?_, ?_⟩
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow, Nat.cast_add, Nat.cast_one]
    exact ((div_lt_iff₀ hl).mp (Nat.lt_floor_add_one r)).le
  · rw [Nat.cast_add, Nat.cast_one, mul_div_assoc]
    change (⌊r⌋₊ : ℝ) + 1 + 1 ≤ 2 * r
    linarith [Nat.floor_le (show 0 ≤ r by linarith)]

/-- The critical second moment grows at most like the square of a logarithm. -/
theorem critical (hD : Measurable D) (hh : Measurable h) (hA : 0 ≤ A)
    (hp : ∀ x, 0 ≤ h x) (hb : ∀ x, h x ≤ A * D x) (hC : 0 ≤ C)
    (ht : Tail μ D C) (hH : 2 ≤ H) :
    (∫ x in {x | D x ≤ 2 * H}, h x ^ 2 ∂μ) ≤
      (4 * A * √(1 + C) / log 2 * log (2 * H)) ^ 2 := by
  obtain ⟨n, hn, hn'⟩ := cover hH
  calc
    _ ≤ ∫ x in {x | D x ≤ 2 ^ n}, h x ^ 2 ∂μ := by
      apply setIntegral_mono_set (integrable_height hD hh hA hp hb 2 (2 ^ n))
        (Filter.Eventually.of_forall fun x => sq_nonneg (h x))
      exact Filter.Eventually.of_forall fun _ hx => le_trans hx hn
    _ ≤ _ := by
      refine (dyadic hD hh hA hp hb hC ht n).trans ?_
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn' 2)
        (show 0 ≤ 4 * A ^ 2 * (1 + C) by positivity)).trans ?_
      rw [mul_pow (4 * A * √(1 + C) / log 2), div_pow (4 * A * √(1 + C)),
        mul_pow (4 * A), sq_sqrt (by positivity)]
      exact le_of_eq (by ring)

/-- The truncated height estimate of Lemma 4.1 for every real
order at least one, with a constant independent of the cutoff. -/
theorem moment_le_real (hD : Measurable D) (hh : Measurable h) (hA : 0 ≤ A)
    (hp : ∀ x, 0 ≤ h x) (hb : ∀ x, h x ≤ A * D x) (hC : 0 ≤ C)
    (ht : Tail μ D C) {d : ℝ} (hd : 1 ≤ d) (hH : 2 ≤ H) :
    √(∫ x in {x | D x ≤ 2 * H}, h x ^ (2 * d) ∂μ) ≤
      (4 * A * √(1 + C) / log 2 * (2 * A) ^ (d - 1)) * H ^ (d - 1) * log (2 * H) := by
  have hH0 : 0 < H := by linarith
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hlH : 0 < log (2 * H) := log_pos (by linarith)
  refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hd0 : 0 ≤ d - 1 := sub_nonneg.mpr hd
  have hd2 : 0 ≤ 2 * d := by linarith
  let B := (A * (2 * H)) ^ (d - 1)
  have hi : Integrable (fun x => h x ^ 2) (μ.restrict {x | D x ≤ 2 * H}) :=
    integrable_height hD hh hA hp hb 2 (2 * H)
  have hi' : IntegrableOn (fun x => h x ^ (2 * d)) {x | D x ≤ 2 * H} μ := by
    apply Integrable.of_bound (hh.pow_const (2 * d)).aestronglyMeasurable
      ((A * (2 * H)) ^ (2 * d))
    filter_upwards [ae_restrict_mem (measurableSet_le hD measurable_const)] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (hp x) _)]
    exact rpow_le_rpow (hp x) ((hb x).trans (mul_le_mul_of_nonneg_left hx hA)) hd2
  calc
    _ ≤ ∫ x in {x | D x ≤ 2 * H}, B ^ 2 * h x ^ 2 ∂μ := by
      apply setIntegral_mono_on hi'
        (hi.const_mul (B ^ 2)) (measurableSet_le hD measurable_const)
      intro x hx
      have hxB : h x ^ (d - 1) ≤ B :=
        rpow_le_rpow (hp x) ((hb x).trans (mul_le_mul_of_nonneg_left hx hA)) hd0
      rw [show 2 * d = (d - 1) * ↑(2 : ℕ) + ↑(2 : ℕ) by push_cast; ring,
        rpow_add_of_nonneg (hp x) (by positivity) (by positivity),
        rpow_mul_natCast (hp x), rpow_natCast]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (rpow_nonneg (hp x) _) hxB _) (sq_nonneg _)
    _ = B ^ 2 * (∫ x in {x | D x ≤ 2 * H}, h x ^ 2 ∂μ) := by rw [integral_const_mul]
    _ ≤ B ^ 2 * (4 * A * √(1 + C) / log 2 * log (2 * H)) ^ 2 :=
      mul_le_mul_of_nonneg_left (critical hD hh hA hp hb hC ht hH) (sq_nonneg _)
    _ = _ := by
      dsimp [B]
      rw [show A * (2 * H) = 2 * A * H by ring, mul_rpow (show 0 ≤ 2 * A by positivity) hH0.le]
      ring

/-- The truncated height estimate of Lemma 4.1 for every positive
integer Sobolev order, with a constant independent of the cutoff. -/
theorem moment_le (hD : Measurable D) (hh : Measurable h) (hA : 0 ≤ A)
    (hp : ∀ x, 0 ≤ h x) (hb : ∀ x, h x ≤ A * D x) (hC : 0 ≤ C)
    (ht : Tail μ D C) {d : ℕ} (hd : 1 ≤ d) (hH : 2 ≤ H) :
    √(∫ x in {x | D x ≤ 2 * H}, h x ^ (2 * d) ∂μ) ≤
      (4 * A * √(1 + C) / log 2 * (2 * A) ^ (d - 1)) * H ^ (d - 1) * log (2 * H) := by
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hreal := moment_le_real hD hh hA hp hb hC ht hd' hH
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hd, rpow_natCast, rpow_natCast] at hreal
  simpa only [Nat.cast_one, show 2 * (d : ℝ) = ↑(2 * d : ℕ) by push_cast; rfl,
    rpow_natCast] using hreal

end

end GrossCrossings.Directional.ThreeHeightMoment
