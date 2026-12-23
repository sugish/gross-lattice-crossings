import GrossCrossings.Directional.ThreeScoreSquare
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp

/-!
# The second moment at the first pivot

In Section 4 of three-selection.md, R is the first positive order
with M^R a > (3/4)^m, where M = 2^(m-1). Only this lower bound
and 1 ≤ R ≤ m are needed for the small-score error. The second
moment estimate uses the independent first moment at R+1 as an input.
-/

namespace GrossCrossings.Directional.ThreePivotSquare

open Filter Asymptotics ThreeScoreSquare
open scoped Topology

noncomputable section

/-- The pointwise error for small scores. -/
def remainder (M R : ℕ) : ℝ := (2 * (R : ℝ) / M) ^ (2 * R)

/-- A uniform bound for the relative error when 1 ≤ R ≤ m. -/
def rate (m : ℕ) : ℝ := 8 * ((m : ℝ)^2 * (2/3 : ℝ)^m)

theorem rate_nonneg (m : ℕ) : 0 ≤ rate m := by
  unfold rate
  positivity

theorem rate_limit : Tendsto rate atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 2
    (show (0:ℝ) ≤ 2/3 by norm_num) (by norm_num)
  unfold rate
  simpa only [mul_zero] using h.const_mul (8:ℝ)

variable {m M R : ℕ} {a : ℝ}

theorem identity (hm : 1 ≤ m) (hM : M = 2^(m-1)) :
    rate m * (3/4 : ℝ)^m * (M : ℝ) = (2 * (m : ℝ))^2 := by
  have he : (2:ℝ) * M = 2^m := by
    rw [hM, Nat.cast_pow, Nat.cast_ofNat, ← pow_succ', Nat.sub_add_cancel hm]
  calc
    _ = 4 * (m : ℝ)^2 * ((2/3 : ℝ)^m * (3/4 : ℝ)^m * (2 * M)) := by
      unfold rate
      ring
    _ = _ := by
      rw [he, ← mul_pow, ← mul_pow]
      norm_num
      ring

theorem base_bound (hR : 1 ≤ R) (hr : R ≤ m) (hM : M = 2^(m-1)) :
    (2 * (R : ℝ))^2 / M ≤ rate m * (3/4 : ℝ)^m := by
  have hp : 0 < (M : ℝ) := by
    rw [hM, Nat.cast_pow]
    positivity
  rw [div_le_iff₀ hp, identity (hR.trans hr) hM]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) (by norm_num)) 2

theorem finite_bound (hR : 1 ≤ R) (hr : R ≤ m) (hM : M = 2^(m-1))
    (hpivot : (3/4 : ℝ)^m ≤ (M : ℝ)^R * a) (hs : rate m ≤ 1) :
    2 * R ≤ M ∧ remainder M R ≤ rate m * a := by
  have hp : 0 < (M : ℝ) := by
    rw [hM, Nat.cast_pow]
    positivity
  have hb := base_bound hR hr hM
  have ht : (2 * (R : ℝ))^2 / M ≤ 1 :=
    hb.trans (mul_le_one₀ hs (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
  constructor
  · rw [div_le_iff₀ hp, one_mul] at ht
    have hx : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have hle : 2 * (R : ℝ) ≤ M := (le_self_pow₀ (by linarith) (by norm_num : 2 ≠ 0)).trans ht
    exact_mod_cast hle
  · apply le_of_mul_le_mul_right _ (pow_pos hp R)
    calc
      _ = ((2 * (R : ℝ))^2 / M)^R := by
        rw [remainder, pow_mul, ← mul_pow]
        congr 1
        field_simp
      _ ≤ (2 * (R : ℝ))^2 / M := pow_le_of_le_one (by positivity) ht (by omega)
      _ ≤ rate m * (3/4 : ℝ)^m := hb
      _ ≤ rate m * ((M : ℝ)^R * a) := mul_le_mul_of_nonneg_left hpivot (rate_nonneg _)
      _ = _ := by ring

section Population

variable {Ω : Type*} [Fintype Ω]

/-- Weighted normalized first and second moments. -/
def first (M : ℕ) (w : Ω → ℝ) (Y : Ω → ℕ) (R : ℕ) : ℝ :=
  ∑ j, w j * Z M (Y j) R

def second (M : ℕ) (w : Ω → ℝ) (Y : Ω → ℕ) (R : ℕ) : ℝ :=
  ∑ j, w j * Z M (Y j) R ^ 2

theorem second_bound {w : Ω → ℝ} {Y : Ω → ℕ} (hw : ∀ j, 0 ≤ w j)
    (hw₁ : ∑ j, w j = 1) (hY : ∀ j, Y j ≤ M) (hR : 1 ≤ R) (hM : 2 * R ≤ M) :
    second M w Y R ≤ 2 * first M w Y (R+1) + remainder M R := by
  calc
    _ ≤ ∑ j, w j * (2 * Z M (Y j) (R+1) + remainder M R) :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (ThreeScoreSquare.square hR hM (hY j)) (hw j)
    _ = _ := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw₁, one_mul, first, Finset.mul_sum]
      exact congrArg (· + remainder M R) (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)

end Population

section Limits

variable {ι : Type*} {l : Filter ι} {m M R : ι → ℕ} {a : ι → ℝ}

/-- Use only the pointwise pivot threshold and an eventual linear
upper bound on its order, without a prime number asymptotic here. -/
theorem remainder_small (hm : Tendsto m l atTop)
    (hM : ∀ᶠ i in l, M i = 2^(m i - 1))
    (hR : ∀ᶠ i in l, 1 ≤ R i ∧ R i ≤ m i)
    (hpivot : ∀ᶠ i in l, (3/4 : ℝ)^(m i) ≤ (M i : ℝ)^(R i) * a i) :
    (∀ᶠ i in l, 2 * R i ≤ M i) ∧ (fun i => remainder (M i) (R i)) =o[l] a := by
  have ht := rate_limit.comp hm
  have hb : ∀ᶠ i in l, 2 * R i ≤ M i ∧ remainder (M i) (R i) ≤ rate (m i) * a i := by
    filter_upwards [hM, hR, hpivot, ht.eventually (gt_mem_nhds zero_lt_one)]
      with i hMi hRi hpi hi
    exact finite_bound hRi.1 hRi.2 hMi hpi hi.le
  refine ⟨hb.mono fun _ h => h.1, isLittleO_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [hb, ht.eventually (gt_mem_nhds hε)] with i hi hti
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (show 0 ≤ remainder (M i) (R i) by unfold remainder; positivity)]
  exact hi.2.trans ((mul_le_mul_of_nonneg_left (le_abs_self _) (rate_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hti.le (abs_nonneg _)))

/-- Moving probability spaces, scores and order. The reference first
moment at R+1 is the analytic input for the bound at R. -/
theorem second_isBigO {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    {w : ∀ i, Ω i → ℝ} {Y : ∀ i, Ω i → ℕ}
    (hm : Tendsto m l atTop)
    (hM : ∀ᶠ i in l, M i = 2^(m i - 1))
    (hR : ∀ᶠ i in l, 1 ≤ R i ∧ R i ≤ m i)
    (hpivot : ∀ᶠ i in l, (3/4 : ℝ)^(m i) ≤ (M i : ℝ)^(R i) * a i)
    (hw : ∀ᶠ i in l, ∀ j, 0 ≤ w i j)
    (hw₁ : ∀ᶠ i in l, ∑ j, w i j = 1)
    (hY : ∀ᶠ i in l, ∀ j, Y i j ≤ M i)
    (hnext : (fun i => first (M i) (w i) (Y i) (R i + 1)) =O[l] a) :
    (fun i => second (M i) (w i) (Y i) (R i)) =O[l] a := by
  obtain ⟨hs, ht⟩ := remainder_small hm hM hR hpivot
  obtain ⟨C, hC⟩ := isBigO_iff.mp hnext
  refine isBigO_iff.mpr ⟨2*C + 1, ?_⟩
  filter_upwards [hs, hR, hw, hw₁, hY, hC, ht.def zero_lt_one]
    with i hi hRi hwi hw₁i hYi hCi hti
  simp only [Real.norm_eq_abs] at hCi hti ⊢
  have hnon : 0 ≤ second (M i) (w i) (Y i) (R i) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hwi j) (sq_nonneg _)
  rw [abs_of_nonneg hnon]
  refine (second_bound hwi hw₁i hYi hRi.1 hi).trans ?_
  rw [add_mul, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hCi) (by norm_num))
    ((le_abs_self _).trans hti)

end Limits

end

end GrossCrossings.Directional.ThreePivotSquare
