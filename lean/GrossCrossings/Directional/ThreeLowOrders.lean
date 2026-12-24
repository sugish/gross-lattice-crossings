import GrossCrossings.Directional.ThreeScoreSquare
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Subcritical discrepancy at every low order

In Section 4 of the selection argument write `q = R - 1`. We use a single
ordinary moment at the endpoint, the squared form of (6) with the fixed
observation interval absorbed into C, and the fourth-power bound behind
(7). The endpoint estimate and the logarithmic bound on q are inputs.
-/

namespace GrossCrossings.Directional.ThreeLowOrders

open Finset Real Filter Topology

noncomputable section

variable {Ω : Type*} [Fintype Ω] {m M k q : ℕ} {C D p a : ℝ}

/-- The endpoint factorial moment. -/
def first (w : Ω → ℝ) (Y : Ω → ℕ) (q : ℕ) : ℝ :=
  ∑ i, w i * ((Y i).descFactorial q : ℝ)

/-- Endpoint mean square, before selection. -/
def second (w : Ω → ℝ) (Y : Ω → ℕ) (k : ℕ) : ℝ :=
  ∑ i, w i * ((Y i).descFactorial k : ℝ) ^ 2

theorem low_second (w : Ω → ℝ) (Y : Ω → ℕ)
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (hY : ∀ i, Y i ≤ M)
    (hM : 1 ≤ M) (hk : k ≤ q) :
    second w Y k ≤ (M : ℝ) ^ q * (first w Y q + q.factorial) := by
  have haux : ∑ i, w i * (q.factorial : ℝ) = q.factorial := by rw [← sum_mul, h1, one_mul]
  unfold second first
  rw [← haux, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  have hd : ((Y i).descFactorial k : ℝ) ≤ (M : ℝ) ^ q := by
    exact_mod_cast (((Y i).descFactorial_le_pow k).trans
      ((Nat.pow_le_pow_left (hY i) k).trans (Nat.pow_le_pow_right hM hk)))
  have hc := ThreeScoreSquare.low_real (Y i) hk
  rw [pow_two, ← mul_add, mul_left_comm ((M : ℝ) ^ q)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hd hc (by positivity) (by positivity)) (hw i)

/-- A finite estimate still displaying the loss from the top low order. -/
theorem low_sq (w : Ω → ℝ) (Y : Ω → ℕ) (Δ : ℝ)
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (hY : ∀ i, Y i ≤ M)
    (hM : 1 ≤ M) (hk : k ≤ q) (hp : 0 < p) (ha : 0 ≤ a)
    (hD : 1 ≤ D) (h7 : D ^ 4 ≤ 2 * p * a)
    (hcut : (M : ℝ) ^ q * a ≤ (3 / 4 : ℝ) ^ m)
    (h6 : Δ ^ 2 ≤ (C * D * k) ^ 2 * (second w Y k / p)) :
    Δ ^ 2 ≤ (3 / 4 : ℝ) ^ m * (2 * C ^ 2 * q ^ 2 * (first w Y q + q.factorial)) := by
  have hd : D ^ 2 / p ≤ 2 * a := by
    rw [div_le_iff₀ hp, mul_right_comm]
    exact (pow_le_pow_right₀ hD (by decide : 2 ≤ 4)).trans h7
  have hs : 0 ≤ second w Y k := sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have hf : 0 ≤ first w Y q := sum_nonneg (fun i _ => mul_nonneg (hw i) (Nat.cast_nonneg _))
  calc
    _ ≤ _ := h6
    _ = C ^ 2 * (k : ℝ) ^ 2 * (D ^ 2 / p) * second w Y k := by ring
    _ ≤ C ^ 2 * (q : ℝ) ^ 2 * (2 * a) * ((M : ℝ) ^ q * (first w Y q + q.factorial)) := by
      have hk' : (k : ℝ) ≤ q := Nat.cast_le.mpr hk
      have hsec := low_second w Y hw h1 hY hM hk
      gcongr
    _ = ((M : ℝ) ^ q * a) * (2 * C ^ 2 * q ^ 2 * (first w Y q + q.factorial)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcut (by positivity)

/-- A deliberately coarse polynomial envelope for the subexponential loss. -/
private theorem loss_le {x B : ℝ} (hm : 6 ≤ (m : ℝ)) (hq : (q : ℝ) ≤ m)
    (hC : 0 ≤ C) (hCm : C ≤ m) (hx : 0 ≤ x) (hxm : x ≤ m)
    (hB : 0 ≤ B) (hE : B ≤ x ^ q + 1) :
    2 * C ^ 2 * q ^ 2 * (B + q.factorial) ≤ (m : ℝ) ^ (q + 5) := by
  have hm' : 1 ≤ (m : ℝ) := by linarith
  have ht : B + q.factorial ≤ 3 * (m : ℝ) ^ q := by
    have h1 : 1 ≤ (m : ℝ) ^ q := one_le_pow₀ hm'
    have h2 := pow_le_pow_left₀ hx hxm q
    have h3 : (q.factorial : ℝ) ≤ (m : ℝ) ^ q := by
      refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) hq q)
      exact_mod_cast Nat.factorial_le_pow q
    linarith
  calc
    _ ≤ 2 * (m : ℝ) ^ 2 * (m : ℝ) ^ 2 * (3 * (m : ℝ) ^ q) := by gcongr
    _ = 6 * ((m : ℝ) ^ q * m ^ 4) := by ring
    _ ≤ (m : ℝ) * ((m : ℝ) ^ q * m ^ 4) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by rw [pow_add]; ring

private theorem small_log_cost (A ε : ℝ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      A * log m ≤ m ∧ (A * log m + 5) * log m ≤ 2 * ε * m := by
  have h₁ : Tendsto (fun r : ℕ => log (r : ℝ) / r) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_mul, add_zero, pow_one] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₂ : Tendsto (fun r : ℕ => log (r : ℝ) ^ 2 / r) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_mul, add_zero] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₃ := h₁.const_mul A
  have h₄ := (h₂.const_mul A).add (h₁.const_mul 5)
  simp only [mul_zero, add_zero] at h₃ h₄
  filter_upwards [eventually_gt_atTop 0, h₃.eventually (gt_mem_nhds zero_lt_one),
    h₄.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 2 * ε))] with m hm h3 h4
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  simp only [← mul_div_assoc, ← add_div] at h3 h4
  constructor
  · simpa using (div_lt_iff₀ hm').mp h3 |>.le
  · rw [add_mul, mul_assoc, ← sq]
    exact ((div_lt_iff₀ hm').mp h4).le

private theorem exp_envelope {ε : ℝ} (hm : 6 ≤ (m : ℝ))
    (hcost : ((q : ℝ) + 5) * log m ≤ 2 * ε * m) :
    (3 / 4 : ℝ) ^ m * (m : ℝ) ^ (q + 5) ≤ exp ((log (3/4) / 2 + ε) * m) ^ 2 := by
  have hm' : 0 < (m : ℝ) := by linarith
  rw [← exp_log (x := (3/4 : ℝ) ^ m * (m : ℝ) ^ (q + 5)) (by positivity),
    ← exp_nat_mul, exp_le_exp, log_mul (by positivity) (by positivity), log_pow, log_pow,
    Nat.cast_add]
  norm_num
  linarith only [hcost]

/-- Uniform low-order form of the selection estimate. Here `q = R - 1`,
`C` includes the fixed interval endpoint, and `x` controls the independent
moment at that endpoint. The threshold for `m` precedes every other
sample parameter, including the choice of finite probability space. -/
theorem uniform_low (A C x ε : ℝ) (hC : 0 ≤ C) (hx : 0 ≤ x) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ {X : Type*} [Fintype X] (w : X → ℝ) (Y : X → ℕ)
      {M q k : ℕ} {D p a Δ : ℝ},
      (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → (∀ i, Y i ≤ M) → 1 ≤ M →
      (q : ℝ) ≤ A * log m → k ≤ q → 0 < p → 0 ≤ a →
      1 ≤ D → D ^ 4 ≤ 2 * p * a → (M : ℝ) ^ q * a ≤ (3 / 4 : ℝ) ^ m →
      first w Y q ≤ x ^ q + 1 →
      |Δ| ≤ C * D * k * √(second w Y k / p) →
      |Δ| ≤ exp ((log (3/4) / 2 + ε) * m) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [small_log_cost A ε he, ht.eventually (eventually_ge_atTop 6),
    ht.eventually (eventually_ge_atTop C), ht.eventually (eventually_ge_atTop x)]
    with m hc hm hCm hxm
  intro X _ w Y M q k D p a Δ hw h1 hY hM hq hk hp ha hD h7 hcut hE h6
  have h2 : 0 ≤ second w Y k := sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have h6' := pow_le_pow_left₀ (abs_nonneg _) h6 2
  rw [sq_abs, mul_pow, sq_sqrt (div_nonneg h2 hp.le)] at h6'
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (exp_pos _).le (by decide : 2 ≠ 0)).mp
  rw [sq_abs]
  refine (low_sq w Y Δ hw h1 hY hM hk hp ha hD h7 hcut h6').trans ?_
  have h0 : 0 ≤ first w Y q := sum_nonneg (fun i _ => mul_nonneg (hw i) (Nat.cast_nonneg _))
  have hL := loss_le hm (hq.trans hc.1) hC hCm hx hxm h0 hE
  refine (mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ (3 / 4 : ℝ) ^ m)).trans ?_
  apply exp_envelope hm
  have hlog : 0 ≤ log (m : ℝ) := log_nonneg (by change 6 ≤ (m : ℝ) at hm; linarith)
  exact (mul_le_mul_of_nonneg_right (add_le_add_left hq 5) hlog).trans hc.2

/-- One estimate simultaneously for every positive order below R. Any
positive rate smaller than half the logarithm of 4/3 can be chosen. -/
theorem simultaneous (A C x c : ℝ) (hC : 0 ≤ C) (hx : 0 ≤ x)
    (hc : c < log (4/3) / 2) :
    ∀ᶠ m : ℕ in atTop, ∀ {X : Type*} [Fintype X] (w : X → ℝ) (Y : X → ℕ)
      {M R : ℕ} {D p a : ℝ} (Δ : ℕ → ℝ),
      (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → (∀ i, Y i ≤ M) → 1 ≤ M →
      (R : ℝ) ≤ A * log m → 0 < p → 0 ≤ a →
      1 ≤ D → D ^ 4 ≤ 2 * p * a → (M : ℝ) ^ (R - 1) * a ≤ (3 / 4 : ℝ) ^ m →
      first w Y (R - 1) ≤ x ^ (R - 1) + 1 →
      (∀ k, 1 ≤ k → k < R → |Δ k| ≤ C * D * k * √(second w Y k / p)) →
      ∀ k, 1 ≤ k → k < R → |Δ k| ≤ exp (-c * m) := by
  have hlog : log (4 / 3) = -log (3 / 4) := by
    rw [← log_inv]
    norm_num
  have he : 0 < -c - log (3 / 4) / 2 := by linarith
  filter_upwards [uniform_low A C x _ hC hx he] with m h
  intro X _ w Y M R D p a Δ hw h1 hY hM hR hp ha hD h7 hcut hE h6 k hk hkR
  have hq : ((R - 1 : ℕ) : ℝ) ≤ A * log m :=
    (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hR
  have H := h w Y hw h1 hY hM hq (Nat.le_sub_one_of_lt hkR) hp ha hD h7 hcut hE (h6 k hk hkR)
  rwa [add_sub_cancel] at H

end

end GrossCrossings.Directional.ThreeLowOrders
