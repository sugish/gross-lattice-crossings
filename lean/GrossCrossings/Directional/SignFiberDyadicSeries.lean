import GrossCrossings.Directional.SignFiberShape

/-!
# Higher shells and the atom at a power of two

The sum starts at shell s and has D terms. The coefficient envelope is only
used inside these finite sums. It may be extended by zero beyond the support.
At a common length cutoff, increasing the integer threshold from 2^k to
2^k + 1 changes both the cubic prefactor and the argument of the profile.
The resulting difference of the higher shells is O(C / (w 2^k)).
-/

namespace GrossCrossings.Directional.SignFiberDyadicSeries

open Finset SignFiberClipped
noncomputable section

variable {q : ℕ → ℝ} {G : ℝ → ℝ} {w a C t : ℝ} {k : ℕ}

/-- A profile with values in the unit interval on nonnegative arguments. -/
def Bounded (G : ℝ → ℝ) : Prop := ∀ a, 0 ≤ a → G a ∈ Set.Icc (0 : ℝ) 1

/-- The extra regularity needed to compare the two tests at a common cutoff. -/
def Cubic (G : ℝ → ℝ) : Prop :=
  ∀ a, 0 ≤ a → ∀ t, 1 ≤ t → G a ≤ G (t * a) ∧ G (t * a) ≤ t ^ 3 * G a

/-- Includes nonnegativity of every ratio. -/
def Envelope (q : ℕ → ℝ) (k : ℕ) (C : ℝ) : Prop :=
  ∀ d : ℕ, q (k + d) / q k ∈ Set.Icc (0 : ℝ) (C * 2 ^ d)

def term (w : ℝ) (q : ℕ → ℝ) (G : ℝ → ℝ) (a : ℝ) (k d : ℕ) : ℝ :=
  (4 / w) ^ d * (q (k + d) / q k) * G (a / 2 ^ d)

def tail (w : ℝ) (q : ℕ → ℝ) (G : ℝ → ℝ) (a : ℝ) (k s D : ℕ) : ℝ :=
  ∑ i ∈ range D, term w q G a k (s + i)

private theorem geometric {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) (D : ℕ) :
    ∑ i ∈ range D, x ^ i ≤ 2 := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [sum_range_succ', pow_zero]
    simp_rw [pow_succ]
    rw [← sum_mul]
    linarith [mul_le_mul_of_nonneg_right ih hx]

/-- Uniform bound from any shell s onwards, independent of the truncation. -/
theorem tail_bounds (hw : 16 ≤ w) (hC : 0 ≤ C) (hq : Envelope q k C)
    (hG : Bounded G) (ha : 0 ≤ a) (s D : ℕ) :
    tail w q G a k s D ∈ Set.Icc (0 : ℝ) (2 * C * (8 / w) ^ s) := by
  have hw' : 0 < w := by linarith
  have hx : 8 / w ≤ 1 / 2 := (div_le_iff₀ hw').mpr (by linarith)
  unfold tail
  constructor
  · refine sum_nonneg fun i _ => ?_
    exact mul_nonneg (mul_nonneg (by positivity) (hq (s+i)).1) (hG _ (by positivity)).1
  · calc
      _ ≤ ∑ i ∈ range D, C * (8 / w) ^ s * (8 / w) ^ i := by
        refine sum_le_sum fun i _ => ?_
        obtain ⟨h₁,h₂⟩ := hq (s+i)
        obtain ⟨h₃,h₄⟩ := hG (a / 2 ^ (s+i)) (by positivity)
        calc
          _ ≤ (4 / w) ^ (s+i) * (C * 2 ^ (s+i)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by positivity)) h₄ h₃ (by positivity)
          _ = _ := by
            rw [mul_one, ← mul_assoc, mul_comm _ C, mul_assoc, ← mul_pow,
              show 4 / w * 2 = 8 / w by ring, pow_add, mul_assoc]
      _ ≤ _ := by
        rw [← mul_sum]
        exact (mul_le_mul_of_nonneg_left (geometric (by positivity) hx D)
          (by positivity : 0 ≤ C * (8 / w) ^ s)).trans_eq (by ring)

/-- In particular the positive shells cost at most 16 C / w. -/
theorem positive_bounds (hw : 16 ≤ w) (hC : 0 ≤ C) (hq : Envelope q k C)
    (hG : Bounded G) (ha : 0 ≤ a) (D : ℕ) :
    tail w q G a k 1 D ∈ Set.Icc (0 : ℝ) (16 * C / w) := by
  rw [show 16 * C / w = 2 * C * (8 / w) ^ 1 by ring]
  exact tail_bounds hw hC hq hG ha 1 D

theorem split (hq : 0 < q k) (w a : ℝ) (G : ℝ → ℝ) (D : ℕ) :
    tail w q G a k 0 (D + 1) = G a + tail w q G a k 1 D := by
  rw [tail, sum_range_succ', add_comm, tail]
  congr 1
  · simp [term, div_self hq.ne']
  · apply sum_congr rfl
    intro i _
    rw [zero_add, Nat.add_comm i 1]

/-- Match the d+1 shell at k with the d shell at k+1. -/
theorem shift (hq : 0 < q (k+1)) (w a : ℝ) (G : ℝ → ℝ) (D : ℕ) :
    tail w q G a k 1 D =
      (4 / w) * (q (k+1) / q k) * tail w q G (a/2) (k+1) 0 D := by
  rw [tail, tail, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [term, zero_add, ← Nat.add_assoc, pow_add, pow_one, div_div]
  have h : q (k+1+i) / q k =
      (q (k+1) / q k) * (q (k+1+i) / q (k+1)) := by
    rw [div_mul_div_comm, mul_comm (q (k+1)) _,
      mul_div_mul_right _ _ hq.ne']
  rw [h]
  ring

/-- The remaining contribution to the atom after its leading shell is removed. -/
theorem cancel (hq : 0 < q k) (hq' : 0 < q (k+1)) (w a t : ℝ) (G : ℝ → ℝ) (D : ℕ) :
    tail w q G a k 0 (D+1) -
      (4 / w) * (q (k+1) / q k) * tail w q G (t*a/2) (k+1) 0 D / t ^ 3 =
      G a + (tail w q G a k 1 D - tail w q G (t*a) k 1 D / t ^ 3) := by
  rw [split hq, ← shift hq', add_sub_assoc]

theorem bounded_F : Bounded F := fun _ ha => SignFiberShape.F_mem ha

theorem bounded_one : Bounded (fun _ => 1) := fun _ _ => ⟨zero_le_one, le_rfl⟩

theorem cubic_one : Cubic (fun _ => 1) := by
  intro _ _ t ht
  exact ⟨le_rfl, by rw [mul_one]; exact one_le_pow₀ ht⟩

/-- Monotonicity and cubic dilation for the actual completely covered section. -/
theorem cubic_F : Cubic F := by
  intro a ha t ht
  have ht' : 0 ≤ t := zero_le_one.trans ht
  have hc (b : ℝ) : Continuous (fun y => min b (width y) ^ 3 / 3) := by
    unfold width
    fun_prop
  have hw (y : ℝ) : 0 ≤ width y := by unfold width; positivity
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  unfold F
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply intervalIntegral.integral_mono_on hab
      ((hc a).intervalIntegrable _ _) ((hc _).intervalIntegrable _ _)
    intro y _
    have h := le_mul_of_one_le_left ha ht
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (le_min ha (hw y)) (min_le_min_right _ h) 3) (by norm_num)
  · rw [mul_left_comm (t ^ 3)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab
      ((hc _).intervalIntegrable _ _) ((continuous_const.mul (hc a)).intervalIntegrable _ _)
    intro y _
    have h : min (t * a) (width y) ≤ t * min a (width y) := by
      rcases le_total a (width y) with h | h
      · rw [min_eq_left h]
        exact min_le_left _ _
      · rw [min_eq_right h]
        exact (min_le_right _ _).trans (le_mul_of_one_le_left (hw y) ht)
    rw [Pi.mul_apply, ← mul_div_assoc, ← mul_pow]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (le_min (mul_nonneg ht' ha) (hw y)) h 3) (by norm_num)

/-- Positive mixtures inherit the two cubic inequalities. -/
theorem tail_cubic (hw : 16 ≤ w) (hq : Envelope q k C) (hG : Cubic G)
    (ha : 0 ≤ a) (ht : 1 ≤ t) (s D : ℕ) :
    tail w q G a k s D ≤ tail w q G (t*a) k s D ∧
    tail w q G (t*a) k s D ≤ t ^ 3 * tail w q G a k s D := by
  have hw' : 0 < w := by linarith
  have h (d : ℕ) := hG (a / 2 ^ d) (by positivity) t ht
  have hp (d : ℕ) : 0 ≤ (4 / w) ^ d * (q (k+d) / q k) :=
    mul_nonneg (by positivity) (hq d).1
  unfold tail
  constructor
  · refine sum_le_sum fun i _ => ?_
    unfold term
    rw [mul_div_assoc t]
    exact mul_le_mul_of_nonneg_left (h _).1 (hp _)
  · rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold term
    rw [mul_div_assoc t, mul_left_comm (t ^ 3)]
    exact mul_le_mul_of_nonneg_left (h _).2 (hp _)

private theorem residual {x y : ℝ} (ht : 1 ≤ t) (hx : 0 ≤ x)
    (h₁ : x ≤ y) (h₂ : y ≤ t ^ 3 * x) :
    0 ≤ x - y / t ^ 3 ∧ x - y / t ^ 3 ≤ 3 * (t - 1) * x := by
  have ht' : 0 < t := zero_lt_one.trans_le ht
  constructor
  · rw [sub_nonneg, div_le_iff₀ (by positivity), mul_comm]
    exact h₂
  · have hb : 1 - 1 / t ^ 3 ≤ 3 * (t - 1) := by
      rw [sub_le_comm, le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sq_nonneg (t-1)) (show 0 ≤ 3*t^2+2*t+1 by positivity)]
    calc
      x - y / t ^ 3 ≤ x - x / t ^ 3 := by gcongr
      _ = (1 - 1 / t ^ 3) * x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb hx

/-- At a common unscaled length cutoff, the two higher-shell sums differ by
at most 48 C (t-1)/w. The leading shell survives with coefficient one. -/
theorem atom_bounds (hw : 16 ≤ w) (hC : 0 ≤ C) (hq : Envelope q k C)
    (hk : 0 < q k) (hk' : 0 < q (k+1)) (hG : Bounded G) (hc : Cubic G)
    (ha : 0 ≤ a) (ht : 1 ≤ t) (D : ℕ) :
    tail w q G a k 0 (D+1) -
      (4 / w) * (q (k+1) / q k) * tail w q G (t*a/2) (k+1) 0 D / t ^ 3 ∈
        Set.Icc (G a) (G a + 48 * C * (t-1) / w) := by
  rw [cancel hk hk']
  obtain ⟨hx,hu⟩ := positive_bounds hw hC hq hG ha D
  obtain ⟨h₁,h₂⟩ := tail_cubic hw hq hc ha ht 1 D
  obtain ⟨h₃,h₄⟩ := residual ht hx h₁ h₂
  exact ⟨le_add_of_nonneg_right h₃, add_le_add_right
    (h₄.trans ((mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ 3 * (t-1))).trans_eq
      (by ring))) _⟩

/-- The second leading scale divided by the first, using the adjacent ratio
from the cardinality tilt. The common geometric prefactor has cancelled. -/
theorem second_scale {b : ℕ → ℝ} {M : ℝ} (hM : 0 < M) (hb : 0 < b k)
    (hr : b (k+1) / b k = q (k+1) / q k / w) :
    (b (k+1) / (M * 2 ^ (k+1))) / (((2 : ℝ) ^ k + 1) / 2 ^ (k+1)) ^ 3 /
      (b k / (M * 2 ^ k)) =
      (4 / w) * (q (k+1) / q k) / (1 + 1 / 2 ^ k) ^ 3 := by
  calc
    _ = 4 * (b (k+1) / b k) / (1 + 1 / 2 ^ k) ^ 3 := by
      rw [pow_succ]
      field_simp
      ring
    _ = _ := by rw [hr]; ring

/-- In units of the same leading mass at k, let U and V be the two measured
survivals at 2^k and 2^k + 1. Only their stated approximation errors are
assumed. G can be the actual shape CDF F, or identically one. -/
theorem observed_atom (hw : 16 ≤ w) (hC : 0 ≤ C) (hq : Envelope q k C)
    (hk : 0 < q k) (hk' : 0 < q (k+1)) (hG : Bounded G) (hc : Cubic G)
    (ha : 0 ≤ a) (D : ℕ) {U V e₀ e₁ : ℝ}
    (hU : |U - tail w q G a k 0 (D+1)| ≤ e₀)
    (hV : |V - (4 / w) * (q (k+1) / q k) *
      tail w q G ((1 + 1 / 2 ^ k)*a/2) (k+1) 0 D / (1 + 1 / 2 ^ k) ^ 3| ≤ e₁) :
    |(U - V) - G a| ≤ e₀ + e₁ + 48 * C / (w * 2 ^ k) := by
  have ht : (1 : ℝ) ≤ 1 + 1 / 2 ^ k := le_add_of_nonneg_right (by positivity)
  obtain ⟨hl,hu⟩ := atom_bounds hw hC hq hk hk' hG hc ha ht D
  rw [show 48 * C * (1 + 1 / 2 ^ k - 1) / w = 48 * C / (w * 2 ^ k) by ring] at hu
  have hw' : 0 < w := by linarith
  have he : 0 ≤ 48 * C / (w * 2 ^ k) := by positivity
  rw [abs_le] at hU hV ⊢
  constructor <;> linarith

end
end GrossCrossings.Directional.SignFiberDyadicSeries
