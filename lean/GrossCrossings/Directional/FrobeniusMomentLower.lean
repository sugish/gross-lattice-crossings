import GrossCrossings.Directional.FrobeniusMoments
import GrossCrossings.Directional.FrobeniusReflection
import GrossCrossings.Directional.FrobeniusMany
import GrossCrossings.Directional.FrobeniusStripSample
import GrossCrossings.Directional.FrobeniusMultiplicity

/-!
# A lower bound for the critical moment from geometric counts

The witnesses can repeat between layers. The pointwise upper bound is
linear in the scale, whereas the normalization uses its n-th power.
This gives a summable geometric series starting at the first hit.
-/

open Finset
open GrossCrossings.Directional.FrobeniusWitness
open GrossCrossings.Directional.FrobeniusMoments
open GrossCrossings.Directional.FrobeniusReflection
open GrossCrossings.Directional.FrobeniusStripCount
open GrossCrossings.Directional.FrobeniusStripSample
open GrossCrossings.Directional.FrobeniusMultiplicity
open GrossCrossings.Directional.FrobeniusMany (threshold many)

namespace GrossCrossings.Directional.FrobeniusMomentLower

variable {n q : ℕ}

/-- Exponents from `3m+3` to `4m`, inclusive, where `m = floor(log_{8^12} q)`. -/
def count (q : ℕ) := Nat.log (8 ^ 12) q - 2

def scale (q j : ℕ) := 8 ^ (3 * Nat.log (8 ^ 12) q + 3 + j)

theorem scale_pos (q j : ℕ) : 0 < scale q j := by unfold scale; positivity

theorem scale_step (q j : ℕ) : 2 * scale q j ≤ scale q (j + 1) := by
  unfold scale
  rw [← add_assoc, pow_succ]
  omega

theorem scale_mem (hq : 0 < q) {j : ℕ} (hj : j ∈ range (count q)) :
    q ≤ scale q j ^ 4 ∧ scale q j ^ 3 ≤ q := by
  rw [mem_range, count] at hj
  have hlo := Nat.lt_pow_succ_log_self (by decide : 1 < 8 ^ 12) q
  have hhi := Nat.pow_log_le_self (8 ^ 12) hq.ne'
  unfold scale
  rw [← pow_mul] at hlo hhi
  rw [← pow_mul, ← pow_mul]
  exact ⟨hlo.le.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    (Nat.pow_le_pow_right (by decide) (by omega)).trans hhi⟩

theorem log_le_count (hq : 0 < q) :
    Real.log q ≤ ((count q : ℝ) + 3) * Real.log ((8 : ℝ) ^ 12) := by
  have hx : q ≤ (8 ^ 12) ^ (count q + 3) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 8 ^ 12) q).le.trans
      (Nat.pow_le_pow_right (by decide) (by unfold count; omega))
  have hx' : (q : ℝ) ≤ ((8 : ℝ) ^ 12) ^ (count q + 3) := by exact_mod_cast hx
  have hh := Real.log_le_log (by positivity) hx'
  rwa [Real.log_pow _ (count q + 3), Nat.cast_add, Nat.cast_ofNat] at hh

private theorem half_step (hn : 2 ≤ n) {u v B : ℝ} (hB : 0 ≤ B)
    (hu : 0 < u) (hv : 0 < v) (h : 2 * u ≤ v) :
    2 * (B / v ^ (n - 1)) ≤ B / u ^ (n - 1) := by
  have hpow : 2 * u ^ (n - 1) ≤ v ^ (n - 1) := by
    have h2 : (2 : ℝ) ≤ 2 ^ (n - 1) := by
      simpa only [pow_one] using
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ n - 1 by omega)
    refine (mul_le_mul_of_nonneg_right h2 (pow_nonneg hu.le _)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h _
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  simpa only [mul_left_comm, mul_assoc, mul_comm] using mul_le_mul_of_nonneg_left hpow hB

private theorem geometric_aux (hn : 2 ≤ n) {B : ℝ} (hB : 0 ≤ B) (m : ℕ)
    (N : ℕ → ℕ) (L : ℕ → ℝ) (hL : ∀ j, 0 < L j) (hs : ∀ j, 2 * L j ≤ L (j + 1))
    (hm : ∀ j ∈ range m, (N j : ℝ) ≤ B * L j) :
    (∑ j ∈ range m, (N j : ℝ) / L j ^ n) ≤ 2 * B ^ n ∧
    (∑ j ∈ range m, (N j : ℝ) / L j ^ n) ≤ 2 * (B / L 0 ^ (n - 1)) := by
  induction m generalizing N L with
  | zero =>
    have := hL 0
    simp only [range_zero, sum_empty]
    constructor <;> positivity
  | succ m ih =>
    obtain ⟨hfirst, hsecond⟩ := ih (fun j => N (j + 1)) (fun j => L (j + 1))
      (fun j => hL (j + 1)) (fun j => hs (j + 1))
      (fun j hj => hm (j + 1) (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hj))))
    have h0 := hm 0 (mem_range.mpr (Nat.succ_pos _))
    have hL0 := hL 0
    have hterm : (N 0 : ℝ) / L 0 ^ n ≤ B / L 0 ^ (n - 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      refine (mul_le_mul_of_nonneg_right h0 (by positivity : 0 ≤ L 0 ^ (n - 1))).trans_eq ?_
      rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have hrest := hsecond.trans (half_step hn hB hL0 (hL 1) (hs 0))
    rw [sum_range_succ']
    have hs' := (add_le_add hrest hterm).trans_eq (two_mul _).symm
    refine ⟨?_, hs'⟩
    by_cases hz : N 0 = 0
    · rw [hz, Nat.cast_zero, zero_div, add_zero]
      exact hfirst
    have hb : 1 ≤ B * L 0 := (show (1 : ℝ) ≤ N 0 by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz).trans h0
    refine hs'.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [div_le_iff₀ (by positivity)]
    have hp := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := n - 1) hb) hB
    rwa [mul_one, mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)] at hp

/-- The lower cutoff is automatic because a positive witness count is at least one. -/
theorem geometric (hn : 2 ≤ n) {B : ℝ} (hB : 0 ≤ B) (m : ℕ)
    (N : ℕ → ℕ) (L : ℕ → ℝ) (hL : ∀ j, 0 < L j) (hs : ∀ j, 2 * L j ≤ L (j + 1))
    (hm : ∀ j ∈ range m, (N j : ℝ) ≤ B * L j) :
    ∑ j ∈ range m, (N j : ℝ) / L j ^ n ≤ 2 * B ^ n :=
  (geometric_aux hn hB m N L hL hs hm).1

theorem one_le_moment (hn : 0 < n) (hq : 0 < q) :
    1 ≤ moment (Fin n) q := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hs : (0 : ℝ) < (sample (Fin n) q).card := by exact_mod_cast sample_card_pos (Fin n) hq
  rw [moment, le_div_iff₀ hs, one_mul, Fintype.card_fin]
  calc
    _ = ∑ _a ∈ sample (Fin n) q, (1 : ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro a ha
      obtain ⟨hx, hp⟩ := mem_sample.mp ha
      exact one_le_pow₀ (one_le_Z hp hq (fun i => (hx i).1) Fintype.card_ne_zero)

private theorem sum_le_moment (hn : 0 < n) (hq : 0 < q) :
    ∑ a ∈ sample (Fin n) q, Z a q ^ n ≤ (q : ℝ) ^ n * moment (Fin n) q := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hs : (0 : ℝ) < (sample (Fin n) q).card := by exact_mod_cast sample_card_pos (Fin n) hq
  have hc := sample_card_le (Fin n) q
  rw [Fintype.card_fin] at hc
  have hc' : ((sample (Fin n) q).card : ℝ) ≤ (q : ℝ) ^ n := by exact_mod_cast hc
  calc
    _ = ((sample (Fin n) q).card : ℝ) * moment (Fin n) q := by
      rw [moment, Fintype.card_fin, mul_div_cancel₀ _ hs.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hc' (zero_le_one.trans (one_le_moment hn hq))

/-- Reinsert the normalization after the geometric estimate. -/
theorem point (hn : 0 < n) (hq : 0 < q) {a : Fin n → ℕ} (ha : a ∈ sample (Fin n) q) :
    (q : ℝ) ^ n * (6 * f a q / (q : ℝ) ^ 2) ^ n ≤
      (6 : ℝ) ^ n * q * Z a q ^ n := by
  have hx := (mem_sample.mp ha).1
  have hprod : 0 < ∏ i, (a i : ℝ) := prod_pos fun i _ => by exact_mod_cast (hx i).1
  have hle : (∏ i, (a i : ℝ)) ≤ (q : ℝ) ^ n := by
    calc
      _ ≤ ∏ _i : Fin n, (q : ℝ) :=
        prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ => by exact_mod_cast (hx i).2)
      _ = _ := by simp
  have he := Z_pow a q (show Fintype.card (Fin n) ≠ 0 by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at he
  have hr : (q : ℝ) * Z a q ^ n = (f a q : ℝ) ^ n / ∏ i, (a i : ℝ) := by
    rw [he]
    field_simp
  rw [mul_assoc ((6 : ℝ) ^ n), hr, ← mul_pow,
    show (q : ℝ) * (6 * f a q / (q : ℝ) ^ 2) = 6 * ((f a q : ℝ) / q) by field_simp,
    mul_pow, div_pow]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hprod hle)
    (by positivity)

/-- Weighted witness counts at the selected scales. -/
noncomputable def mass (q n : ℕ) (N : ℕ → (Fin n → ℕ) → ℕ) (a : Fin n → ℕ) :=
  ∑ j ∈ range (count q), (N (scale q j) a : ℝ) / (scale q j : ℝ) ^ n

theorem mass_le (hn : 2 ≤ n) (hq : 0 < q) (N : ℕ → (Fin n → ℕ) → ℕ)
    {a : Fin n → ℕ} (ha : a ∈ sample (Fin n) q)
    (hm : ∀ L : ℕ, L ^ 3 ≤ q →
      (N L a : ℝ) ≤ 6 * (f (reflect q a) q : ℝ) / (q : ℝ) ^ 2 * L) :
    (q : ℝ) ^ n * mass q n N a ≤
      2 * (6 : ℝ) ^ n * q * Z (reflect q a) q ^ n := by
  have h := geometric hn (by positivity : 0 ≤ 6 * (f (reflect q a) q : ℝ) / (q : ℝ) ^ 2)
    (count q) (fun j => N (scale q j) a) (fun j => (scale q j : ℝ))
    (fun j => by exact_mod_cast scale_pos q j) (fun j => by exact_mod_cast scale_step q j)
    (fun j hj => hm _ (scale_mem hq hj).2)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (q : ℝ) ^ n)).trans ?_
  rw [mul_left_comm, mul_assoc (2 : ℝ), mul_assoc (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (point (by omega) hq (reflect_mem ha)) (by norm_num)

theorem layers_le (hq : 0 < q) (N : ℕ → (Fin n → ℕ) → ℕ)
    (hc : ∀ L : ℕ, q ≤ L ^ 4 → L ^ 3 ≤ q →
      (q : ℝ) * (L : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 3) * ∑ a ∈ sample (Fin n) q, (N L a : ℝ)) :
    (count q : ℝ) * q ≤ (2 : ℝ) ^ (n + 3) * ∑ a ∈ sample (Fin n) q, mass q n N a := by
  unfold mass
  rw [sum_comm, mul_sum]
  calc
    _ = ∑ _j ∈ range (count q), (q : ℝ) := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ _ := by
      refine sum_le_sum (fun j hj => ?_)
      have hs := scale_pos q j
      simp only [div_eq_mul_inv, ← sum_mul]
      rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact hc _ (scale_mem hq hj).1 (scale_mem hq hj).2

/-- A coefficient independent of the modulus. -/
noncomputable def factor (n : ℕ) : ℝ := 2 ^ (n + 3) * (2 * 6 ^ n) * 2 ^ n

/-- Combine the layerwise lower counts with the linear multiplicity estimate.
The powers of the modulus cancel exactly, before passing to logarithms. -/
theorem count_le (hn : 2 ≤ n) (hq : 0 < q) (N : ℕ → (Fin n → ℕ) → ℕ)
    (hc : ∀ L : ℕ, q ≤ L ^ 4 → L ^ 3 ≤ q →
      (q : ℝ) * (L : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 3) * ∑ a ∈ sample (Fin n) q, (N L a : ℝ))
    (hm : ∀ L : ℕ, L ^ 3 ≤ q → ∀ a ∈ sample (Fin n) q,
      (N L a : ℝ) ≤ 6 * (f (reflect q a) q : ℝ) / (q : ℝ) ^ 2 * L) :
    (count q : ℝ) ≤ factor n * moment (Fin n) q := by
  have hsum : (q : ℝ) ^ n * (∑ a ∈ sample (Fin n) q, mass q n N a) ≤
      2 * (6 : ℝ) ^ n * q * ∑ a ∈ sample (Fin n) q, Z (reflect q a) q ^ n := by
    rw [mul_sum, mul_sum]
    exact sum_le_sum (fun a ha => mass_le hn hq N ha (fun L hL => hm L hL a ha))
  have hr := sum_reflect q (fun a : Fin n → ℕ => Z a q ^ n)
    (fun a _ => pow_nonneg (Z_nonneg a q) n)
  rw [Fintype.card_fin] at hr
  have hz := hr.trans (mul_le_mul_of_nonneg_left (sum_le_moment (by omega : 0 < n) hq)
    (by positivity))
  have hm' := hsum.trans (mul_le_mul_of_nonneg_left hz (by positivity))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (q : ℝ) ^ n * q)
  calc
    _ = (q : ℝ) ^ n * ((count q : ℝ) * q) := by ring
    _ ≤ (q : ℝ) ^ n * (2 ^ (n + 3) * ∑ a ∈ sample (Fin n) q, mass q n N a) :=
      mul_le_mul_of_nonneg_left (layers_le hq N hc) (by positivity)
    _ ≤ (q : ℝ) ^ n * q * (factor n * moment (Fin n) q) := by
      rw [mul_left_comm]
      refine (mul_le_mul_of_nonneg_left hm' (by positivity)).trans_eq ?_
      unfold factor
      ring

/-- The baseline moment covers the loss of the first three scale indices. -/
theorem log_le (hn : 2 ≤ n) (hq : 0 < q)
    (h : (count q : ℝ) ≤ factor n * moment (Fin n) q) :
    Real.log q ≤ (factor n + 3) * Real.log ((8 : ℝ) ^ 12) * moment (Fin n) q := by
  refine (log_le_count hq).trans ?_
  have hlog : 0 ≤ Real.log ((8 : ℝ) ^ 12) := Real.log_nonneg (by norm_num)
  have h3 := mul_le_mul_of_nonneg_left (one_le_moment (by omega : 0 < n) hq)
    (by norm_num : (0 : ℝ) ≤ 3)
  rw [mul_one] at h3
  refine (mul_le_mul_of_nonneg_right (add_le_add h h3) hlog).trans_eq ?_
  ring

/-- The only losses come from the explicit grid, the large-modulus
cutoff for the count, and the fixed dimension. -/
noncomputable def lowerFactor (n : ℕ) : ℝ :=
  max threshold ((factor n + 3) * Real.log ((8 : ℝ) ^ 12))

theorem lowerFactor_pos (n : ℕ) : 0 < lowerFactor n := by
  apply lt_of_lt_of_le _ (le_max_right _ _)
  unfold factor
  exact mul_pos (by positivity) (Real.log_pos (by norm_num))

/-- Logarithmic growth from below for the actual critical moment, at every
fixed last coordinate. No restriction on the prime factors is required. -/
theorem lower (hn : 2 ≤ n) (hq : 1 < q) :
    Real.log q ≤ lowerFactor n * moment (Fin n) q := by
  have hq₀ : 0 < q := by omega
  have h1 := one_le_moment (by omega : 0 < n) hq₀
  by_cases h : threshold ≤ Real.log q
  · let N (L : ℕ) (a : Fin n → ℕ) :=
      ((range q).filter fun t => ∀ i, a i ∈ strip q t L).card
    refine le_trans (log_le hn hq₀ ?_)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans h1))
    refine count_le hn hq₀ N ?_ (fun _ hL _ ha => multiplicity hn hq hL ha)
    intro L hL hL'
    have hlt : L < q := by
      by_contra! hle
      have hq' : q < q ^ 3 := by
        simpa only [pow_one] using pow_lt_pow_right₀ hq (by decide : 1 < 3)
      exact hq'.not_ge ((Nat.pow_le_pow_left hle 3).trans hL')
    exact many_in_strip hn hlt (many hq h hL)
  · refine (not_le.mp h).le.trans ((show threshold ≤ lowerFactor n from le_max_left _ _).trans ?_)
    exact le_mul_of_one_le_right (lowerFactor_pos n).le h1

end GrossCrossings.Directional.FrobeniusMomentLower
