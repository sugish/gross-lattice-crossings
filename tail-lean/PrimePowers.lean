import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Removal of higher prime powers from four progression counts

All cutoffs in the progression counts are strict. The four classes contain
no square. Removing the entire square contribution in the standard
Chebyshev upper bound leaves a cube root and a fifth root, with no loss
of a logarithm. This is independent of any zero hypothesis.
-/

noncomputable section
namespace PrimePowers
open Finset Filter Asymptotics
open ArithmeticFunction

/-- Strict-cutoff von Mangoldt count in a class modulo 24. -/
def psi (a N : ℕ) : ℝ :=
  ∑ n ∈ range N, if n % 24 = a then vonMangoldt n else 0

/-- Strict-cutoff logarithmic count of primes in a class modulo 24. -/
def theta (a N : ℕ) : ℝ :=
  ∑ n ∈ range N, if n % 24 = a ∧ n.Prime then Real.log n else 0

theorem square_exclusion (a : ℕ) (ha : a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23) (m : ℕ) :
    m ^ 2 % 24 ≠ a := by
  have finite : ∀ i : Fin 24, (i.val ^ 2) % 24 ≠ 13 ∧ (i.val ^ 2) % 24 ≠ 17 ∧
      (i.val ^ 2) % 24 ≠ 19 ∧ (i.val ^ 2) % 24 ≠ 23 := by decide
  rw [Nat.pow_mod]
  have h := finite ⟨m % 24, Nat.mod_lt m (by decide)⟩
  dsimp only at h
  rcases ha with rfl | rfl | rfl | rfl <;> tauto

theorem even_power_exclusion (a : ℕ) (ha : a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23)
    (m k : ℕ) : m ^ (2*k) % 24 ≠ a := by
  rw [mul_comm, pow_mul]
  exact square_exclusion a ha _

def extras (a N : ℕ) : Finset ℕ :=
  (range N).filter fun n => n % 24 = a ∧ ¬n.Prime

theorem strict_difference (a N : ℕ) :
    psi a N - theta a N = ∑ n ∈ extras a N, vonMangoldt n := by
  rw [psi, theta, ← sum_sub_distrib, extras, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases hp : n.Prime
  · simp [hp, vonMangoldt_apply_prime hp]
  · simp [hp]

theorem strict_nonneg (a N : ℕ) : 0 ≤ psi a N - theta a N := by
  rw [strict_difference]
  exact sum_nonneg fun _ _ => vonMangoldt_nonneg

def squares (N : ℕ) : Finset ℕ :=
  (Ioc 0 (Nat.sqrt N)).image (fun m => m ^ 2)

/-- For every base m, the weight of its square equals its own weight.
This includes m itself a higher power. -/
theorem square_mass (N : ℕ) : ∑ n ∈ squares N, vonMangoldt n =
    Chebyshev.psi ((N : ℝ) ^ (2 : ℝ)⁻¹) := by
  have inj : Function.Injective (fun m : ℕ => m ^ 2) :=
    fun _ _ h => (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp h
  rw [squares, sum_image inj.injOn, ← one_div, ← Real.sqrt_eq_rpow, Chebyshev.psi,
    Real.nat_floor_real_sqrt_eq_nat_sqrt]
  exact sum_congr rfl fun _ _ => vonMangoldt_apply_pow (by decide : 2 ≠ 0)

/-- The disjoint sets on the left both contribute to the full error on the
right. Here we allow the full count to include the upper endpoint N. -/
theorem disjoint_bound (a N : ℕ) (ha : a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23) :
    psi a N - theta a N + Chebyshev.psi ((N : ℝ) ^ (2 : ℝ)⁻¹) ≤
      Chebyshev.psi N - Chebyshev.theta N := by
  have hd : Disjoint (extras a N) (squares N) := by
    rw [Finset.disjoint_left]
    intro n hn hs
    obtain ⟨m, _, rfl⟩ := mem_image.mp hs
    exact square_exclusion a ha m (mem_filter.mp hn).2.1
  rw [strict_difference, ← square_mass, ← sum_union hd, Chebyshev.psi_sub_theta_eq_sum_not_prime,
    Nat.floor_natCast]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
  intro n hn
  rcases mem_union.mp hn with h | h
  · obtain ⟨hr, he, hp⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, (mem_range.mp hr).le⟩, hp⟩
    omega
  · obtain ⟨m, hm, rfl⟩ := mem_image.mp h
    obtain ⟨hm0, hmN⟩ := mem_Ioc.mp hm
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨pow_pos hm0 _, ?_⟩, Nat.Prime.not_prime_pow (by decide)⟩
    exact (Nat.pow_le_pow_left hmN 2).trans (Nat.sqrt_le' N)

theorem cube_fifth_bound (a N : ℕ) (ha : a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23) :
    psi a N - theta a N ≤ Chebyshev.psi ((N : ℝ) ^ (3 : ℝ)⁻¹) +
      Chebyshev.psi ((N : ℝ) ^ (5 : ℝ)⁻¹) := by
  linarith [disjoint_bound a N ha, Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi N]

theorem explicit_bound (a N : ℕ) (ha : a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23) :
    psi a N - theta a N ≤ (Real.log 4 + 4) *
      ((N : ℝ) ^ (3 : ℝ)⁻¹ + (N : ℝ) ^ (5 : ℝ)⁻¹) := by
  rw [mul_add]
  exact (cube_fifth_bound a N ha).trans
    (add_le_add (Chebyshev.psi_le_const_mul_self (by positivity))
      (Chebyshev.psi_le_const_mul_self (by positivity)))

theorem lower_power (r : ℝ) (hr : r < 1/2) :
    (fun N : ℕ => (N : ℝ) ^ r) =o[atTop] (fun N => Real.sqrt N) := by
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    exact fun h => ((by positivity : 0 < Real.sqrt (N : ℝ)).ne' h).elim
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hr)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  simp only [Function.comp_apply, Real.sqrt_eq_rpow, neg_sub,
    Real.rpow_sub (by positivity : (0:ℝ) < N)]

theorem psi_sub_theta_isLittleO (a : ℕ) (ha : a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23) :
    (fun N : ℕ => psi a N - theta a N) =o[atTop] (fun N => Real.sqrt N) := by
  refine IsBigO.trans_isLittleO (isBigO_of_le _ fun N => ?_)
    (((lower_power (3 : ℝ)⁻¹ (by norm_num)).add (lower_power (5 : ℝ)⁻¹ (by norm_num))).const_mul_left
      (Real.log 4 + 4))
  rw [Real.norm_eq_abs, abs_of_nonneg (strict_nonneg a N), Real.norm_eq_abs]
  exact (explicit_bound a N ha).trans (le_abs_self _)

/-- Strict real cutoffs correspond to the ceiling, including at integral x. -/
theorem mem_strict {x : ℝ} {n : ℕ} : n ∈ range ⌈x⌉₊ ↔ (n : ℝ) < x := by
  rw [mem_range, Nat.lt_ceil]

theorem psi_sub_theta_real (a : ℕ) (ha : a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23) :
    (fun x : ℝ => psi a ⌈x⌉₊ - theta a ⌈x⌉₊) =o[atTop] Real.sqrt := by
  refine ((psi_sub_theta_isLittleO a ha).comp_tendsto tendsto_nat_ceil_atTop).trans_isBigO ?_
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := by linarith
  have h := Nat.ceil_lt_add_one hx0
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [Real.sq_sqrt hx0]⟩

/-- A single explicit constant works simultaneously for d = 1, 3, 5, 25. -/
theorem log_window_bound (a : ℕ) (ha : a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23)
    {d u : ℝ} (hd : 1 ≤ d) (hd' : d ≤ 25) (hu : 0 ≤ u) :
    |psi a ⌈d * Real.exp u⌉₊ - theta a ⌈d * Real.exp u⌉₊| ≤
      2 * (Real.log 4 + 4) * (26 : ℝ) ^ (3 : ℝ)⁻¹ * Real.exp (u / 3) := by
  let N := ⌈d * Real.exp u⌉₊
  have he : 1 ≤ Real.exp u := Real.one_le_exp_iff.mpr hu
  have hu' : 1 ≤ d * Real.exp u := one_le_mul_of_one_le_of_one_le hd he
  have hN : 1 ≤ (N : ℝ) := hu'.trans (Nat.le_ceil _)
  have hN' : (N : ℝ) ≤ 26 * Real.exp u := by
    have h : (N : ℝ) < d * Real.exp u + 1 := Nat.ceil_lt_add_one (by linarith)
    nlinarith
  have h53 : (N : ℝ) ^ (5 : ℝ)⁻¹ ≤ (N : ℝ) ^ (3 : ℝ)⁻¹ :=
    Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have h3 := Real.rpow_le_rpow (Nat.cast_nonneg _) hN' (by norm_num : 0 ≤ (3 : ℝ)⁻¹)
  rw [Real.mul_rpow (by norm_num) (Real.exp_pos u).le, ← Real.exp_mul, ← div_eq_mul_inv] at h3
  rw [abs_of_nonneg (strict_nonneg a _)]
  refine (explicit_bound a N ha).trans ?_
  calc
    _ ≤ (Real.log 4 + 4) * (2 * ((26 : ℝ) ^ (3 : ℝ)⁻¹ * Real.exp (u / 3))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

/-- A pure cube-root bound suitable for integration against the Abel kernel. -/
theorem real_bound (a : ℕ) (ha : a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23)
    {y : ℝ} (hy : 2 ≤ y) :
    |psi a ⌈y⌉₊ - theta a ⌈y⌉₊| ≤ 4 * (Real.log 4 + 4) * y ^ (3 : ℝ)⁻¹ := by
  let N := ⌈y⌉₊
  have hy0 : 0 ≤ y := by linarith
  have hN : 1 ≤ (N : ℝ) := (show 1 ≤ y by linarith).trans (Nat.le_ceil _)
  have hN' : (N : ℝ) ≤ 2 * y := (Nat.ceil_lt_add_one hy0).le.trans (by linarith)
  have h53 : (N : ℝ) ^ (5 : ℝ)⁻¹ ≤ (N : ℝ) ^ (3 : ℝ)⁻¹ :=
    Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have h3 : (N : ℝ) ^ (3 : ℝ)⁻¹ ≤ 2 * y ^ (3 : ℝ)⁻¹ := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hN' (by norm_num : 0 ≤ (3 : ℝ)⁻¹)).trans ?_
    rw [Real.mul_rpow (by norm_num) hy0]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
  rw [abs_of_nonneg (strict_nonneg a _)]
  refine (explicit_bound a N ha).trans ?_
  calc
    _ ≤ (Real.log 4 + 4) * (4 * y ^ (3 : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

end PrimePowers
end

#print axioms PrimePowers.even_power_exclusion
#print axioms PrimePowers.explicit_bound
#print axioms PrimePowers.psi_sub_theta_isLittleO
#print axioms PrimePowers.psi_sub_theta_real
#print axioms PrimePowers.log_window_bound
#print axioms PrimePowers.real_bound
