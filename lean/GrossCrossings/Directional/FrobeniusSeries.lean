import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic shells for short relations

The weighted upper bound per shell has ratio exactly 1/4, uniformly
in the dimension. Half-open shells make the decomposition exact,
including radii that lie on a dyadic boundary.
-/

namespace GrossCrossings.Directional.FrobeniusSeries

open Finset
noncomputable section

theorem shell_term (n j : ℕ) :
    ((2 : ℝ) ^ (j+2)) ^ n * (1/(2*(50*2^j))) ^ (n+2) =
      ((1/25 : ℝ)^n / 10000) * (1/4)^j := by
  have hs : 2 * (50 * (2 : ℝ)^j) = 2^j * 100 := by ring
  have hq : (2 : ℝ)^(j+2) / (2^j * 100) = 1/25 := by
    rw [pow_add, mul_div_mul_left _ _ (by positivity : (2 : ℝ)^j ≠ 0)]
    norm_num
  have hp : ((2 : ℝ)^j)^2 = 4^j := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [hs, pow_add _ n 2, ← mul_assoc, ← mul_pow, mul_one_div, hq, div_pow 1 ((2 : ℝ)^j * 100) 2, one_pow,
    mul_pow, hp, div_pow 1 4 j, one_pow]
  ring

/-- Exact finite sum including `J = 0` and `n = 0`. -/
theorem shell_exact (n J : ℕ) :
    (∑ j ∈ range J, ((2 : ℝ) ^ (j+2)) ^ n * (1/(2*(50*2^j))) ^ (n+2)) =
      (1/25 : ℝ)^n * (1 - (1/4)^J) / 7500 := by
  simp_rw [shell_term]
  have hg : (∑ j ∈ range J, (1/4 : ℝ)^j) = 4/3 * (1 - (1/4)^J) := by
    linarith only [geom_sum_mul (1/4 : ℝ) J]
  rw [← mul_sum, hg]
  ring

theorem shell_upper (n J : ℕ) :
    (∑ j ∈ range J, ((2 : ℝ) ^ (j+2)) ^ n * (1/(2*(50*2^j))) ^ (n+2)) <
      (1/25 : ℝ)^n / 7500 := by
  rw [shell_exact]
  have hp : 0 < (1/25 : ℝ)^n * (1/4)^J := by positivity
  linarith only [hp]

theorem shell_lt_one (n J : ℕ) :
    (∑ j ∈ range J, ((2 : ℝ) ^ (j+2)) ^ n * (1/(2*(50*2^j))) ^ (n+2)) < 1 := by
  refine (shell_upper n J).trans ?_
  have h : (1/25 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

variable {T : Type*} [Fintype T]

/-- The lower boundary is included. -/
def shell (ρ : T → ℝ) (j : ℕ) : Finset T :=
  univ.filter fun t => 50 * 2^j ≤ ρ t ∧ ρ t < 50 * 2^(j+1)

@[simp] theorem mem_shell {ρ : T → ℝ} {j : ℕ} {t : T} :
    t ∈ shell ρ j ↔ 50 * 2^j ≤ ρ t ∧ ρ t < 50 * 2^(j+1) := by
  simp [shell]

/-- For a finite family, one cutoff works for all its members.
No estimate of the largest radius is required. -/
theorem finite_decomposition (w ρ : T → ℝ) (hρ : ∀ t, 50 ≤ ρ t) :
    ∃ J : ℕ, (∑ t, w t) = ∑ j ∈ range J, ∑ t ∈ shell ρ j, w t := by
  let B : ℕ → Finset T := fun j => univ.filter (fun t => ρ t < 50 * 2^j)
  have hb (j : ℕ) : 50 * (2 : ℝ)^j ≤ 50 * 2^(j+1) := by
    rw [pow_succ]
    linarith only [pow_pos (by norm_num : (0 : ℝ) < 2) j]
  have he (j : ℕ) : (∑ t ∈ shell ρ j, w t) =
      (∑ t ∈ B (j+1), w t) - ∑ t ∈ B j, w t := by
    have h₁ : (B (j+1)).filter (fun t => ρ t < 50 * 2^j) = B j := by
      ext t
      simp only [B, mem_filter, mem_univ, true_and]
      exact and_iff_right_of_imp (fun ht => ht.trans_le (hb j))
    have h₂ : (B (j+1)).filter (fun t => ¬ ρ t < 50 * 2^j) = shell ρ j := by
      ext t
      simp [B, and_comm]
    have h := sum_filter_add_sum_filter_not (B (j+1)) (fun t => ρ t < 50 * 2^j) w
    rw [h₁, h₂] at h
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)
  obtain ⟨m, hm⟩ := (Set.finite_range ρ).bddAbove
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (m / 50) (by norm_num : (1 : ℝ) < 2)
  have h0 : B 0 = ∅ := by
    ext t
    simp [B, not_lt.mpr (hρ t)]
  have hall : B J = univ := by
    refine eq_univ_of_forall ?_
    intro t
    exact mem_filter.mpr ⟨mem_univ _, by linarith only [hm (Set.mem_range_self t), hJ]⟩
  refine ⟨J, ?_⟩
  simp_rw [he]
  rw [sum_range_sub (fun j => ∑ t ∈ B j, w t), hall, h0, sum_empty, sub_zero]

/-- A uniform upper bound. The weights may even have either sign,
and the boundary value `ρ = 50` is permitted. -/
theorem weighted_upper (n : ℕ) (w ρ : T → ℝ) (hρ : ∀ t, 50 ≤ ρ t)
    (hc : ∀ j, (shell ρ j).card ≤ (2 ^ (j+2)) ^ n)
    (hw : ∀ j, ∀ t ∈ shell ρ j, w t ≤ (1/(2*(50*2^j))) ^ (n+2)) :
    (∑ t, w t) < (1/25 : ℝ)^n / 7500 := by
  obtain ⟨J, hJ⟩ := finite_decomposition w ρ hρ
  rw [hJ]
  refine lt_of_le_of_lt (sum_le_sum ?_) (shell_upper n J)
  intro j _
  have hcast : ((shell ρ j).card : ℝ) ≤ ((2 : ℝ) ^ (j+2)) ^ n := by
    exact_mod_cast hc j
  refine (sum_le_sum (hw j)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcast (by positivity)

/-- The mass of all long, nonnegative contributions lies in `[0,1)`. -/
theorem weighted_mass (n : ℕ) (w ρ : T → ℝ) (h₀ : ∀ t, 0 ≤ w t) (hρ : ∀ t, 50 < ρ t)
    (hc : ∀ j, (shell ρ j).card ≤ (2 ^ (j+2)) ^ n)
    (hw : ∀ j, ∀ t ∈ shell ρ j, w t ≤ (1/(2*(50*2^j))) ^ (n+2)) :
    0 ≤ ∑ t, w t ∧ (∑ t, w t) < 1 := by
  refine ⟨sum_nonneg (fun t _ => h₀ t), ?_⟩
  have h := weighted_upper n w ρ (fun t => (hρ t).le) hc hw
  have h' : (1/25 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem weighted_lt_one (n : ℕ) (w ρ : T → ℝ) (h₀ : ∀ t, 0 ≤ w t) (hρ : ∀ t, 50 < ρ t)
    (hc : ∀ j, (shell ρ j).card ≤ (2 ^ (j+2)) ^ n)
    (hw : ∀ j, ∀ t ∈ shell ρ j, w t ≤ (1/(2*(50*2^j))) ^ (n+2)) :
    (∑ t, w t) < 1 :=
  (weighted_mass n w ρ h₀ hρ hc hw).2

end
end GrossCrossings.Directional.FrobeniusSeries
