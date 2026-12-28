import GrossCrossings.Directional.FullEnergy
import GrossCrossings.Directional.PartnerDivisor

/-!
# A subpower loss for the explicit energy bound

The logarithm itself is absorbed by the divisor maximum by considering
the divisors of the largest power of two below the determinant cutoff.
-/

namespace GrossCrossings.Directional.FullEnergy
open Finset

theorem logs {m N : ℕ} (hm : 0 < m) (hN : m ≤ N) :
    Nat.log 2 m + 1 ≤ peak N := by
  let l := Nat.log 2 m
  have hn : 2^l ≤ N := (Nat.pow_log_le_self 2 hm.ne').trans hN
  refine le_trans ?_ (peak_bound (by positivity : 0 < 2^l) hn)
  rw [← card_range (Nat.log 2 m + 1)]
  refine card_le_card_of_injOn (fun x : ℕ => 2^x) ?_ ?_
  · intro i hi
    exact Nat.mem_divisors.mpr ⟨pow_dvd_pow _ (Nat.le_of_lt_succ (mem_range.mp hi)),
      (by positivity)⟩
  · exact (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective.injOn

def multiplier : ℕ := 2916 + 304*21*216*4*8

private theorem simplify {V P l : ℕ} (hv : 0 < V) (hl : 1 ≤ l) (hp : l ≤ P) :
    ((2*V+1)^2 * (4+P*2))^2 +
      304 * V^2 * ((P * (l*((4+17*P)*(P * (216*(2*V)^2))))) * 8) ≤
      multiplier * P^4 * V^4 := by
  have h₁ : 2*V+1 ≤ 3*V := by omega
  have h₂ : 4+P*2 ≤ 6*P := by omega
  have h₃ : 4+17*P ≤ 21*P := by omega
  have hp' : 0 < P := by omega
  have hy : P^2 ≤ P^4 := Nat.pow_le_pow_right hp' (by decide)
  calc
    _ ≤ ((3*V)^2 * (6*P))^2 +
        304 * V^2 * ((P * (P*((21*P)*(P * (216*(2*V)^2))))) * 8) := by gcongr
    _ = 2916 * P^2 * V^4 + 304*21*216*4*8 * P^4 * V^4 := by ring
    _ ≤ 2916 * P^4 * V^4 + 304*21*216*4*8 * P^4 * V^4 := by gcongr
    _ = _ := by unfold multiplier; ring

theorem budget_peak {V : ℕ} (hv : 0 < V) :
    budget V ≤ multiplier * peak (64*V^4)^4 * V^4 := by
  have hN : 8*V^2 ≤ 64*V^4 := by
    have hx : V^2 ≤ V^4 := Nat.pow_le_pow_right hv (by decide)
    omega
  exact simplify hv (Nat.succ_pos _) (logs (by positivity) hN)

theorem budget_subpower {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ V : ℕ, 0 < V → (budget V:ℝ) ≤ C * (V:ℝ)^(4+ε) := by
  obtain ⟨C,hC,hP⟩ := PartnerDivisor.tauMax_subpower (show 0 < ε/16 by positivity)
  have hM : 0 < (multiplier:ℝ) := by exact_mod_cast (show 0 < multiplier by decide)
  refine ⟨multiplier * (C*64^(ε/16))^4,by positivity,?_⟩
  intro V hv
  have hp : (peak (64*V^4):ℝ) ≤ C * ((64:ℝ)*(V:ℝ)^4)^(ε/16) := by
    have hpc := hP (64*V^4)
    push_cast at hpc
    exact hpc
  have hv' : 0 < (V:ℝ) := by exact_mod_cast hv
  have hvε : (((V:ℝ)^4)^(ε/16))^4 * (V:ℝ)^4 = (V:ℝ)^(4+ε) := by
    rw [← Real.rpow_natCast_mul hv'.le,← Real.rpow_mul_natCast hv'.le,
      ← Real.rpow_natCast (V:ℝ) 4,← Real.rpow_add hv']
    congr 1
    push_cast
    ring
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr (budget_peak hv)
  push_cast at h₁
  refine h₁.trans ?_
  calc
    _ ≤ (multiplier:ℝ) * (C*(64*(V:ℝ)^4)^(ε/16))^4 * (V:ℝ)^4 := by gcongr
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 64) (by positivity : 0 ≤ (V:ℝ)^4),← hvε]
      ring

end GrossCrossings.Directional.FullEnergy
