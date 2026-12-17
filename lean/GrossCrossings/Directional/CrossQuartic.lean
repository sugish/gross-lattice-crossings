import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The irreducible quartic behind the one-dimensional row sieve. -/

namespace GrossCrossings.Directional.CrossQuartic

open Polynomial

noncomputable section

def F : ℤ[X] := (X ^ 2 + C 13) ^ 2 - C 6760

theorem change_variable (x : ℤ) :
    F.eval (13*x) = 13^3 * (13*x^4 + 2*x^2 - 3) := by
  simp only [F, eval_sub, eval_pow, eval_add, eval_X, eval_C]
  ring

private theorem gap (a : ℤ) : a^2 ≠ 6760 := by
  intro e
  by_cases h : a ≤ -83
  · nlinarith
  by_cases h' : 83 ≤ a
  · nlinarith
  have ha : -82 ≤ a := by omega
  have hb : a ≤ 82 := by omega
  nlinarith [mul_nonneg (by linarith : 0 ≤ 82 + a) (by linarith : 0 ≤ 82 - a)]

private theorem quadratic {f : ℤ[X]} (hf : f.Monic) (hd : f.natDegree = 2) (x : ℤ) :
    f.eval x = x^2 + f.coeff 1 * x + f.coeff 0 := by
  have h := f.as_sum_range_C_mul_X_pow
  have h2 := hf.coeff_natDegree
  rw [hd] at h h2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h2] at h
  conv => lhs; rw [h]
  simp
  ring

theorem quartic_irreducible : Irreducible F := by
  have hd : ((X ^ 2 + C (13 : ℤ)) ^ 2).natDegree = 4 := by
    rw [natDegree_pow, natDegree_X_pow_add_C]
  have hl : (C (6760 : ℤ)).degree < ((X^2 + C (13 : ℤ))^2).degree := by
    rw [degree_eq_natDegree (show ((X ^ 2 + C (13 : ℤ)) ^ 2) ≠ 0 from
      ((monic_X_pow_add_C (13 : ℤ) (by decide : 2 ≠ (0:ℕ))).pow 2).ne_zero), hd]
    exact lt_of_le_of_lt degree_C_le (by norm_num)
  have hm : F.Monic :=
    ((monic_X_pow_add_C (13 : ℤ) (by decide : 2 ≠ (0:ℕ))).pow 2).sub_of_left hl
  have hn : F.natDegree = 4 := by
    unfold F
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [hd, natDegree_C]; decide), hd]
  refine hm.irreducible_iff_natDegree'.mpr ⟨?_, ?_⟩
  · intro he
    rw [he, natDegree_one] at hn
    contradiction
  intro f g hf hg he hg'
  rw [hn, Finset.mem_Ioc] at hg'
  have hs := hf.natDegree_mul hg
  rw [he, hn] at hs
  have ev (x : ℤ) : f.eval x * g.eval x = (x^2 + 13)^2 - 6760 := by
    rw [← eval_mul, he]
    simp [F]
  rcases (show g.natDegree = 1 ∨ g.natDegree = 2 by omega) with h|h
  · have hz : g.eval (-g.coeff 0) = 0 := by
      conv => lhs; rhs; rw [hg.eq_X_add_C h]
      simp
    have e := ev (-g.coeff 0)
    rw [hz] at e
    exact gap ((-g.coeff 0)^2 + 13) (by linarith)
  have hf2 : f.natDegree = 2 := by omega
  simp_rw [quadratic hf hf2, quadratic hg h] at ev
  have e0 := ev 0
  have e1 := ev 1
  have em := ev (-1)
  have e2 := ev 2
  have h1 : g.coeff 1 = -f.coeff 1 := by linarith
  rw [h1] at e1 em e2
  have hz : f.coeff 1 * (g.coeff 0 - f.coeff 0) = 0 := by linarith
  rcases mul_eq_zero.mp hz with hz|hz
  · rw [hz] at e1
    have hsum : f.coeff 0 + g.coeff 0 = 26 := by linarith
    exact gap (f.coeff 0 - 13) (by nlinarith [congrArg (fun t => f.coeff 0 * t) hsum])
  · rw [sub_eq_zero.mp hz] at e0
    nlinarith [sq_nonneg (f.coeff 0)]

/-- Exponents with U = P^a, R = P^(1/8), sieve level R^θ and cutoff R^κ. -/
theorem threshold {a κ θ : ℝ} (hκ : 0 < κ) (hs : 2 * κ < θ) (hb : θ < 1/2)
    (ha : a < 0.3746875 + κ / 8) :
    2 < θ / κ ∧ a + 0.1249375 - 0.499625 - κ/8 < 0 ∧ a < 0.4059375 :=
  ⟨(lt_div_iff₀ hκ).mpr hs, by linarith, by linarith⟩

theorem example_margin {a : ℝ} (ha : a ≤ 0.404) :
    a + 0.1249375 - 0.499625 - 0.24/8 ≤ -0.0006875 := by linarith

end
end GrossCrossings.Directional.CrossQuartic
