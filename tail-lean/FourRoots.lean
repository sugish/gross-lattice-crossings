import Mathlib

/-!
# Four phases at a common zero height

The indices of m are 13, 17, 19, 23 in that order.
For fixed integer weights with m₁₃ nonzero, a zero of the four-scale
coefficient leaves at most four possible pairs of unit phases.
-/

noncomputable section

namespace FourRoots

open Polynomial
open scoped ComplexConjugate

def vanishes (m : Fin 4 → ℤ) (z w : ℂ) : Prop :=
  (Real.sqrt 3 : ℂ) * (m 0 : ℂ) * w + (m 1 : ℂ) +
    (Real.sqrt 5 : ℂ) * (m 2 : ℂ) * z + 5 * (m 3 : ℂ) * z^2 = 0

/-- The palindromic norm polynomial, using the two unit-circle relations. -/
private def pal (a b c d : ℂ) : ℂ[X] :=
  C (a*c) * X^0 + C (b*(a+c)) * X^1 +
    C (a^2 + b^2 + c^2 - d^2) * X^2 +
    C (b*(a+c)) * X^3 + C (a*c) * X^4

private theorem pal_ne {a b c d : ℂ}
    (ha : a^2 ≠ d^2) (hb : b^2 ≠ d^2) (hc : c^2 ≠ d^2) :
    pal a b c d ≠ 0 := by
  intro h
  have H (n : ℕ) := congrArg (fun p : ℂ[X] => p.coeff n) h
  have h0 := H 0
  have h1 := H 1
  have h2 := H 2
  simp only [pal, coeff_add, coeff_C_mul_X_pow, coeff_zero] at h0 h1 h2
  norm_num at h0 h1 h2
  grind

private theorem unequal {x : ℝ} (hx : 0 ≤ x) (hi : Irrational (Real.sqrt x))
    {n : ℤ} (hn : n ≠ 0) (k : ℤ) :
    (k : ℝ)^2 ≠ x * (n : ℝ)^2 := by
  intro h
  have hs : (k : ℝ)^2 = (Real.sqrt x * n)^2 := by
    rw [mul_pow, Real.sq_sqrt hx, h]
  have H := hi.mul_intCast hn
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hp|hm
  · exact H.ne_int k hp.symm
  · exact H.neg.ne_int k hm.symm

private def poly (m : Fin 4 → ℤ) : ℂ[X] :=
  pal (m 1) ((Real.sqrt 5 : ℂ) * m 2) (5 * m 3) ((Real.sqrt 3 : ℂ) * m 0)

unseal Nat.sqrt.iter in
private theorem poly_ne {m : Fin 4 → ℤ} (hm : m 0 ≠ 0) : poly m ≠ 0 := by
  have h3 := unequal (x:=3) (by norm_num) (by decide) hm
  have h15 := unequal (x:=15) (by norm_num) (by decide) hm (5 * m 2)
  have hA : (m 1 : ℝ)^2 ≠ (Real.sqrt 3 * m 0)^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    exact h3 _
  have hB : (Real.sqrt 5 * m 2)^2 ≠ (Real.sqrt 3 * m 0)^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), mul_pow,
        Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    intro e
    apply h15
    push_cast
    linear_combination 5 * e
  have hC : (5 * (m 3 : ℝ))^2 ≠ (Real.sqrt 3 * m 0)^2 := by
    rw [mul_pow (Real.sqrt 3), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    simpa only [Int.cast_mul, Int.cast_ofNat] using h3 (5 * m 3)
  unfold poly
  apply pal_ne
  · exact_mod_cast hA
  · exact_mod_cast hB
  · exact_mod_cast hC

/-- A finite superset of the possible phases z. -/
def candidates (m : Fin 4 → ℤ) : Finset ℂ := by
  classical
  exact (poly m).roots.toFinset

theorem card_candidates (m : Fin 4 → ℤ) : (candidates m).card ≤ 4 := by
  classical
  refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' (poly m)).trans ?_)
  unfold poly pal
  compute_degree

private theorem pal_eq_zero {a b c d z w : ℂ}
    (ha : conj a = a) (hb : conj b = b) (hc : conj c = c) (hd : conj d = d)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (h : d*w + a + b*z + c*z^2 = 0) :
    (pal a b c d).eval z = 0 := by
  have hzz : z * conj z = 1 := by rw [Complex.mul_conj', hz]; norm_num
  have hww : w * conj w = 1 := by rw [Complex.mul_conj', hw]; norm_num
  have hsum : a + b*z + c*z^2 = -d*w := by linear_combination h
  have hconj : a + b*conj z + c*(conj z)^2 = -d*conj w := by
    simpa only [map_add, map_mul, map_neg, map_pow, ha, hb, hc, hd] using congrArg conj hsum
  have hrev : c + b*z + a*z^2 = (-d*conj w)*z^2 := by
    rw [← hconj]
    calc
      _ = a*z^2 + b*(z*conj z)*z + c*(z*conj z)^2 := by rw [hzz]; ring
      _ = _ := by ring
  calc
    _ = (a + b*z + c*z^2)*(c + b*z + a*z^2) - d^2*z^2 := by simp [pal]; ring
    _ = d^2 * (w * conj w - 1) * z^2 := by rw [hsum, hrev]; ring
    _ = 0 := by rw [hww]; ring

theorem mem_candidates {m : Fin 4 → ℤ} (hm : m 0 ≠ 0) {z w : ℂ}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (h : vanishes m z w) :
    z ∈ candidates m := by
  classical
  rw [candidates, Multiset.mem_toFinset, Polynomial.mem_roots (poly_ne hm)]
  unfold IsRoot poly
  exact pal_eq_zero (by simp) (by simp) (by simp [map_ofNat]) (by simp) hz hw h

theorem unique_w {m : Fin 4 → ℤ} (hm : m 0 ≠ 0) {z w w' : ℂ}
    (h : vanishes m z w) (h' : vanishes m z w') : w = w' := by
  have hd : (Real.sqrt 3 : ℂ) * (m 0 : ℂ) ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)).ne')
      (by exact_mod_cast hm)
  apply mul_left_cancel₀ hd
  unfold vanishes at h h'
  linear_combination h - h'

end FourRoots
end

#print axioms FourRoots.card_candidates
#print axioms FourRoots.mem_candidates
#print axioms FourRoots.unique_w
