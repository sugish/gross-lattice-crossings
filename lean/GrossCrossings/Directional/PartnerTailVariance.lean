import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positivity and variance for the large-divisor tail

This file proves the finite inequalities after (5) in §3 of
`short-partners-v21.md`. The input to the normalized version is
`∑ G + N c ≤ N L`, where c is the sum of the large circle means and
N is the grid size. Multiplying through by N also covers empty grids.
The signed summands may have values in any normed additive group.
-/

namespace GrossCrossings.Directional.PartnerTailVariance

open Finset

variable {ι κ τ : Type*} {s : Finset ι} {A C L V c : ℝ} {G F : ι → ℝ}

/-- On each individual grid point, a nonnegative summand has at most A
divisor labels. For the application, u is indexed by contributing pairs
(E,n), and an eligible label b divides both E and n. -/
theorem multiplicity (t : Finset κ) (r : Finset τ) (u : τ → ℝ)
    (P : κ → τ → Prop) [∀ b x, Decidable (P b x)]
    (hu : ∀ x ∈ r, 0 ≤ u x)
    (hm : ∀ x ∈ r, ((t.filter fun b => P b x).card : ℝ) ≤ A) :
    0 ≤ ∑ b ∈ t, ∑ x ∈ r.filter (P b), u x ∧
    (∑ b ∈ t, ∑ x ∈ r.filter (P b), u x) ≤ A * ∑ x ∈ r, u x := by
  constructor
  · exact sum_nonneg fun b _ => sum_nonneg fun x hx => hu x (mem_filter.mp hx).1
  simp_rw [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hm x hx) (hu x hx)

/-- The positive domination and the quadratic Cauchy estimate can be
combined before summing, by completing one square. -/
theorem pointwise {g f : ℝ} (hg : 0 ≤ g) (hd : g ≤ A*f) :
    g^2 ≤ 2*A*C*g + A^2*(f-C)^2 := by
  nlinarith only [mul_nonneg hg (sub_nonneg.mpr hd), sq_nonneg (g-A*(f-C))]

theorem variance (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hG : ∀ i ∈ s, 0 ≤ G i) (hdom : ∀ i ∈ s, G i ≤ A*F i)
    (hL : (∑ i ∈ s, G i) ≤ L) (hV : (∑ i ∈ s, (F i-C)^2) ≤ V) :
    (∑ i ∈ s, (G i)^2) ≤ 2*A*C*L + A^2*V := by
  calc
    _ ≤ ∑ i ∈ s, (2*A*C*G i + A^2*(F i-C)^2) :=
      sum_le_sum fun i hi => pointwise (hG i hi) (hdom i hi)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hL (by positivity))
        (mul_le_mul_of_nonneg_left hV (sq_nonneg _))

/-- Keeping the combined first moment in (5) saves a factor of two
in the comparison with the circle mean. -/
theorem shifted (hA : 0 ≤ A) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hG : ∀ i ∈ s, 0 ≤ G i) (hdom : ∀ i ∈ s, G i ≤ A*F i)
    (hL : (∑ i ∈ s, G i) + s.card*c ≤ s.card*L)
    (hV : (∑ i ∈ s, (F i-C)^2) ≤ s.card*V) :
    (∑ i ∈ s, (G i + c)^2) ≤ s.card*(2*A*C*L + A^2*V + L^2) := by
  have hL' : (∑ i ∈ s, G i) ≤ s.card*L :=
    (le_add_of_nonneg_right (by positivity)).trans hL
  have hv := variance hA hC hG hdom hL' hV
  calc
    _ = (∑ i ∈ s, (G i)^2) + 2*c*(∑ i ∈ s, G i) + s.card*c^2 := by
      rw [mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      nlinarith only [hv, mul_le_mul_of_nonneg_left hL hc,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) (sq_nonneg (L-c))]

section Signed

variable {E : Type*} [NormedAddCommGroup E] {t : Finset κ}
variable {Y : κ → ι → E} {Z : κ → E}

/-- The norm of a signed sum of grid values minus circle means is
controlled by two positive sums. Signs can be absorbed into Y and Z. -/
theorem signed (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hG : ∀ i ∈ s, (∑ b ∈ t, ‖Y b i‖) ≤ G i) (hc : (∑ b ∈ t, ‖Z b‖) ≤ c)
    (hdom : ∀ i ∈ s, G i ≤ A*F i)
    (hL : (∑ i ∈ s, G i) + s.card*c ≤ s.card*L)
    (hV : (∑ i ∈ s, (F i-C)^2) ≤ s.card*V) :
    (∑ i ∈ s, ‖∑ b ∈ t, (Y b i - Z b)‖^2) ≤ s.card*(2*A*C*L + A^2*V + L^2) := by
  have hc₀ := (sum_nonneg (s := t) fun b _ => norm_nonneg (Z b)).trans hc
  have hG₀ : ∀ i ∈ s, 0 ≤ G i :=
    fun i hi => (sum_nonneg fun _ _ => norm_nonneg _).trans (hG i hi)
  refine le_trans (sum_le_sum fun i hi => ?_) (shifted hA hC hc₀ hG₀ hdom hL hV)
  rw [sum_sub_distrib]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
    (add_le_add ((norm_sum_le _ _).trans (hG i hi)) ((norm_sum_le _ _).trans hc))) 2

/-- Add the small-divisor bound (4) to the signed tail on the same grid. -/
theorem combine {S T : ι → E} {U W : ℝ}
    (hS : (∑ i ∈ s, ‖S i‖^2) ≤ s.card*U)
    (hT : (∑ i ∈ s, ‖T i‖^2) ≤ s.card*W) :
    (∑ i ∈ s, ‖S i + T i‖^2) ≤ s.card*(2*(U+W)) := by
  calc
    _ ≤ ∑ i ∈ s, 2*(‖S i‖^2 + ‖T i‖^2) := by
      refine sum_le_sum fun i _ => ?_
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
      nlinarith only [sq_nonneg (‖S i‖-‖T i‖)]
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib]
      linarith only [hS, hT]

end Signed

section Divisors

variable {𝕜 : Type*} [NormedField 𝕜] {t : Finset κ}
variable {Y : κ → ι → 𝕜} {Z w : κ → 𝕜} {f : κ → ι → ℝ} {m : κ → ℝ}

/-- Plug in the large divisors and signed coefficients of norm at most
one. Both the scalar and complex coefficient versions are covered. -/
theorem divisor_tail (hA : 0 ≤ A) (hC : 0 ≤ C) (hw : ∀ b ∈ t, ‖w b‖ ≤ 1)
    (hy : ∀ i ∈ s, ∀ b ∈ t, ‖Y b i‖ ≤ f b i) (hz : ∀ b ∈ t, ‖Z b‖ ≤ m b)
    (hdom : ∀ i ∈ s, (∑ b ∈ t, f b i) ≤ A*F i)
    (hL : (∑ i ∈ s, ∑ b ∈ t, f b i) + s.card*(∑ b ∈ t, m b) ≤ s.card*L)
    (hV : (∑ i ∈ s, (F i-C)^2) ≤ s.card*V) :
    (∑ i ∈ s, ‖∑ b ∈ t, w b * (Y b i - Z b)‖^2) ≤
      s.card*(2*A*C*L + A^2*V + L^2) := by
  have hmul (b : κ) (hb : b ∈ t) (z : 𝕜) : ‖w b*z‖ ≤ ‖z‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw _ hb)
  simp_rw [mul_sub]
  refine signed (Y := fun b i => w b * Y b i) (Z := fun b => w b * Z b)
    hA hC ?_ ?_ hdom hL hV
  · exact fun i hi => sum_le_sum fun b hb => (hmul b hb _).trans (hy i hi b hb)
  exact sum_le_sum fun b hb => (hmul b hb _).trans (hz b hb)

/-- The choice P² B/X = δT with S = δT and d = B/X. Here A ≥ 1
absorbs the fixed constants and subpower losses in the input bounds. -/
theorem balanced_cost {P d S : ℝ} (hA : 1 ≤ A) (hP : 1 ≤ P) (hd : 0 ≤ d)
    (hS : P^2*d = S) :
    2 * (A*S*(1+P*d) + (2*A*(A*S)*(A*S/P) + A^2*(A*S*(1+d)) + (A*S/P)^2))
    ≤ A^3 * (4*S + 10*(S^2/P)) := by
  have hA₀ := zero_le_one.trans hA
  have hP₀ := zero_lt_one.trans_le hP
  have hS₀ : 0 ≤ S := hS ▸ mul_nonneg (sq_nonneg P) hd
  have hA₂ : A^2 ≤ A^3 := by
    simpa only [pow_succ] using (le_mul_of_one_le_right (sq_nonneg A) hA)
  have hA₁ : A ≤ A^3 :=
    (show A ≤ A^2 by rw [sq]; exact le_mul_of_one_le_right hA₀ hA).trans hA₂
  have hSP : S*(1+P*d) = S + S^2/P := by
    rw [mul_add, mul_one]
    congr 1
    rw [eq_div_iff hP₀.ne']
    calc
      _ = S*(P^2*d) := by ring
      _ = _ := by rw [hS, sq]
  have hu : A*S*(1+P*d) ≤ A^3*(S+S^2/P) := by
    rw [mul_assoc, hSP]
    exact mul_le_mul_of_nonneg_right hA₁ (by positivity)
  have hv : A^2*(A*S*(1+d)) ≤ A^3*(S+S^2/P) := by
    rw [← hSP, pow_succ A 2]
    have hdp : d ≤ P*d := le_mul_of_one_le_left hd hP
    calc
      _ = A^2*A*(S*(1+d)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl hdp) hS₀) (by positivity)
  have hw : (A*S/P)^2 ≤ A^3*(S^2/P) := by
    rw [div_pow, mul_pow, mul_div_assoc]
    have hPP : P ≤ P^2 := by rw [sq]; exact le_mul_of_one_le_right hP₀.le hP
    exact mul_le_mul hA₂ (div_le_div_of_nonneg_left (sq_nonneg S) hP₀ hPP)
      (by positivity) (by positivity)
  have hl : 2*A*(A*S)*(A*S/P) = 2*A^3*(S^2/P) := by ring
  linarith only [hu, hv, hw, hl]

/-- The complete finite estimate with the input bounds (3), (4) and
(5). The map U gives the small-divisor part. The large-divisor
coefficients have norm at most one. -/
theorem balanced {P d S : ℝ} {U : ι → 𝕜}
    (hA : 1 ≤ A) (hP : 1 ≤ P) (hd : 0 ≤ d) (hS : P^2*d = S)
    (hw : ∀ b ∈ t, ‖w b‖ ≤ 1)
    (hy : ∀ i ∈ s, ∀ b ∈ t, ‖Y b i‖ ≤ f b i) (hz : ∀ b ∈ t, ‖Z b‖ ≤ m b)
    (hdom : ∀ i ∈ s, (∑ b ∈ t, f b i) ≤ A*F i)
    (hL : (∑ i ∈ s, ∑ b ∈ t, f b i) + s.card*(∑ b ∈ t, m b) ≤ s.card*(A*S/P))
    (hC : 0 ≤ C) (hC' : C ≤ A*S)
    (hV : (∑ i ∈ s, (F i-C)^2) ≤ s.card*(A*S*(1+d)))
    (hU : (∑ i ∈ s, ‖U i‖^2) ≤ s.card*(A*S*(1+P*d))) :
    (∑ i ∈ s, ‖U i + ∑ b ∈ t, w b * (Y b i - Z b)‖^2) ≤
      s.card * (A^3 * (4*S + 10*(S^2/P))) := by
  have hA₀ := zero_le_one.trans hA
  have ht := divisor_tail hA₀ hC hw hy hz hdom hL hV
  refine (combine hU ht).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine le_trans ?_ (balanced_cost hA hP hd hS)
  have hP₀ := zero_lt_one.trans_le hP
  have hL₀ := div_nonneg (hC.trans hC') hP₀.le
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC' (by positivity)) hL₀)
    le_rfl) le_rfl)) (by norm_num)

end Divisors

/-- Convert the balanced estimate to the relative root mean square
in §3. Here Q = S/(B/X), and P = √Q. -/
theorem relative_rms {N M S Q : ℝ} (hA : 0 ≤ A) (hN : 0 < N) (hS : 0 < S) (hQ : 0 < Q)
    (hM : M ≤ N * (A^3 * (4*S + 10*(S^2/Real.sqrt Q)))) :
    Real.sqrt (M/N) / S ≤ Real.sqrt (10*A^3) *
      (S ^ (-(1/2) : ℝ) + Q ^ (-(1/4) : ℝ)) := by
  have hs : (S ^ (-(1/2) : ℝ))^2 = S⁻¹ := by
    rw [← Real.rpow_mul_natCast hS.le, show -(1/2 : ℝ)*(↑(2:ℕ)) = -1 by norm_num,
      Real.rpow_neg_one]
  have hq : (Q ^ (-(1/4) : ℝ))^2 = (Real.sqrt Q)⁻¹ := by
    rw [← Real.rpow_mul_natCast hQ.le, show -(1/4 : ℝ)*(↑(2:ℕ)) = -(1/2) by norm_num,
      Real.rpow_neg hQ.le, ← Real.sqrt_eq_rpow]
  have hsq : S⁻¹ + (Real.sqrt Q)⁻¹ ≤ (S ^ (-(1/2) : ℝ) + Q ^ (-(1/4) : ℝ))^2 := by
    rw [← hs, ← hq]
    nlinarith only [mul_nonneg (Real.rpow_nonneg hS.le (-(1/2)))
      (Real.rpow_nonneg hQ.le (-(1/4)))]
  have ht : 4*S + 10*(S^2/Real.sqrt Q) ≤
      10*S^2*(S ^ (-(1/2) : ℝ) + Q ^ (-(1/4) : ℝ))^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsq (by positivity))
    have he : S^2*S⁻¹ = S := by rw [sq, mul_assoc, mul_inv_cancel₀ hS.ne', mul_one]
    rw [div_eq_mul_inv]
    linarith only [he, hS]
  rw [div_le_iff₀ hS, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), div_le_iff₀ hN]
  refine hM.trans ?_
  rw [mul_comm _ N]
  refine mul_le_mul_of_nonneg_left ?_ hN.le
  exact (mul_le_mul_of_nonneg_left ht (pow_nonneg hA 3)).trans (le_of_eq (by ring))

end GrossCrossings.Directional.PartnerTailVariance
