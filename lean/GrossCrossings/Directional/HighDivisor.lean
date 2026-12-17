import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One quadratic difference and grouping the product of the mode and shift

Frequencies are measured in radians. The argument permits a different
interval and a different linear phase for every mode. The final finite
bound uses a majorant for linear sums as input.
-/

open Finset ComplexConjugate

namespace GrossCrossings.Directional.HighDivisor
noncomputable section

/-- Each factorization of w in the box contributes a different positive
divisor of w. Neither A nor J needs to be nonzero. -/
theorem divisor_sum (A J : ℕ) (B : ℕ → ℝ) (hB : ∀ w, 0 ≤ B w) :
    (∑ a ∈ Icc 1 A, ∑ h ∈ Icc 1 J, B (a * h)) ≤
      ∑ w ∈ Icc 1 (A * J), (w.divisors.card : ℝ) * B w := by
  let S := Icc 1 A ×ˢ Icc 1 J
  let f : ℕ × ℕ → ℕ := fun p => p.1 * p.2
  have hs : ∀ p ∈ S, f p ∈ Icc 1 (A * J) := by
    intro p hp
    obtain ⟨ha, hh⟩ := mem_product.mp hp
    exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp ha).1 (mem_Icc.mp hh).1,
      Nat.mul_le_mul (mem_Icc.mp ha).2 (mem_Icc.mp hh).2⟩
  rw [← sum_product', ← sum_fiberwise_of_maps_to' hs B]
  apply sum_le_sum
  intro w hw
  have hc : (S.filter (fun p => f p = w)).card ≤ w.divisors.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact Nat.mem_divisors.mpr ⟨⟨p.2, (mem_filter.mp hp).2.symm⟩,
        (show 0 < w from (mem_Icc.mp hw).1).ne'⟩
    · intro p hp q hq he
      have h₁ : p.1 * p.2 = w := (mem_filter.mp hp).2
      have h₂ : q.1 * q.2 = w := (mem_filter.mp hq).2
      have ha : 0 < p.1 := (mem_Icc.mp (mem_product.mp (mem_filter.mp hp).1).1).1
      change p.1 = q.1 at he
      rw [← he] at h₂
      exact Prod.ext he (Nat.eq_of_mul_eq_mul_left ha (h₁.trans h₂.symm))
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hB w)

def wave (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

theorem wave_norm (x : ℝ) : ‖wave x‖ = 1 := by
  simp [wave, Complex.norm_exp]

theorem first_difference (a h z : ℕ) (c α : ℝ) :
    wave (a * c * ((z : ℝ) + h) ^ 2 + α * (z + h)) *
      conj (wave (a * c * (z : ℝ) ^ 2 + α * z)) =
    wave (a * c * (h : ℝ) ^ 2 + α * h) * wave (2 * c * ((a * h : ℕ) : ℝ) * z) := by
  unfold wave
  rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private theorem split_sum (S : Finset ℕ) (f : ℕ → ℂ)
    (hf : ∀ z, ‖f z‖ = 1) :
    ‖∑ z ∈ S, f z‖ ^ 2 = (S.card : ℝ) +
      2 * ∑ z ∈ S, ∑ w ∈ S with z < w, (f w * conj (f z)).re := by
  let G (z w : ℕ) := (f w * conj (f z)).re
  let F (z w : ℕ) := if z < w then G z w else 0
  have h (z w : ℕ) : G z w = (if z = w then 1 else 0) + F z w + F w z := by
    rcases lt_trichotomy z w with h | h | h
    · simp [F, h, h.ne, not_lt.mpr h.le]
    · subst w
      have hz : G z z = 1 := by
        unfold G
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, hf, one_pow]
      simp [F, hz]
    · simp [F, G, h, h.ne', not_lt.mpr h.le, Complex.mul_re]
      ring
  have hd : (∑ z ∈ S, ∑ w ∈ S, if z = w then (1 : ℝ) else 0) = (S.card : ℝ) := by
    simp
  have hx : ‖∑ z ∈ S, f z‖ ^ 2 = ∑ z ∈ S, ∑ w ∈ S, G z w := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
      ← Complex.mul_conj, map_sum, sum_mul_sum, Complex.re_sum]
    rw [sum_comm (s := S) (t := S) (f := G)]
    simp [G, Complex.re_sum]
  rw [hx]
  simp only [h, sum_add_distrib, hd]
  rw [sum_comm (s := S) (t := S) (f := fun z w => F w z)]
  simp only [F, G, sum_filter]
  ring

private theorem collect_shifts (S : Finset ℕ) (J : ℕ)
    (hS : ∀ z ∈ S, ∀ w ∈ S, w ≤ z + J) (G : ℕ → ℕ → ℝ) :
    (∑ z ∈ S, ∑ w ∈ S with z < w, G z w) =
      ∑ h ∈ Icc 1 J, ∑ z ∈ S with z + h ∈ S, G z (z + h) := by
  simp only [sum_filter]
  rw [sum_comm (s := Icc 1 J)]
  apply sum_congr rfl
  intro z hz
  rw [← sum_filter, ← sum_filter]
  refine sum_bij' (fun w _ => w - z) (fun h _ => z + h) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    obtain ⟨hw, hzw⟩ := mem_filter.mp hw
    have hb := hS z hz w hw
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by rwa [Nat.add_sub_of_le hzw.le]⟩
  · intro h hh
    obtain ⟨hh, hz'⟩ := mem_filter.mp hh
    exact mem_filter.mpr ⟨hz', Nat.lt_add_of_pos_right (mem_Icc.mp hh).1⟩
  · intro w hw
    exact Nat.add_sub_of_le (mem_filter.mp hw).2.le
  · intro h _
    omega
  · intro w hw
    rw [Nat.add_sub_of_le (mem_filter.mp hw).2.le]

def quadratic (a : ℕ) (c α : ℝ) (z : ℕ) : ℂ :=
  wave (a * c * (z : ℝ)^2 + α * z)

/-- The exact differenced sum, retaining both endpoint conventions
and the diagonal for an arbitrary finite set of diameter at most J. -/
theorem differencing (a J : ℕ) (c α : ℝ) (S : Finset ℕ)
    (hs : ∀ z ∈ S, ∀ w ∈ S, w ≤ z + J) :
    ‖∑ z ∈ S, quadratic a c α z‖ ^ 2 = (S.card : ℝ) +
      2 * ∑ h ∈ Icc 1 J, (wave (a * c * (h : ℝ)^2 + α * h) *
        (∑ z ∈ S with z + h ∈ S, wave (2 * c * ((a * h : ℕ) : ℝ) * z))).re := by
  rw [split_sum S (quadratic a c α) (fun _ => wave_norm _)]
  rw [collect_shifts S J hs (fun z w => (quadratic a c α w * conj (quadratic a c α z)).re)]
  simp only [quadratic, Nat.cast_add, first_difference, mul_sum, Complex.re_sum]

/-- The linear majorant B(w) depends on the product alone. The support
and linear phase still vary freely with the mode. -/
theorem mean_square (A J : ℕ) (c : ℝ) (α : ℕ → ℝ) (S : ℕ → Finset ℕ)
    (hs : ∀ a ∈ Icc 1 A, ∀ z ∈ S a, ∀ w ∈ S a, w ≤ z + J)
    (B : ℕ → ℝ) (hB : ∀ w, 0 ≤ B w)
    (hb : ∀ a ∈ Icc 1 A, ∀ h ∈ Icc 1 J,
      ‖∑ z ∈ S a with z + h ∈ S a, wave (2 * c * ((a * h : ℕ) : ℝ) * z)‖ ≤ B (a*h)) :
    ∑ a ∈ Icc 1 A, ‖∑ z ∈ S a, quadratic a c (α a) z‖ ^ 2 ≤
      (∑ a ∈ Icc 1 A, ((S a).card : ℝ)) +
      2 * ∑ w ∈ Icc 1 (A * J), (w.divisors.card : ℝ) * B w := by
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left
    (divisor_sum A J B hB) (by norm_num : (0 : ℝ) ≤ 2)) _)
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum (fun a ha => ?_)
  rw [differencing a J c (α a) (S a) (hs a ha)]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro h hh
  apply (Complex.re_le_norm _).trans
  rw [norm_mul, wave_norm, one_mul]
  exact hb a ha h hh

/-- Dividing the row polynomial by g is an exact identity, including
the case where g and the remaining modulus share prime factors. -/
theorem reduce_row {g q q' b c : ℤ} (z l : ℤ)
    (hq : q = g * q') (hb : b ^ 2 = g * c) :
    3 * q ^ 2 + 4 * q * (b * z - l) - 4 * (b * z) ^ 2 =
      g * (3 * q * q' + 4 * q' * (b * z - l) - 4 * c * z ^ 2) := by
  rw [mul_pow, hb, hq]
  ring

theorem residue {g q q' b c f v : ℤ} (z l : ℤ) (hg : g ≠ 0)
    (hq : q = g * q') (hb : b ^ 2 = g * c) (hv : f ∣ 4 * q' * v - 1) :
    g * f ∣ 3 * q ^ 2 + 4 * q * (b * z - l) - 4 * (b * z) ^ 2 ↔
    f ∣ l - (3 * q * (q' * v) + b * z - c * (4 * v) * z ^ 2) := by
  rw [reduce_row z l hq hb, mul_dvd_mul_iff_left hg]
  let A := 3 * q * q' + 4 * q' * (b * z - l) - 4 * c * z ^ 2
  let B := l - (3 * q * (q' * v) + b * z - c * (4 * v) * z ^ 2)
  change f ∣ A ↔ f ∣ B
  constructor
  · intro ha
    rw [show B = (4 * q' * v - 1) * (b * z - l) - v * A by unfold B A; ring]
    exact dvd_sub (dvd_mul_of_dvd_left hv _) (dvd_mul_of_dvd_right ha _)
  · intro hb'
    rw [show A = -(4 * q' * v - 1) * (3 * q * q' - 4 * c * z ^ 2) -
        4 * q' * B by unfold A B; ring]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_neg.mpr hv) _) (dvd_mul_of_dvd_right hb' _)

/-- Multiplication by k permutes the residues. The quotient index
keeps the incomplete period, and F = 1 is allowed. -/
theorem period_sum {F k : ℕ} (hf : 0 < F) (hk : F.Coprime k)
    (W : ℕ) (B : ℕ → ℝ) (hB : ∀ w, 0 ≤ B w) :
    (∑ w ∈ Icc 1 W, B (k * w % F)) ≤
      ((W / F : ℕ) + 1 : ℝ) * ∑ z ∈ range F, B z := by
  let code (w : ℕ) := (w / F, k * w % F)
  have hinj : Set.InjOn code (Icc 1 W : Finset ℕ) := by
    intro i _ j _ he
    have hdiv : i / F = j / F := congrArg Prod.fst he
    have hm : k * i ≡ k * j [MOD F] := congrArg Prod.snd he
    have hmod : i % F = j % F := Nat.ModEq.cancel_left_of_coprime hk hm
    have h := Nat.mod_add_div i F
    rw [hdiv, hmod, Nat.mod_add_div] at h
    exact h.symm
  have hsub : (Icc 1 W).image code ⊆ range (W / F + 1) ×ˢ range F := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_Icc.mp hi).2)), mem_range.mpr (Nat.mod_lt _ hf)⟩
  calc
    _ = ∑ p ∈ (Icc 1 W).image code, B p.2 := by rw [sum_image hinj]
    _ ≤ ∑ p ∈ range (W / F + 1) ×ˢ range F, B p.2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hB _)
    _ = _ := by rw [sum_product]; simp [nsmul_eq_mul]

/-- Finite version of the second-moment reduction before bounding
the divisor function and the sum of a full period. -/
theorem period_mean_square (A J : ℕ) (c : ℝ) (α : ℕ → ℝ) (S : ℕ → Finset ℕ)
    (hs : ∀ a ∈ Icc 1 A, ∀ z ∈ S a, ∀ w ∈ S a, w ≤ z + J)
    {F k : ℕ} (hf : 0 < F) (hk : F.Coprime k) (B : ℕ → ℝ) (hB : ∀ w, 0 ≤ B w)
    (hb : ∀ a ∈ Icc 1 A, ∀ h ∈ Icc 1 J,
      ‖∑ z ∈ S a with z + h ∈ S a, wave (2 * c * ((a * h : ℕ) : ℝ) * z)‖ ≤ B (k*(a*h)%F))
    {T : ℝ} (ht : 0 ≤ T) (htau : ∀ w ∈ Icc 1 (A * J), (w.divisors.card : ℝ) ≤ T) :
    ∑ a ∈ Icc 1 A, ‖∑ z ∈ S a, quadratic a c (α a) z‖ ^ 2 ≤
      (∑ a ∈ Icc 1 A, ((S a).card : ℝ)) +
      2 * (T * ((((A * J) / F : ℕ) + 1 : ℝ) * ∑ z ∈ range F, B z)) := by
  apply le_trans (mean_square A J c α S hs (fun w => B (k*w%F)) (fun _ => hB _) hb)
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left (period_sum hf hk (A * J) B hB) ht)
  rw [mul_sum]
  exact sum_le_sum (fun w hw => mul_le_mul_of_nonneg_right (htau w hw) (hB _))

end
end GrossCrossings.Directional.HighDivisor
