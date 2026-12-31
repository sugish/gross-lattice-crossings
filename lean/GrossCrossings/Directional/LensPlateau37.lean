import GrossCrossings.Directional.LensRepeat36
import GrossCrossings.Directional.LensDigits37

/-!
# Exact profiles on blocks with carry-free higher digits

Convolution at the right endpoint bounds the entire block from above.
The central binomial test at the midpoint supplies the same lower bound
for the second half, including the final index.
-/

namespace GrossCrossings.Directional.LensPlateau37

open LensSphere31 LensProfile31 LensData31

variable {p t j : ℕ} [NeZero p]

/-- Restrict both inputs to a smaller sphere by equivariant zero padding. -/
theorem restrict {n m k : ℕ} (hn : n ≤ m) (hd : Difference p m k) :
    Difference p n k := by
  obtain ⟨B, hB, hact⟩ := hd
  refine ⟨B ∘ Prod.map (pad hn) (pad hn),
    hB.comp ((continuous_pad hn).prodMap (continuous_pad hn)), ?_⟩
  intro a b x y
  simp only [Function.comp_apply, Prod.map_apply, pad_smul, hact]

/-- The upper estimate holds for every block, independently of its digits. -/
theorem upper (hp : p.Prime) (ho : Odd p) (hj : j < p) :
    T p (p * t + j) ≤ ((4 * (p * t) + (2 * p - 1) : ℕ) : ℕ∞) := by
  by_cases ht : t = 0
  · subst t
    simp only [mul_zero, zero_add]
    exact LensProfile31.upper hp ho (LensInterval33.frame hp ho) (by omega)
  have hpos : 0 < p * t := Nat.mul_pos hp.pos (Nat.pos_of_ne_zero ht)
  have hle : p * t + j + 1 ≤ p * (t + 1) := by
    rw [Nat.mul_succ]
    omega
  have hd := restrict hle (LensRepeat36.repeat_map (LensRectFrame36.prime hp ho) (t + 1))
  have heq : p * (2 * (t + 1) - 1) = 2 * (p * t) + p := by
    rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega, Nat.mul_succ, Nat.mul_left_comm p 2 t]
  rw [heq] at hd
  rw [show 4 * (p * t) + (2 * p - 1) = 2 * (2 * (p * t) + p) - 1 by omega]
  exact LensDiffPlan31.from_difference hp ho (by omega) hd

/-- The binomial tests up to the midpoint determine all p values. -/
theorem formula_of_digits (hp : p.Prime) (ho : Odd p)
    (h : ∀ j : ℕ, 2 * j < p → ¬p ∣ (2 * (p * t + j)).choose (p * t + j))
    (hj : j < p) :
    T p (p * t + j) = ((4 * (p * t) + min (4 * j + 1) (2 * p - 1) : ℕ) : ℕ∞) := by
  by_cases hlo : 2 * j < p
  · rw [min_eq_left (by omega), LensPowers32.exact_of_binomial hp ho (h j hlo),
      show 4 * (p * t + j) + 1 = 4 * (p * t) + (4 * j + 1) by omega]
  rw [min_eq_right (by omega)]
  refine le_antisymm (upper hp ho hj) ?_
  obtain ⟨s, hs⟩ := ho
  have hl := LensLower32.farber_grant hp (show Odd p from ⟨s, hs⟩)
    (p * t + j) (p * t + s) (by omega) (h s (by omega))
  rwa [show 4 * (p * t + s) + 1 = 4 * (p * t) + (2 * p - 1) by omega] at hl

/-- If adding t to itself in base p produces no carry, the entire block
starting at p * t has the initial profile shifted up by 4 * p * t. -/
theorem formula (hp : p.Prime) (ho : Odd p) (ht : ¬p ∣ (2 * t).choose t) (hj : j < p) :
    T p (p * t + j) = ((4 * (p * t) + min (4 * j + 1) (2 * p - 1) : ℕ) : ℕ∞) :=
  formula_of_digits hp ho (LensDigits37.block hp ht) hj

#print axioms formula_of_digits
#print axioms formula

end GrossCrossings.Directional.LensPlateau37
