import GrossCrossings.Directional.LensApprox46
import GrossCrossings.Directional.LensFraction46

/-! # The valuation of the actual alternating sum

We work in the rationals with an explicit zero case because mathlib gives
valuation zero to zero. All congruences below have integral precision.
-/

namespace GrossCrossings.Directional.LensCombine46
open Finset LensData46 LensApprox46 LensFraction46

variable {p A L i r n : ℕ}

private def high (p n : ℕ) (x : ℚ) : Prop :=
  x = 0 ∨ (n : ℤ) < padicValRat p x

section
variable [Fact p.Prime] {x y : ℚ}

private theorem high_add (hx : high p n x) (hy : high p n y) : high p n (x+y) := by
  rcases hx with h | h
  · rwa [h, zero_add]
  rcases hy with h' | h'
  · rw [h', add_zero]; exact Or.inr h
  by_cases hz : x+y = 0
  · exact Or.inl hz
  exact Or.inr ((lt_min h h').trans_le (padicValRat.min_le_padicValRat_add hz))

private theorem high_mul (hx : high p n x) (z : ℤ) : high p n (↑z*x) := by
  by_cases hz : (z : ℚ) = 0
  · exact Or.inl (by rw [hz, zero_mul])
  rcases hx with h|h
  · exact Or.inl (by rw [h, mul_zero])
  have hne : x ≠ 0 := by
    intro he
    rw [he, padicValRat.zero] at h
    omega
  right
  rw [padicValRat.mul hz hne, padicValRat.of_int]
  omega

private theorem high_sum (s : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ j ∈ s, high p n (f j)) :
    high p n (∑ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => exact Or.inl (sum_empty)
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact high_add (hf a (mem_insert_self ..))
      (ih fun j hj => hf j (mem_insert_of_mem hj))

private theorem high_iff (hx : high p A (x+y)) (hn : n ≤ A) :
    high p n x ↔ high p n y := by
  have hz : high p n (x+y) := hx.imp_right fun h => by omega
  have neg {a : ℚ} (ha : high p n a) : high p n (-a) := by
    simpa using high_mul ha (-1)
  constructor
  · intro h
    simpa [add_assoc] using high_add (neg h) hz
  · intro h
    simpa using high_add hz (neg h)

private theorem high_dvd (c : ℤ) : high p n (↑c) ↔ (p : ℤ)^(n+1) ∣ c := by
  rw [high, padicValRat.of_int, padicValInt_dvd_iff, Int.cast_eq_zero]
  omega

private theorem high_term (hA : 2*L+1 ≤ A) (hr : 0 < r) (hr' : r < p^(L+1)) :
    high p A ((B (p^A) r : ℚ) + (↑(p^A * U (p^A) : ℕ) : ℚ) / r) := by
  have hp : p.Prime := Fact.out
  have he := LensApprox46.approx hp hA hr hr'
  have hvr : padicValNat p r < L+1 := by
    apply lt_of_not_ge
    intro hv
    exact hr'.not_ge (Nat.le_of_dvd hr ((padicValNat_dvd_iff_le hr.ne').mpr hv))
  have hrq : (↑r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  rw [← show (↑(r * B (p^A) r + p^A * U (p^A) : ℕ) : ℚ) / ↑r =
    (B (p^A) r : ℚ) + (↑(p^A * U (p^A) : ℕ) : ℚ) / r by
      rw [Nat.cast_add, Nat.cast_mul, add_div, mul_div_cancel_left₀ _ hrq]]
  rcases (padicValNat_dvd_iff ..).mp he with h|h
  · exact Or.inl (by rw [h, Nat.cast_zero, zero_div])
  right
  have hs : r * B (p^A) r + p^A * U (p^A) ≠ 0 := by
    intro hz
    rw [hz, padicValNat_zero_right] at h
    omega
  rw [padicValRat.div (Nat.cast_ne_zero.mpr hs) hrq, padicValRat.of_nat, padicValRat.of_nat]
  omega

end

theorem t_bound (hp : p.Prime) (i : ℕ) : (p-1)*t p i ≤ i := by
  have h := hp.two_le
  exact (Nat.le_div_iff_mul_le (by omega : 0 < p-1)).mp
    (show t p i ≤ i/(p-1) from (Nat.sub_le _ _).trans (Nat.sub_le _ _)) |>.trans' (Nat.mul_comm _ _).le

private theorem common (hp : p.Prime) (hA : 2*L+1 ≤ A) (hi : i+1 < p^(L+1)) :
    high p A ((C p A i : ℚ) + (↑(p^A * U (p^A) : ℕ) : ℚ) *
      frac (i+1-(p-1)*t p i) (p-1) (t p i)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  unfold C frac
  rw [Int.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply high_sum
  intro j hj
  have ht := t_bound hp i
  have hj' : (p-1)*j ≤ (p-1)*t p i := Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (mem_range.mp hj))
  have hr : 0 < R p i j := by unfold R; omega
  have hr' : R p i j < p^(L+1) := by unfold R; omega
  have h := high_mul (high_term hA hr hr') ((-1 : ℤ)^j * ((t p i).choose j : ℤ))
  unfold R at *
  push_cast at h ⊢
  convert h using 1
  ring

/-- The exponent in the divisibility test can be at most A+1.
This suffices even when the two ends of the presentation are both used. -/
theorem criterion (hp : p.Prime) (hA : 2*L+1 ≤ A) (hi : i+1 < p^(L+1))
    (hn : n ≤ A) (hv : padicValNat p (t p i).factorial ≤ V p i) :
    (¬ (p : ℤ)^(n+1) ∣ C p A i) ↔ A ≤ n + E p i := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  have hr : 0 < i+1-(p-1)*t p i := by have := t_bound hp i; omega
  have hw : ¬ p ∣ p-1 := fun h => (Nat.le_of_dvd (by omega) h).not_gt (by omega)
  have hu := LensApprox46.unit (p := p) (A := A) hp (by omega)
  have hu' : U (p^A) ≠ 0 := fun h => hu (by rw [h]; exact dvd_zero p)
  have hnz : (↑(p^A * U (p^A) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hu')
  have hf := frac_ne hr (by omega : 0 < p-1) (t p i)
  rw [← high_dvd, high_iff (common hp hA hi) hn, high, or_iff_right (mul_ne_zero hnz hf),
      padicValRat.mul hnz hf, padicValRat.of_nat, padicValNat.mul (pow_ne_zero _ hp.ne_zero) hu',
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hu, valuation hr hw]
  unfold E V R
  unfold V R at hv
  omega

#print axioms criterion
end GrossCrossings.Directional.LensCombine46
