import GrossCrossings.Directional.LensPlateau37
import GrossCrossings.Directional.LensDigits37
import Mathlib.Data.Set.Finite.Lattice

/-! Recurring plateaux followed immediately by a finite jump of size 2p+2. -/

namespace GrossCrossings.Directional.LensExact37

open LensProfile31

variable {p : ℕ} [NeZero p]

omit [NeZero p] in
private theorem three_le (hp : p.Prime) (ho : Odd p) : 3 ≤ p := by
  have := hp.two_le
  obtain ⟨r, hr⟩ := ho
  omega

/-- The last two indices of any admissible block have the same finite value. -/
theorem last_two (hp : p.Prime) (ho : Odd p) {t : ℕ} (ht : ¬p ∣ (2*t).choose t) :
    T p (p*t+(p-2)) = T p (p*t+(p-1)) ∧
    T p (p*t+(p-1)) = ((4*(p*t)+(2*p-1) : ℕ) : ℕ∞) := by
  have h3 := three_le hp ho
  rw [LensPlateau37.formula hp ho ht (by omega : p-2 < p),
    LensPlateau37.formula hp ho ht (by omega : p-1 < p),
    min_eq_right (by omega : 2*p-1 ≤ 4*(p-2)+1),
    min_eq_right (by omega : 2*p-1 ≤ 4*(p-1)+1)]
  exact ⟨rfl, rfl⟩

/-- At the start of an admissible block the full value is attained. -/
theorem first (hp : p.Prime) (ho : Odd p) {t : ℕ} (ht : ¬p ∣ (2*t).choose t) :
    T p (p*t) = ((4*(p*t)+1 : ℕ) : ℕ∞) := by
  have h3 := three_le hp ho
  have h := LensPlateau37.formula hp ho ht hp.pos
  rw [Nat.add_zero, min_eq_left (by omega : 4*0+1 ≤ 2*p-1)] at h
  exact h

/-- Two consecutive admissible blocks give an exact jump at their boundary. -/
theorem jump_of_adjacent (hp : p.Prime) (ho : Odd p) {t : ℕ}
    (ht : ¬p ∣ (2*t).choose t) (ht' : ¬p ∣ (2*(t+1)).choose (t+1)) :
    T p (p*(t+1)-1) + ((2*p+2 : ℕ) : ℕ∞) = T p (p*(t+1)) := by
  have h3 := three_le hp ho
  have hm : p*(t+1) = p*t+p := by rw [Nat.mul_add, Nat.mul_one]
  rw [show p*(t+1)-1 = p*t+(p-1) by omega, (last_two hp ho ht).2,
    first hp ho ht', ← Nat.cast_add,
    show 4*(p*t)+(2*p-1)+(2*p+2) = 4*(p*(t+1))+1 by omega]

/-- Each power supplies a block ending in a plateau. -/
theorem plateau (hp : p.Prime) (ho : Odd p) (a : ℕ) :
    T p (p*p^a+(p-2)) = T p (p*p^a+(p-1)) :=
  (last_two hp ho (LensPrime31.not_dvd_choose_pow hp (three_le hp ho) a)).1

/-- For positive a the two unit digits of p^a+1 occupy different positions. -/
theorem jump (hp : p.Prime) (ho : Odd p) {a : ℕ} (ha : 1 ≤ a) :
    T p (p*(p^a+1)-1) + ((2*p+2 : ℕ) : ℕ∞) = T p (p*(p^a+1)) :=
  jump_of_adjacent hp ho (LensPrime31.not_dvd_choose_pow hp (three_le hp ho) a)
    (LensDigits37.pow_add_one hp ho ha)

/-- The plateau and the jump occur together arbitrarily far out. The last
equality rules out the degenerate equality of two infinite values. -/
theorem recurring (hp : p.Prime) (ho : Odd p) (N : ℕ) :
    ∃ m : ℕ, N < m ∧ 2 ≤ m ∧ T p (m-2) = T p (m-1) ∧
      T p (m-1) + ((2*p+2 : ℕ) : ℕ∞) = T p m ∧ T p m = ((4*m+1 : ℕ) : ℕ∞) := by
  let a := N + 1
  have ha : 1 ≤ a := Nat.succ_pos N
  have h3 := three_le hp ho
  have hpow : N+1 < p^a := Nat.lt_pow_self hp.one_lt
  have hle : p^a+1 ≤ p*(p^a+1) := Nat.le_mul_of_pos_left _ hp.pos
  refine ⟨p*(p^a+1), by omega, by omega, ?_, jump hp ho ha,
    first hp ho (LensDigits37.pow_add_one hp ho ha)⟩
  have hm : p*(p^a+1) = p*p^a+p := by rw [Nat.mul_add, Nat.mul_one]
  rw [show p*(p^a+1)-2 = p*p^a+(p-2) by omega, show p*(p^a+1)-1 = p*p^a+(p-1) by omega]
  exact plateau hp ho a

/-- Infinitely many plateau ends have an immediately following exact jump. -/
theorem infinite (hp : p.Prime) (ho : Odd p) :
    Set.Infinite {m : ℕ | 2 ≤ m ∧ T p (m-2) = T p (m-1) ∧
      T p (m-1) + ((2*p+2 : ℕ) : ℕ∞) = T p m ∧ T p m = ((4*m+1 : ℕ) : ℕ∞)} := by
  apply Set.infinite_of_not_bddAbove
  rw [not_bddAbove_iff]
  intro N
  obtain ⟨m, hm, h⟩ := recurring hp ho N
  exact ⟨m, h, hm⟩

#print axioms jump
#print axioms infinite

end GrossCrossings.Directional.LensExact37
