import GrossCrossings.Directional.SignFiberLocal

/-!
# Primitive points whose vertical coordinate is killed by two

Take the primitive residues from the Jordan count. The zero row contributes
one full period of coprime residues. For even order the half-period row
contributes two full periods at the smaller modulus.
-/

namespace GrossCrossings.Directional.SignFiberPrimitive

open Finset SignFiberJordan

/-- The row at height `b` in the fundamental square when `b < N`. -/
def row (N b : ℕ) : Finset (ℕ × ℕ) :=
  ((range N).filter fun a => (Nat.gcd b N).Coprime a) ×ˢ {b}

theorem mem_row {N b : ℕ} (hb : b < N) (x : ℕ × ℕ) :
    x ∈ row N b ↔ x ∈ primitivePairs N ∧ x.2 = b := by
  obtain ⟨a, j⟩ := x
  by_cases hj : j = b
  · subst j
    simp [row, primitivePairs, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm _ a, hb]
  · simp [row, hj, Ne.symm hj]

theorem card_zero (N : ℕ) : (row N 0).card = N.totient := by
  simp [row, Nat.totient]

/-- At height `N/2` the primitivity test repeats after `N/2` steps. -/
theorem card_half (d : ℕ) : (row (d + d) d).card = 2 * d.totient := by
  have hd : Nat.gcd d (d + d) = d := Nat.gcd_eq_left (dvd_add (dvd_refl _) (dvd_refl _))
  have hr : range (d + d) = range d ∪ Ico d (d + d) := by
    rw [range_eq_Ico, range_eq_Ico, Ico_union_Ico_eq_Ico (Nat.zero_le d) (by omega)]
  have hdis : Disjoint ((range d).filter d.Coprime) ((Ico d (d + d)).filter d.Coprime) := by
    rw [disjoint_left]
    intro a ha ha'
    exact (Nat.not_lt_of_ge (mem_Ico.mp (mem_filter.mp ha').1).1)
      (mem_range.mp (mem_filter.mp ha).1)
  unfold row
  rw [card_product, card_singleton, mul_one, hd, hr, filter_union,
    card_union_of_disjoint hdis, Nat.filter_coprime_Ico_eq_totient, two_mul]
  rfl

/-- The only possible rows are zero and, in even order, the halfway row. -/
theorem dvd_twice_iff {N b : ℕ} (hb : b < N) :
    N ∣ 2 * b ↔ b = 0 ∨ (Even N ∧ b = N / 2) := by
  rw [Nat.even_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hk' : k < 2 := by
      by_contra! h
      have := Nat.mul_le_mul_left N h
      omega
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl <;> omega
  · rintro (rfl | ⟨he, h⟩)
    · simp
    · exact ⟨1, by omega⟩

/-- Count the primitive points whose second coordinate is killed by two. -/
theorem card_vertical (N : ℕ) (hN : 0 < N) :
    ((primitivePairs N).filter fun x => N ∣ 2 * x.2).card =
      N.totient + if Even N then 2 * (N / 2).totient else 0 := by
  have hh : N / 2 < N := by omega
  have hb (x : ℕ × ℕ) (hx : x ∈ primitivePairs N) : x.2 < N :=
    mem_range.mp (mem_product.mp (mem_filter.mp hx).1).2
  by_cases he : Even N
  · have hN' : N = N / 2 + N / 2 := by rw [Nat.even_iff] at he; omega
    have hd : Disjoint (row N 0) (row N (N / 2)) := by
      rw [disjoint_left]
      intro x hx hy
      have h1 := ((mem_row hN x).mp hx).2
      have h2 := ((mem_row hh x).mp hy).2
      omega
    have hr : ((primitivePairs N).filter fun x => N ∣ 2 * x.2) =
        row N 0 ∪ row N (N / 2) := by
      ext x
      rw [mem_filter, mem_union, mem_row hN, mem_row hh]
      by_cases hx : x ∈ primitivePairs N
      · simp [hx, dvd_twice_iff (hb x hx), he]
      · simp [hx]
    have hc : (row N (N / 2)).card = 2 * (N / 2).totient := by
      nth_rw 1 [hN']
      exact card_half _
    rw [hr, card_union_of_disjoint hd, card_zero, hc, if_pos he]
  · have hr : ((primitivePairs N).filter fun x => N ∣ 2 * x.2) = row N 0 := by
      ext x
      rw [mem_filter, mem_row hN]
      by_cases hx : x ∈ primitivePairs N
      · simp [hx, dvd_twice_iff (hb x hx), he]
      · simp [hx]
    rw [hr, card_zero, if_neg he, add_zero]

/-- Identify the numerator in the local probability formula. -/
theorem card_eq_freeCount {N : ℕ} (hN : 0 < N) :
    ((primitivePairs N).filter fun x => N ∣ 2 * x.2).card = SignFiberLocal.freeCount N := by
  rw [card_vertical N hN, SignFiberLocal.freeCount]
  simp only [Nat.even_iff, Nat.dvd_iff_mod_eq_zero]

end GrossCrossings.Directional.SignFiberPrimitive
