import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Lower bounds on products of truncated widths

If the original product is at least H^n and no width exceeds H, then
truncation at K leaves a product of at least K^n. The argument uses only
ordered multiplication. In particular it includes K = 1 and H = 1.
-/

namespace GrossCrossings.Directional.SignFiberWidth

open Finset

/-- Apply with n = 4 to the width estimate in §3 of `poisson-normal.md`. -/
theorem prod_min_ge_pow {ι R : Type*} [CommMonoidWithZero R] [LinearOrder R]
    [ZeroLEOneClass R] [Nontrivial R] [PosMulStrictMono R]
    {I : Finset ι} {L : ι → R} {K H : R} {n : ℕ}
    (hL : ∀ i ∈ I, 1 ≤ L i ∧ L i ≤ H) (hK : 1 ≤ K) (hKH : K ≤ H)
    (hprod : H ^ n ≤ ∏ i ∈ I, L i) :
    K ^ n ≤ ∏ i ∈ I, min K (L i) := by
  let : MulPosMono R := posMulMono_iff_mulPosMono.mp inferInstance
  let A := I.filter fun i => K ≤ L i
  let B := I.filter fun i => ¬K ≤ L i
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hH₀ : 0 < H := zero_lt_one.trans_le (hK.trans hKH)
  have hB : 1 ≤ ∏ i ∈ B, L i :=
    one_le_prod fun i hi => (hL i (mem_filter.mp hi).1).1
  have hsplit (f : ι → R) : (∏ i ∈ A, f i) * ∏ i ∈ B, f i = ∏ i ∈ I, f i :=
    prod_filter_mul_prod_filter_not I (fun i => K ≤ L i) f
  have ha : (∏ i ∈ A, min K (L i)) = K ^ A.card := by
    rw [← prod_const]
    exact prod_congr rfl fun i hi => min_eq_left (mem_filter.mp hi).2
  have hb : (∏ i ∈ B, min K (L i)) = ∏ i ∈ B, L i :=
    prod_congr rfl fun i hi => min_eq_right (le_of_not_ge (mem_filter.mp hi).2)
  rw [← hsplit, ha, hb]
  rcases le_total n A.card with h | h
  · exact (pow_le_pow_right₀ hK h).trans (le_mul_of_one_le_right (pow_nonneg hK₀ _) hB)
  · have hA : (∏ i ∈ A, L i) ≤ H ^ A.card := by
      rw [← prod_const]
      exact prod_le_prod (fun i hi => zero_le_one.trans (hL i (mem_filter.mp hi).1).1)
        (fun i hi => (hL i (mem_filter.mp hi).1).2)
    have hrest : H ^ (n - A.card) ≤ ∏ i ∈ B, L i := by
      apply (mul_le_mul_iff_right₀ (pow_pos hH₀ A.card)).mp
      rw [← pow_add, Nat.add_sub_of_le h]
      rw [← hsplit] at hprod
      exact hprod.trans (mul_le_mul_of_nonneg_right hA (zero_le_one.trans hB))
    calc
      K ^ n = K ^ A.card * K ^ (n - A.card) := by rw [← pow_add, Nat.add_sub_of_le h]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ hK₀ hKH _).trans hrest) (pow_nonneg hK₀ _)

end GrossCrossings.Directional.SignFiberWidth
