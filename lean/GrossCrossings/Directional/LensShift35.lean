import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card

/-! Moving a set of large base-p digits past a quotient by a power of p. -/

namespace GrossCrossings.Directional.LensShift35

theorem shift_of_add_le {p b H J q : ℕ} {S : Finset ℕ} (hp : p.Prime)
    (hJ : J < p^H) (hS : ∀ i ∈ S, b + H ≤ i ∧ (p+1)/2 ≤ (q / p^i)%p) :
    ∃ S' : Finset ℕ, S'.card = S.card ∧
      ∀ i ∈ S', J < p^i ∧ (p+1)/2 ≤ ((q / p^b) / p^i)%p := by
  refine ⟨S.image (fun i => i - b), Finset.card_image_of_injOn ?_, ?_⟩
  · intro i hi j hj hij
    change i - b = j - b at hij
    have h₁ := (hS i hi).1
    have h₂ := (hS j hj).1
    omega
  · intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hlarge, hdigit⟩ := hS k hk
    refine ⟨hJ.trans_le (Nat.pow_le_pow_right hp.pos (by omega)), ?_⟩
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_of_le (by omega : b ≤ k)]
    exact hdigit

theorem shift {p b H J q : ℕ} {S : Finset ℕ} (hp : p.Prime) (hb : b ≤ H)
    (hJ : J < p^H) (hS : ∀ i ∈ S, 2*H ≤ i ∧ (p+1)/2 ≤ (q / p^i)%p) :
    ∃ S' : Finset ℕ, S'.card = S.card ∧
      ∀ i ∈ S', J < p^i ∧ (p+1)/2 ≤ ((q / p^b) / p^i)%p := by
  apply shift_of_add_le hp hJ
  intro i hi
  obtain ⟨hlarge, hdigit⟩ := hS i hi
  exact ⟨by omega, hdigit⟩

#print axioms shift_of_add_le
#print axioms shift

end GrossCrossings.Directional.LensShift35
