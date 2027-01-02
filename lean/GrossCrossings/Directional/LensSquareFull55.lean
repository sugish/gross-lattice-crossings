import GrossCrossings.Directional.LensSquareLow55
import GrossCrossings.Directional.LensSquareHigh55
import GrossCrossings.Directional.LensSquareBound55
import GrossCrossings.Directional.LensSquareDiv55
import GrossCrossings.Directional.LensAdvanceFull54
import GrossCrossings.Directional.LensAdvancePrime54

/-!
# Solvability of the coefficient equations at all prime-power sizes

At the square the recurrence gives the first solution at the bottom rank.
For an odd prime the obstruction occurs exactly at exponents at least
three, and then on an explicit closed interval of ranks.
-/

namespace GrossCrossings.Directional.LensSquare55

open Finset LensStop53 LensRelative52 LensAdvance54 LensTwoCarriesGeneral47

variable {p A k : ℕ}

theorem square_cartan {f : ℕ → ℤ} (hp : p.Prime) (hf : Flat p f) :
    Cartan p (p^2) (p^2) f := by
  intro a i ha hi
  change lhs p (p^2) (p^2-1-width (p^2) (p^2)) f a i =
    ((p^2).choose a : ZMod p) * rhs p f a i
  have hw : width (p^2) (p^2) = p^2-1 := by unfold width; omega
  rw [hw] at hi
  rw [hw, Nat.sub_self, choose_zero hp a i ha hi, zero_mul]
  by_cases h : a < p
  · exact low hp hf a i ha h hi
  apply sum_eq_zero
  intro j hj
  rw [Nat.zero_add, mul_assoc, high hp a i j (le_of_not_gt h) (Nat.le_of_lt_succ (mem_range.mp hj)) hi,
    mul_zero]

theorem square_system (hp : p.Prime) : System p (p^2) (p^2) := by
  obtain ⟨f,g,hf,hg,hfg⟩ := data hp (d_zero hp)
  exact ⟨f,g,square_cartan hp hf,square_cartan hp hg,hfg⟩

theorem small (hp : p.Prime) (hA : A ≤ 2) (hk : p^A ≤ k) : System p (p^A) k := by
  apply advance hp (pow_pos hp.pos _) (le_refl (p^A)) _ hk
  interval_cases A
  · rw [pow_zero]
    have hc : Cartan p 1 1 (fun _ => 0) := by
      intro a i ha hi
      simp [LensContradiction47.red]
    exact ⟨_,_,hc,hc,fun i hi => by simp [width] at hi⟩
  · rw [pow_one]
    exact prime_system hp
  · exact square_system hp

/-- A complete classification of the full equations on their natural domain.
No section or bundle is constructed from a solution. -/
theorem obstruction_iff (hp : p.Prime) (h3 : 3 ≤ p) (hk : p^A ≤ k) :
    ¬ System p (p^A) k ↔ 3 ≤ A ∧ k ≤ K p A := by
  by_cases ha : 3 ≤ A
  · rw [solvable_iff hp h3 ha hk, not_lt, and_iff_right ha]
  · simp [small hp (by omega : A ≤ 2) hk, ha]

theorem obstruction_somewhere (hp : p.Prime) (h3 : 3 ≤ p) (A : ℕ) :
    (∃ k ≥ p^A, ¬ System p (p^A) k) ↔ 3 ≤ A := by
  refine ⟨fun ⟨k,hk,h⟩ => ((obstruction_iff hp h3 hk).mp h).1, fun hA => ?_⟩
  refine ⟨K p A, ?_, (last_full hp h3 hA).1⟩
  have h := power_width (p := p) (A := A) h3 hA
  have h₁ : p^(A-1) * p = p^A := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have h₂ : p ≤ p^(A-1) := Nat.le_self_pow (by omega) _
  have h₃ := Nat.mul_le_mul_left (p^(A-1)) h3
  unfold width at h
  omega

#print axioms square_system
#print axioms small
#print axioms obstruction_iff
#print axioms obstruction_somewhere

end GrossCrossings.Directional.LensSquare55
