import GrossCrossings.Directional.ArrivalLowOrbit
import GrossCrossings.Directional.ArrivalLowSquare
import GrossCrossings.Directional.ReturnUnit

/-!
# Complete low-frequency cancellation for the return count

The coefficient B includes the normalization d⁻² and the inverse of two
as in Section 2 of return-haar-v19.md. For nonsquare d the block sum is
zero separately at each unit frequency. For square d>1 the frequency sum
is zero separately at each block. These identities concern complete residue
classes, leaving the analytic estimates on incomplete boxes separate.
-/

namespace GrossCrossings.Directional.ArrivalLow

open Finset

variable {d : ℕ} [NeZero d]

/-- Complete cancellation over blocks, for each unit frequency. -/
theorem nonsquare_blocks (hd : Odd d) (hs : ¬ IsSquare d)
    {ψ : AddChar (ZMod d) ℂ} (hψ : ψ.IsPrimitive) {j : ZMod d} (hj : IsUnit j) :
    (∑ C ∈ blocks d, B ψ j C) = 0 := by
  have h2 : IsUnit ((2 : ZMod d)⁻¹) := by
    apply IsUnit.of_mul_eq_one_right 2
    simpa only [Nat.cast_two] using ZMod.coe_mul_inv_eq_one 2 hd.coprime_two_left
  have hrep : ∀ C ∈ blocks d, ∃ e : Pair d, IsUnit (Q C e) := by
    rintro ⟨a,b,u⟩ hc
    obtain ⟨x,y,hxy⟩ := ReturnUnit.exists_unit hd a b u ((mem_blocks _).mp hc).2
    exact ⟨(x,y),hxy⟩
  have hz := complete_of_represents hs (primitive_shift hψ (hj.mul h2)) hrep
  unfold B
  rw [← mul_sum]
  exact mul_eq_zero_of_right _ hz

/-- Complete cancellation over frequencies, for each block. -/
theorem square_frequencies (hd : Odd d) (h1 : 1 < d) (hs : IsSquare d)
    {ψ : AddChar (ZMod d) ℂ} (hψ : ψ.IsPrimitive) {p : ZMod d} (hp : IsUnit p)
    (C : Block d) : (∑ j : (ZMod d)ˣ, ψ ((j : ZMod d)*p) * B ψ j C) = 0 := by
  obtain ⟨q,hq⟩ := hs
  have hq' : 1 < q := by
    by_contra! he
    rw [hq] at h1
    nlinarith
  exact repeated_factor hd hψ hp C hq' (by rw [sq,hq])

/-- The full leading sum for every odd d>1 and every unit p mod d. -/
theorem complete (hd : Odd d) (h1 : 1 < d) {ψ : AddChar (ZMod d) ℂ}
    (hψ : ψ.IsPrimitive) {p : ZMod d} (hp : IsUnit p) :
    (∑ C ∈ blocks d, ∑ j : (ZMod d)ˣ, ψ ((j : ZMod d)*p) * B ψ j C) = 0 := by
  by_cases hs : IsSquare d
  · exact sum_eq_zero (fun C _ => square_frequencies hd h1 hs hψ hp C)
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  rw [← mul_sum,nonsquare_blocks hd hs hψ j.isUnit,mul_zero]

end GrossCrossings.Directional.ArrivalLow
