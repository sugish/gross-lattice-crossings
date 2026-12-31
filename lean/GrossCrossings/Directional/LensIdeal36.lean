import GrossCrossings.Directional.LensIdeal33

namespace GrossCrossings.Directional.LensIdeal36

open Polynomial

/-- Each multiplication by `p` gains another `p - 1` factors of `X - 1`
modulo `X ^ p - 1`, with integral polynomial witnesses. -/
theorem exists_polys {p : ℕ} (hp : p.Prime) (b : ℕ) :
    ∃ A B : ℤ[X], ((p ^ b : ℕ) : ℤ[X]) * (X - 1) =
      A * (X ^ p - 1) + B * (X - 1) ^ (1 + b * (p - 1)) := by
  obtain ⟨U, V, h⟩ := LensIdeal33.exists_polys hp
  induction b with
  | zero => exact ⟨0, 1, by simp⟩
  | succ b ih =>
    obtain ⟨A, B, hAB⟩ := ih
    refine ⟨(p : ℤ[X]) * A + B * (X - 1) ^ (b * (p - 1)) * U, B * V, ?_⟩
    have he : 1 + (b + 1) * (p - 1) = b * (p - 1) + p := by
      rw [Nat.succ_mul]
      have := hp.pos
      omega
    rw [pow_succ', Nat.cast_mul, mul_assoc, hAB, he, pow_add _ (b * (p - 1)) p]
    calc
      _ = (p : ℤ[X]) * A * (X ^ p - 1) +
          B * (X - 1) ^ (b * (p - 1)) * ((p : ℤ[X]) * (X - 1)) := by
            rw [pow_add _ 1, pow_one]
            ring
      _ = _ := by rw [h]; ring

#print axioms exists_polys

end GrossCrossings.Directional.LensIdeal36
