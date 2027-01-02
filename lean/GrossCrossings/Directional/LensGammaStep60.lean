import GrossCrossings.Directional.LensOpt46

/-! A factorial valuation criterion for success before a proposed block. -/

namespace GrossCrossings.Directional.LensGamma60

open LensOpt46 LensData46

/-- For either candidate exponent attached to `r`, an earlier successful
block is exactly a backward step meeting the valuation threshold. -/
theorem earlier_iff {p r δ : ℕ} (hp : p.Prime) (hd : δ ≤ 1) :
    K p (r + e p r + δ) ≠ r ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧
      padicValNat p ((p-1)*r).factorial + 1 ≥
        padicValNat p ((p-1)*r - (p-1)*j).factorial + 2*j + δ := by
  have hr := e_add_val hp r
  constructor
  · intro h
    have hle : K p (r + e p r + δ) ≤ r := K_min (by omega)
    refine ⟨r - K p (r + e p r + δ), by omega, Nat.sub_le _ _, ?_⟩
    rw [← Nat.mul_sub, Nat.sub_sub_self hle]
    have hs := K_spec p (r + e p r + δ)
    have hk := e_add_val hp (K p (r + e p r + δ))
    omega
  · rintro ⟨j, hj, hjr, h⟩
    rw [← Nat.mul_sub] at h
    have hk := e_add_val hp (r - j)
    have hle : K p (r + e p r + δ) ≤ r - j := K_min (by omega)
    omega

#print axioms earlier_iff

end GrossCrossings.Directional.LensGamma60
