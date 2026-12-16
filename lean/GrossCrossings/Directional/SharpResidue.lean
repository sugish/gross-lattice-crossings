import GrossCrossings.Directional.SharpUpper
import GrossCrossings.Directional.AxisTwentyThree

/-!
# Exact formula at the top of the directional spectrum

The comparison from above produces a centered square root whenever
the threshold 8p/23 is reached. The two explicit matrices for the
same root give the reverse inequality. No class supply is required.
-/
namespace GrossCrossings.Directional

/-- Among integers from 1 through 11 inclusive the root is unique. -/
private theorem root_unique_23 {p t u : ℤ} (ht : 1 ≤ t ∧ t ≤ 11)
    (hu : 1 ≤ u ∧ u ≤ 11) (hrt : 23 ∣ 8*p+t^2) (hru : 23 ∣ 8*p+u^2) :
    t = u := by
  have hprime : Prime (23:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 23)
  have hd : (23:ℤ) ∣ (t-u)*(t+u) := by
    rw [show (t-u)*(t+u) = (8*p+t^2)-(8*p+u^2) by ring]
    exact dvd_sub hrt hru
  rcases hprime.dvd_or_dvd hd with h | h <;> omega

/-- When a centered root exists, its square gives the exact correction. -/
theorem CenteredMaximum.sharp_at_root {p H : ℕ} {t : ℤ} (h : CenteredMaximum p H)
    (hp : p.Prime) (hbig : 138240 ≤ p) (hs : SaturatedExtension p)
    (hr : ShortBasisRigidity p) (hh : 2*H ≤ p) (covers : Covers p H)
    (ht : 1 ≤ t ∧ t ≤ 11) (hroot : 23 ∣ 8*(p:ℤ)+t^2) :
    23*(H:ℤ) = 8*(p:ℤ)+t^2 := by
  have hlo := via_twenty_three_root hp (by omega) ht hroot covers
  have hlate : 8*p ≤ 23*H := by
    have hsquare := sq_nonneg t
    omega
  obtain ⟨u,hu,hu',hru,hup⟩ := h.sharp_ceiling hp hbig hs hr hh hlate
  rw [← root_unique_23 ht ⟨hu,hu'⟩ hroot hru] at hup
  exact le_antisymm hup hlo

/-- If the maximum reaches the slope 8/23, the equality has a nonzero
centered root. In particular, no root implies a strict upper bound. -/
theorem CenteredMaximum.sharp_residue {p H : ℕ} (h : CenteredMaximum p H)
    (hp : p.Prime) (hbig : 138240 ≤ p) (hs : SaturatedExtension p)
    (hr : ShortBasisRigidity p) (hh : 2*H ≤ p) (covers : Covers p H) :
    23*H < 8*p ∨ ∃ t : ℤ, 1 ≤ t ∧ t ≤ 11 ∧ 23*(H:ℤ) = 8*(p:ℤ)+t^2 := by
  rcases lt_or_ge (23*H) (8*p) with hsmall | hlate
  · exact Or.inl hsmall
  obtain ⟨t,ht,ht',hroot,hup⟩ := h.sharp_ceiling hp hbig hs hr hh hlate
  exact Or.inr ⟨t,ht,ht',le_antisymm hup
    (via_twenty_three_root hp (by omega) ⟨ht,ht'⟩ hroot covers)⟩

end GrossCrossings.Directional
