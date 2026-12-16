import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Ring

/-!
# The short axis of norm 31

If -6p is a nonsquare then 6p is a square modulo 31. Multiplying a root
by 3 yields a root of -8p, since 54 = -8 + 2·31. Centering and changing
sign gives a common parameter for both integral completions.
-/

namespace GrossCrossings.Directional

theorem thirty_one_root {p : ℕ} [Fact (Nat.Prime 31)] (hp : p.Prime)
    (hs : 4096 ≤ p) (he : legendreSym 31 (-6 * (p : ℤ)) ≠ 1) :
    ∃ c t : ℤ, 1 ≤ t ∧ t ≤ 15 ∧ (p:ℤ) = 31*c-4*t^2 := by
  have hn : ¬(31 : ℤ) ∣ (p : ℤ) := by
    intro hd
    have hn' : 31 ∣ p := by exact_mod_cast hd
    rcases (Nat.dvd_prime hp).mp hn' with h|h <;> omega
  have h6 : ((6*(p:ℤ) : ℤ) : ZMod 31) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    omega
  have hleg : legendreSym 31 (6*(p:ℤ)) = 1 := by
    rw [neg_mul, legendreSym.at_neg (by decide : 31 ≠ 2),
      ZMod.χ₄_eq_neg_one_pow (by decide : 31%2 = 1)] at he
    rcases legendreSym.eq_one_or_neg_one 31 h6 with h|h
    · exact h
    · rw [h] at he
      exact (he (by decide)).elim
  obtain ⟨r,hr⟩ := (legendreSym.eq_one_iff 31 h6).mp hleg
  let z : ℤ := ((3*(r.val:ℤ)+15)%31)-15
  have hz : (z : ZMod 31) = 3*r := by
    have h : (31:ℤ) ∣ z-3*(r.val:ℤ) := by unfold z; omega
    have hv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).mpr h
    push_cast at hv
    rw [ZMod.natCast_zmod_val] at hv
    exact sub_eq_zero.mp hv
  have hd : (31 : ℤ) ∣ (p:ℤ)+4*|z|^2 := by
    rw [sq_abs]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).mp
    push_cast at hr ⊢
    rw [hz]
    calc
      _ = 36*(r*r-6*(p : ZMod 31)) + 31*(7*(p : ZMod 31)) := by ring
      _ = 0 := by
        have h31 : (31 : ZMod 31) = 0 := by exact_mod_cast ZMod.natCast_self 31
        rw [←hr, sub_self, mul_zero, h31, zero_mul, add_zero]
  have hne : z ≠ 0 := by
    intro heq
    apply hn
    simpa [heq] using hd
  obtain ⟨c,hc⟩ := hd
  refine ⟨c,|z|,abs_pos.mpr hne,?_,by omega⟩
  rw [abs_le]
  unfold z
  omega

end GrossCrossings.Directional
