import GrossCrossings.Directional.LensDirect46Bridge
import Mathlib.Data.Nat.Choose.Lucas

/-! # Cancellation of the two surviving coefficients

Successive exceptional indices in the binomial row are H apart.
Lucas's theorem and a binomial identity force opposite residues once
the common p^s is removed. The proof does not divide by p in the integers.
-/

namespace GrossCrossings.Directional.LensDirect46

variable {p h s H Q N X r : ℕ}

/-- Lucas at one nonzero digit. -/
private theorem digit (hp : p.Prime) (hH : H = p^(h-1)) (m : ℕ) :
    Nat.ModEq p ((m*H).choose H) m := by
  have : Fact p.Prime := ⟨hp⟩
  rw [hH]
  simpa only [mul_one, Nat.choose_one_right, mul_comm (p ^ (h-1)) m] using
    Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p := p) (k := h-1) (a := m) (b := 1)

theorem cancel_pair (hp : p.Prime) (hH : H = p^(h-1))
    (hX : X+H = (p^(s+1)-p+(r+1))*H) (hY : N-X = (p^(s+1)-(r+1))*H)
    (hr : r+1 < p) (hd : p^s ∣ N.choose X) :
    p^(s+1) ∣ N.choose X + N.choose (X+H) := by
  let A := (X+H).choose H
  let B := (N-X).choose H
  have ha : Nat.ModEq p A (p^(s+1)-p+(r+1)) := by
    unfold A
    rw [hX]
    exact digit hp hH _
  have hb : Nat.ModEq p B (p^(s+1)-(r+1)) := by
    unfold B
    rw [hY]
    exact digit hp hH _
  have hq : p ≤ p^(s+1) := Nat.le_self_pow (by omega) p
  have hdq : p ∣ p^(s+1) := dvd_pow_self p (by omega)
  have hdk : p ∣ p^(s+1)-p := Nat.dvd_sub hdq dvd_rfl
  have hc : ¬ p ∣ A := by
    intro h
    have hu : p ∣ r+1 := (Nat.dvd_add_iff_right hdk).mpr ((ha.dvd_iff dvd_rfl).mp h)
    exact hr.not_ge (Nat.le_of_dvd (by omega) hu)
  have hdab : p ∣ A+B := by
    apply ((ha.add hb).dvd_iff dvd_rfl).mpr
    rw [show p^(s+1)-p+(r+1)+(p^(s+1)-(r+1)) = p^(s+1)-p+p^(s+1) by omega]
    exact dvd_add hdk hdq
  have hprod : N.choose (X+H) * A = N.choose X * B := by
    have he := Nat.choose_mul (n := N) (Nat.le_add_right X H)
    rw [Nat.choose_symm_of_eq_add (show X+H = X+H by rfl), Nat.add_sub_cancel_left] at he
    exact he
  apply (hp.coprime_pow_of_not_dvd hc).symm.dvd_of_dvd_mul_right
  rw [Nat.add_mul, hprod, ← Nat.mul_add, pow_succ]
  exact Nat.mul_dvd_mul hd hdab

theorem split_Q (hh : 2 ≤ h) (hH : H = p^(h-1))
    (hQ : Q = p^(s+h)) : Q = p^(s+1)*H := by
  rw [hQ, hH, ← pow_add, show s+1+(h-1)=s+h by omega]

def surviving (p H Q r : ℕ) : ℕ := Q-p*H+r*H

theorem successive (hp : p.Prime) (hh : 2 ≤ h) (hH : H = p^(h-1))
    (hQ : Q = p^(s+h)) (hN : N+(p+1)*H = 2*Q)
    (hr : r+1 < p) (hd : p^s ∣ N.choose (surviving p H Q r)) :
    p^(s+1) ∣ N.choose (surviving p H Q r) + N.choose (surviving p H Q (r+1)) := by
  have hq := split_Q hh hH hQ
  have hg := Nat.mul_le_mul_right H (Nat.le_self_pow (show s+1 ≠ 0 by omega) p)
  have hu := Nat.mul_le_mul_right H hr.le
  rw [Nat.succ_mul] at hu hN
  have he : surviving p H Q (r+1) = surviving p H Q r + H := by
    unfold surviving
    rw [Nat.succ_mul]
    omega
  rw [he]
  apply cancel_pair hp hH _ _ hr hd
  · unfold surviving
    rw [Nat.add_mul, Nat.succ_mul, Nat.sub_mul, ← hq]
    omega
  · unfold surviving
    rw [Nat.sub_mul, Nat.succ_mul, ← hq]
    omega

#print axioms successive

end GrossCrossings.Directional.LensDirect46
