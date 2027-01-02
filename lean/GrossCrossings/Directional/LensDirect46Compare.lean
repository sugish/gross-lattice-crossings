import GrossCrossings.Directional.LensDirect46Vanish
import GrossCrossings.Directional.LensDual46Local
import GrossCrossings.Directional.LensArithmetic46
import Mathlib.Data.Nat.Prime.Factorial

/-! # Agreement of the finite row and the arithmetic thresholds

Localization does not change the exact last nonzero row. For odd primes
the digit formula for the reflected test agrees with this result throughout
the special family, including the first exponent A = 3.
-/

namespace GrossCrossings.Directional.LensDirect46

open LensData46 LensDual46 LensTail46 LensSpecial46 LensOpt46 Submodule

variable {p h s H Q N d : ℕ}

theorem last_nonzero_local (hp : p.Prime) (hh : 2 ≤ h) (hH : H = p^(h-1))
    (hs : (p-1)*s+1 = H) (hQ : Q = p^(s+h)) (hN : N+(p+1)*H = 2*Q) :
    IsGreatest {M : ℕ | ∃ d : ℕ, M+d+2 = 2*Q ∧
      liftVec (Loc hp) (F d Q M) ∉
        span (Loc hp) (Set.range (fun j => liftVec (Loc hp) (rel p d (U p) j)))} N := by
  simp only [local_iff_integral hp]
  exact last_nonzero hp hh hH hs hQ hN

private theorem small_cut (hp : p.Prime) (hp3 : 3 ≤ p) :
    cut p 3 = (p+1)*p-2 := by
  have he : e p 1 = 1 := by
    have hn := fun h => (Nat.not_le_of_gt (show p-1 < p by omega))
      (hp.dvd_factorial.mp h)
    unfold e
    rw [Nat.mul_one, padicValNat.eq_zero_of_not_dvd hn]
  have hk : K p 3 = 1 := by
    have h₁ : K p 3 ≤ 1 := K_min (by rw [he])
    have h₂ := K_spec p 3
    by_contra! hn
    have h₃ : K p 3 = 0 := by omega
    simp [h₃,e] at h₂
  unfold cut gamma
  rw [hk, he, Nat.mul_one, show 3-(1+1)=1 by rfl, Nat.mul_one, Nat.succ_mul, pow_two]
  have := Nat.le_mul_of_pos_left p hp.pos
  omega

theorem family_cut (hp : p.Prime) (hp3 : 3 ≤ p) (hh : 2 ≤ h) (hH : H = p^(h-1))
    (hs : (p-1)*s+1 = H) : cut p (s+h) = (p+1)*H-2 := by
  by_cases h₂ : h = 2
  · subst h
    have he : H = p := by simpa using hH
    have hs' : s = 1 := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < p-1 by omega)
      rw [Nat.mul_one]
      omega
    rw [hs',he]
    exact small_cut hp hp3
  have hs' : 4 ≤ s := by
    have hge : p^2 ≤ H := by rw [hH]; exact Nat.pow_le_pow_right hp.pos (by omega)
    have hmul : (p-1)*(p+1) = p^2-1 := by
      rw [Nat.sub_mul, Nat.mul_succ, Nat.one_mul, pow_two]
      omega
    have h₀ := Nat.le_of_mul_le_mul_left (show (p-1)*(p+1) ≤ (p-1)*s by omega)
      (show 0 < p-1 by omega)
    omega
  have he (m : ℕ) : cut p (s+h) ≤ m ↔ (p+1)*H-2 ≤ m :=
    (LensArithmetic46.eventually_iff hp hp3 (by omega : 7 ≤ s+h) m).1.symm.trans
      (initial_iff hp hh hH hs)
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

theorem family_first (hp : p.Prime) (hp3 : 3 ≤ p) (hh : 2 ≤ h) (hH : H = p^(h-1))
    (hs : (p-1)*s+1 = H) : first p (s+h) = p*H-1 := by
  have he := (first_cost hp3 (s+h)).trans (family_cut hp hp3 hh hH hs)
  rw [Nat.succ_mul] at he
  have h₂ : (p*H-1)/p = H-1 := by
    have hl : (H-1)*p ≤ p*H-1 := by rw [Nat.sub_mul,Nat.one_mul,Nat.mul_comm H]; omega
    have hu : p*H-1 < (H-1+1)*p := by
      rw [Nat.sub_add_cancel (show 1 ≤ H by omega), Nat.mul_comm H]
      have := Nat.le_mul_of_pos_left H hp.pos
      omega
    have := (Nat.le_div_iff_mul_le hp.pos).mpr hl
    have := (Nat.div_lt_iff_lt_mul hp.pos).mpr hu
    omega
  have := Nat.le_mul_of_pos_left H hp.pos
  rcases le_total (first p (s+h)) (p*H-1) with ha|ha
  · have := Nat.div_le_div_right (c := p) ha
    omega
  · have := Nat.div_le_div_right (c := p) ha
    omega

#print axioms last_nonzero_local
#print axioms family_cut
#print axioms family_first

end GrossCrossings.Directional.LensDirect46
