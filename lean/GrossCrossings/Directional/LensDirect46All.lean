import GrossCrossings.Directional.LensDirect46LowEnds
import GrossCrossings.Directional.LensDirect46LowSix
import GrossCrossings.Directional.LensDual46Direct

/-! # The exact mixed-presentation threshold at every odd prime power

A witness in the permitted interval d < Q-1 exists exactly when A ≥ 3.
For A ≥ 3 the last nonzero direct row has degree 2Q−2−cut p A. This
is a statement about the finite presentation, not a calculation of TC.
-/

namespace GrossCrossings.Directional.LensDirect46

open LensDual46 LensData46 LensOpt46 LensSpecial46

variable {p A d : ℕ}

theorem all_iff (hp : p.Prime) (hp3 : 3 ≤ p) (A d : ℕ) :
    (initial p A d ↔ cut p A ≤ d) ∧ (LensData46.full p A d ↔ cut p A ≤ d) := by
  by_cases ha : A ≤ 2
  · exact Low.tiny hp ha d
  by_cases hb : 7 ≤ A
  · exact LensArithmetic46.eventually_iff hp hp3 hb d
  by_cases hc : A-2 ≤ p
  · have h := Low.low hp (by omega : 1 ≤ A-2) hc d
    rw [Nat.sub_add_cancel (by omega : 2 ≤ A)] at h
    exact h
  have hp' : p = 3 := by omega
  have ha' : A = 6 := by omega
  subst p A
  exact Low.six d

theorem all_direct (hp : p.Prime) (hp3 : 3 ≤ p) (hd : d < p^A) :
    detected hp (F d (p^A) (2*p^A-2-d)) ↔ cut p A ≤ d :=
  (direct_iff_full hp hd).trans (all_iff hp hp3 A d).2

private theorem range_bound (hp3 : 3 ≤ p) (hA : 3 ≤ A) :
    (p^2-1)*A+2 ≤ p^A := by
  induction A, hA using Nat.le_induction with
  | base =>
    have hl := Nat.mul_le_mul_left (p^2) hp3
    have := Nat.pow_le_pow_left hp3 2
    rw [pow_succ p 2]
    omega
  | succ A hA ih =>
    have h₁ := Nat.mul_le_mul_left (p^2-1) (show 1 ≤ A by omega)
    have h₂ := Nat.mul_le_mul_left (p^A) hp3
    rw [Nat.mul_succ, pow_succ p A]
    omega

theorem cut_admissible_iff (hp : p.Prime) (hp3 : 3 ≤ p) (A : ℕ) :
    cut p A < p^A-1 ↔ 3 ≤ A := by
  by_cases ha : 3 ≤ A
  · have h := range_bound hp3 ha
    have h' := cut_le hp hp3 (by omega : 1 ≤ A)
    omega
  rw [Low.tiny_cut hp (by omega : A ≤ 2)]
  omega

theorem witness_iff (hp : p.Prime) (hp3 : 3 ≤ p) (A : ℕ) :
    (∃ d : ℕ, d < p^A-1 ∧ detected hp (F d (p^A) (2*p^A-2-d))) ↔ 3 ≤ A := by
  rw [← cut_admissible_iff hp hp3 A]
  constructor
  · rintro ⟨d,hd,hdet⟩
    exact lt_of_le_of_lt ((all_direct hp hp3 (by omega : d < p^A)).mp hdet) hd
  · intro h
    exact ⟨cut p A,h,(all_direct hp hp3 (by omega : cut p A < p^A)).mpr le_rfl⟩

theorem all_last (hp : p.Prime) (hp3 : 3 ≤ p) (hA : 3 ≤ A) :
    IsGreatest {N : ℕ | ∃ d : ℕ, d < p^A - 1 ∧ N+d+2 = 2*p^A ∧
      detected hp (F d (p^A) N)} (2*p^A-2-cut p A) := by
  have h := (cut_admissible_iff hp hp3 A).mpr hA
  constructor
  · exact ⟨cut p A,h,by omega,(all_direct hp hp3 (by omega : cut p A < p^A)).mpr le_rfl⟩
  · rintro M ⟨d,hd,he,hdet⟩
    rw [show M = 2*p^A-2-d by omega] at hdet
    have := (all_direct hp hp3 (by omega : d < p^A)).mp hdet
    omega

#print axioms all_iff
#print axioms all_direct
#print axioms witness_iff
#print axioms all_last

end GrossCrossings.Directional.LensDirect46
