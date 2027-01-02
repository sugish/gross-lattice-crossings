import GrossCrossings.Directional.LensDual46Local
import GrossCrossings.Directional.LensArithmetic46
import Mathlib.Algebra.BigOperators.Intervals

/-! # The reversed binomial vector in the localized presentation

Reversal of the finite difference sum introduces a sign. The vector here
has varying upper binomial indices. It is not the direct vector with
constant upper index 2Q-2-d.
-/

namespace GrossCrossings.Directional.LensDual46

open Finset LensData46 LensTail46 LensOpt46 Submodule

variable {p A d : ℕ}

/-- Coefficients of the negative binomial series in reverse order. -/
def revVec (d Q : ℕ) : Vec d := fun i => (B Q (i.val+1) : ℤ)

private theorem rev_sign {j n : ℕ} (h : j ≤ n) :
    (-1:ℤ)^(n-j) = (-1:ℤ)^n * (-1:ℤ)^j := by
  rw [← pow_add, show n+j = n-j+2*j by omega, pow_add, pow_mul]
  simp

theorem phi_revVec (hp : 1 < p) (A : ℕ) (i : Fin (d+1)) :
    phi p i (revVec d (p^A)) = (-1:ℤ)^(t p i.val) * C p A i.val := by
  rw [phi_apply hp, ← sum_range_reflect, C, Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have ht := t_le p i.val
  have hle := Nat.mul_le_mul_left (p-1) hj'
  simp only [Nat.add_sub_cancel, revVec, prev, R, Nat.mul_sub]
  rw [rev_sign hj', Nat.choose_symm hj',
    show i.val-((p-1)*t p i.val-(p-1)*j)+1 = i.val+1-(p-1)*t p i.val+(p-1)*j by omega]
  ring

theorem phi_revVec_dvd (hp : 1 < p) (A : ℕ) (i : Fin (d+1)) (a : ℤ) :
    a ∣ phi p i (revVec d (p^A)) ↔ a ∣ C p A i.val := by
  rw [phi_revVec hp]
  constructor
  · intro h
    have hh := dvd_mul_of_dvd_right h ((-1:ℤ)^(t p i.val))
    rw [← mul_assoc, ← mul_pow] at hh
    simpa using hh
  · exact fun h => dvd_mul_of_dvd_right h _

/-- A class with integral coefficients in the full p-local presentation. -/
def detected (hp : p.Prime) (f : Vec d) : Prop :=
  liftVec (Loc hp) f ∉
    span (Loc hp) (Set.range (fun j => liftVec (Loc hp) (rel p d (U p) j)))

theorem detected_revVec_iff (hp : p.Prime) (A d : ℕ) :
    detected hp (revVec d (p^A)) ↔ full p A d := by
  rw [detected, not_local_span_iff hp, full]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i.val,by omega,mt (phi_revVec_dvd hp.one_lt A i _).mpr hi⟩
  · rintro ⟨i,hi,hn⟩
    let l : Fin (d+1) := ⟨i,by omega⟩
    exact ⟨l,mt (phi_revVec_dvd hp.one_lt A l _).mp hn⟩

theorem detected_revVec_cut (hp : p.Prime) (hp3 : 3 ≤ p) (hA : 7 ≤ A) (d : ℕ) :
    detected hp (revVec d (p^A)) ↔ cut p A ≤ d :=
  (detected_revVec_iff hp A d).trans (LensArithmetic46.eventually_iff hp hp3 hA d).2

theorem revVec_last (hp : p.Prime) (hp3 : 3 ≤ p) (hA : 7 ≤ A) :
    IsGreatest {N : ℕ | ∃ d : ℕ, d < p^A - 1 ∧ N+d+2 = 2*p^A ∧
      detected hp (revVec d (p^A))} (2*p^A-2-cut p A) := by
  obtain ⟨L,hL,_,hsize⟩ := LensBounds46.bounds hp3 hA
  have h := cut_le hp hp3 (show 1 ≤ A by omega)
  have hQ : 1 < p^A := Nat.one_lt_pow (by omega) hp.one_lt
  constructor
  · exact ⟨cut p A,by omega,by omega,(detected_revVec_cut hp hp3 hA _).mpr le_rfl⟩
  · rintro N ⟨d,_,hd,hdet⟩
    have := (detected_revVec_cut hp hp3 hA d).mp hdet
    omega

#print axioms phi_revVec
#print axioms detected_revVec_iff
#print axioms revVec_last

end GrossCrossings.Directional.LensDual46
