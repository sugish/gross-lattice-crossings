import GrossCrossings.Directional.LensDirect46Central
import GrossCrossings.Directional.LensDual46Span
import GrossCrossings.Directional.LensCarry31

/-! # The exact last nonzero finite row along the special sequence

At degree N the vector misses the original integral relation lattice.
For every higher degree N+u within the truncation it lies in that lattice.
This is a calculation in the mixed presentation, with no assertion that
vanishing suffices to construct a map of spaces.
-/

namespace GrossCrossings.Directional.LensDirect46

open Finset LensDual46 LensTail46 Submodule

variable {p h s H Q N d u r : ℕ}

theorem central_higher (hp : p.Prime) (hh : 2 ≤ h) (hH : H = p^(h-1))
    (hs : (p-1)*s+1 = H) (hQ : Q = p^(s+h)) (hN : N+(p+1)*H = 2*Q)
    (hu : 0 < u) (hur : u ≤ r) (hr : r < p) :
    (p:ℤ)^(s+1) ∣ central p H Q (N+u) r := by
  induction u generalizing r with
  | zero => omega
  | succ u ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    by_cases hu0 : u = 0
    · subst u
      exact central_next hp hh hH hs hQ hN hr
    have he : central p H Q (N+u.succ) (k+1) =
        central p H Q (N+u) k + central p H Q (N+u) (k+1) := by
      unfold central
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [show Q-p*H+(k+1)+(p-1)*j = (Q-p*H+k+(p-1)*j)+1 by omega,
        Nat.add_succ, Nat.choose_succ_succ, Nat.cast_add, mul_add]
    rw [he]
    exact dvd_add (ih (by omega) (by omega) (by omega)) (ih (by omega) (by omega) hr)

theorem full_size (hp : p.Prime) (hh : 2 ≤ h) (hH : H = p^(h-1))
    (hs : (p-1)*s+1 = H) (hQ : Q = p^(s+h)) :
    (p+1)*H ≤ p^(h+1) ∧ p^(h+1) ≤ Q := by
  have hH' : 1 < H := by rw [hH]; exact Nat.one_lt_pow (by omega) hp.one_lt
  have hs' : 0 < s := Nat.pos_of_ne_zero (by intro hz; rw [hz, Nat.mul_zero] at hs; omega)
  have hpH : p^h = p*H := by
    rw [hH, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ h by omega)]
  constructor
  · rw [pow_succ', hpH, ← Nat.mul_assoc]
    have := Nat.mul_le_mul_left p hp.two_le
    exact Nat.mul_le_mul_right H (by have := hp.one_lt; omega)
  · rw [hQ]
    exact Nat.pow_le_pow_right hp.pos (by omega)

theorem uniform (hp : p.Prime) (hh : 2 ≤ h) (hH : H = p^(h-1))
    (hs : (p-1)*s+1 = H) (hQ : Q = p^(s+h)) (hN : N+(p+1)*H = 2*Q)
    (hd : d+u+2 = (p+1)*H) (l : Fin (d+1)) :
    (p:ℤ)^s ∣ phi p l (F d Q (N+u)) := by
  obtain ⟨ha,hb⟩ := full_size hp hh hH hs hQ
  rw [phi_apply hp.one_lt]
  apply dvd_sum
  intro j _
  apply dvd_mul_of_dvd_right
  let i := prev l ((p-1)*j)
  let k := Q-1-i.val
  let m := N+u-k
  have hk : k < Q := by unfold k; omega
  have hm : m < Q := by unfold m k; omega
  have he : k+m+(d+1)+1 = 2*Q := by unfold m k; omega
  have hj : d+1 < p^(s+h) := by omega
  have hc := LensCarry31.carry_dvd hp (Nat.succ_pos d) hj
    (show k < p^(s+h) by omega) (show m < p^(s+h) by omega) (by omega)
  have hlog : Nat.log p (d+1) < h+1 :=
    Nat.log_lt_of_lt_pow (Nat.succ_ne_zero d) (by omega)
  change (p:ℤ)^s ∣ ((N+u).choose k : ℤ)
  rw [← Nat.cast_pow, Int.natCast_dvd_natCast, show N+u = k+m by omega]
  exact (pow_dvd_pow p (by omega : s ≤ s+h-Nat.log p (d+1))).trans hc

theorem higher_mem (hp : p.Prime) (hh : 2 ≤ h) (hH : H = p^(h-1))
    (hs : (p-1)*s+1 = H) (hQ : Q = p^(s+h)) (hN : N+(p+1)*H = 2*Q)
    (hu : 0 < u) (hd : d+u+2 = (p+1)*H) :
    F d Q (N+u) ∈ span ℤ (Set.range (rel p d (U p))) := by
  rw [mem_span_iff hp.one_lt]
  intro l
  let e := min (l.val/(p*(p-1))) ((d-l.val)/(p-1))
  change (p:ℤ)^(e+1) ∣ _
  by_cases he : e < s
  · exact (pow_dvd_pow _ he).trans (uniform hp hh hH hs hQ hN hd l)
  have hp' := hp.one_lt
  have he' := le_min_iff.mp (show s ≤ e by omega)
  have hm := Nat.mul_le_mul_right (p-1) hp.two_le
  have ha := (Nat.le_div_iff_mul_le (show 0 < p*(p-1) by omega)).mp he'.1
  have hb := (Nat.le_div_iff_mul_le (show 0 < p-1 by omega)).mp he'.2
  rw [Nat.mul_comm s (p-1)] at hb
  have hc := (central_arith hp' hs).2
  rw [Nat.succ_mul] at hd
  let r := p*H-1-l.val
  have hrl : l.val+r+1 = p*H := by unfold r; omega
  have hur : u ≤ r := by omega
  have hr : r < p := by omega
  have htop : l.val/(p*(p-1)) < s+1 := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < p*(p-1))).mpr
    rw [Nat.succ_mul]
    omega
  have heq : e = s := by unfold e; omega
  have hg := full_size hp hh hH hs hQ
  have hle : p*H ≤ Q := (Nat.mul_le_mul_right H (Nat.le_succ p)).trans (hg.1.trans hg.2)
  rw [heq, phi_central hp.one_lt hs hle l hrl (by omega)]
  exact central_higher hp hh hH hs hQ hN hu hur hr

/-- The maximal degree with nonzero class in the truncated family. -/
theorem last_nonzero (hp : p.Prime) (hh : 2 ≤ h) (hH : H = p^(h-1))
    (hs : (p-1)*s+1 = H) (hQ : Q = p^(s+h)) (hN : N+(p+1)*H = 2*Q) :
    IsGreatest {M : ℕ | ∃ d : ℕ, M+d+2 = 2*Q ∧
      F d Q M ∉ span ℤ (Set.range (rel p d (U p)))} N := by
  have hH' : 1 < H := by rw [hH]; exact Nat.one_lt_pow (by omega) hp.one_lt
  have hle : H ≤ (p+1)*H := Nat.le_mul_of_pos_left H (Nat.succ_pos p)
  constructor
  · let d := (p+1)*H-2
    have hd : d+2 = (p+1)*H := by unfold d; omega
    obtain ⟨l,_,hl⟩ := direct_obstruction hp hh hH hs hQ hN hd
    exact ⟨d, by omega, (not_mem_span_iff hp.one_lt _).mpr ⟨l,hl⟩⟩
  · rintro M ⟨d,hd,hout⟩
    by_contra! hgt
    have hin := higher_mem hp hh hH hs hQ hN (show 0 < M-N by omega)
      (show d+(M-N)+2 = (p+1)*H by omega)
    rw [Nat.add_sub_of_le hgt.le] at hin
    exact hout hin

#print axioms higher_mem
#print axioms last_nonzero

end GrossCrossings.Directional.LensDirect46
