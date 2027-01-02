import GrossCrossings.Directional.LensDirect46Project
import GrossCrossings.Directional.LensDirect46Compare

/-! # All truncated direct rows on the special family, including the prime two -/

namespace GrossCrossings.Directional.LensDirect46

open LensDual46 LensTail46 Submodule

variable {p h s H Q d : ℕ}

theorem family_direct (hp : p.Prime) (hh : 2 ≤ h) (hH : H = p^(h-1))
    (hs : (p-1)*s+1 = H) (hQ : Q = p^(s+h)) (hd : d < Q) :
    F d Q (2*Q-2-d) ∉ span ℤ (Set.range (rel p d (U p))) ↔
      (p+1)*H-2 ≤ d := by
  let N := 2*Q-(p+1)*H
  let b := (p+1)*H-2
  have hH' : 1 < H := by rw [hH]; exact Nat.one_lt_pow (by omega) hp.one_lt
  have hle : H ≤ (p+1)*H := Nat.le_mul_of_pos_left H (Nat.succ_pos p)
  have h₀ := full_size hp hh hH hs hQ
  have hN : N+(p+1)*H = 2*Q := by unfold N; omega
  have hb : b+2 = (p+1)*H := by unfold b; omega
  constructor
  · intro hout
    by_contra! hsmall
    have hm := higher_mem hp hh hH hs hQ hN
      (show 0 < b-d by omega) (show d+(b-d)+2 = (p+1)*H by omega)
    rw [show N+(b-d) = 2*Q-2-d by omega] at hm
    exact hout hm
  · intro hlarge hm
    have hf := descend_mem hp.one_lt (show b ≤ d from hlarge) hd hm
    rw [show 2*Q-2-d+(d-b) = N by omega] at hf
    obtain ⟨l,_,hl⟩ := direct_obstruction hp hh hH hs hQ hN hb
    exact hl ((mem_span_iff hp.one_lt _).mp hf l)

theorem family_direct_local (hp : p.Prime) (hh : 2 ≤ h) (hH : H = p^(h-1))
    (hs : (p-1)*s+1 = H) (hQ : Q = p^(s+h)) (hd : d < Q) :
    liftVec (Loc hp) (F d Q (2*Q-2-d)) ∉
      span (Loc hp) (Set.range (fun j => liftVec (Loc hp) (rel p d (U p) j))) ↔
      (p+1)*H-2 ≤ d := by
  rw [local_iff_integral hp, family_direct hp hh hH hs hQ hd]

#print axioms family_direct_local

end GrossCrossings.Directional.LensDirect46
