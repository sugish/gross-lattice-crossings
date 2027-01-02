import GrossCrossings.Directional.LensDirect46Cancel
import GrossCrossings.Directional.LensDirect46Carry

/-! # Residues on the central interval

For coordinate pH-1-r, exactly j = rs in the difference sum has a
binomial index divisible by H. Its signed multiplier is 1 modulo p.
The next power has zero residue at every interior coordinate.
-/

namespace GrossCrossings.Directional.LensDirect46

open Finset

variable {p h s H Q N j r : ℕ}

theorem signed_unit (hp : p.Prime) (hH : H = p^(h-1)) (hj : j < H) :
    (p : ℤ) ∣ (-1:ℤ)^j * ((H-1).choose j : ℤ) - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hu := ih (by omega)
    have hb : p ∣ H.choose (j+1) := by
      rw [hH]
      exact hp.dvd_choose_pow (by omega) (by omega)
    have he : (p:ℤ) ∣ (H.choose (j+1) : ℤ) := Int.natCast_dvd_natCast.mpr hb
    have heq : H.choose (j+1) = (H-1).choose j + (H-1).choose (j+1) := by
      exact (congrArg (fun u => u.choose (j+1))
        (show H = (H-1).succ by omega)).trans (Nat.choose_succ_succ _ _)
    rw [heq, Nat.cast_add] at he
    rw [show (-1:ℤ)^j.succ * ((H-1).choose j.succ : ℤ) - 1 =
        (-1:ℤ)^j * ((H-1).choose j : ℤ) - 1 -
        (-1:ℤ)^j * (((H-1).choose j : ℤ) + ((H-1).choose (j+1) : ℤ)) by
      rw [pow_succ]
      ring]
    exact dvd_sub hu (dvd_mul_of_dvd_right he ((-1:ℤ)^j))

theorem good_range (hp : p.Prime) (hh : 2 ≤ h) (hH : H = p^(h-1))
    (hQ : Q = p^(s+h)) (hN : N+(p+1)*H = 2*Q)
    (hr : r ≤ p-1) (hj : j < H) :
    let X := Q-p*H+r+(p-1)*j
    p^s ∣ N.choose X ∧ (¬ H ∣ X → p^(s+1) ∣ N.choose X) := by
  have hg : p*H ≤ Q := by
    rw [hH, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ h by omega), hQ]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  have hHP := Nat.le_mul_of_pos_left H hp.pos
  have ha := Nat.mul_le_mul_left (p-1) (show j+1 ≤ H from hj)
  rw [Nat.mul_succ, Nat.sub_mul p 1 H, one_mul] at ha
  have hb : N+(p*H+H) = 2*Q := by rw [Nat.succ_mul] at hN; exact hN
  exact carry_row hp hh hH hQ hN (by omega) (by omega) (by omega)

theorem special_eq (hs : (p-1)*s+1 = H) (p' Q' r' : ℕ) :
    Q'-p'*H+r'+(p-1)*(r'*s) = Q'-p'*H+r'*H := by
  have hm := congrArg (fun a => r'*a) hs
  simp only [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm r' (p-1)] at hm
  omega

theorem unique_index (hp : p.Prime) (hH : H = p^(h-1))
    (hs : (p-1)*s+1 = H) (hQ : Q = p^(s+h)) (hr : r ≤ p-1) (hj : j < H)
    (hd : H ∣ Q-p*H+r+(p-1)*j) : j = r*s := by
  have h₀ := hp.one_lt
  have hmain := Nat.mul_le_mul_right s hr
  have hdQ : H ∣ Q := by rw [hH,hQ]; exact pow_dvd_pow p (by omega)
  have hd' : H ∣ Q-p*H+r+(p-1)*(r*s) := by
    rw [special_eq hs]
    exact dvd_add (Nat.dvd_sub hdQ (dvd_mul_left _ _)) (dvd_mul_left _ _)
  have hc : (p-1).Coprime H := by
    rw [hH]
    exact hp.coprime_pow_of_not_dvd (fun hbad =>
      (Nat.le_of_dvd (by omega : 0 < p-1) hbad).not_gt (by omega))
  have dim {u v : ℕ} (hu : u < H) (hu' : H ∣ Q-p*H+r+(p-1)*u)
      (hv' : H ∣ Q-p*H+r+(p-1)*v) : u ≤ v := by
    have hm := Nat.dvd_sub hu' hv'
    rw [Nat.add_sub_add_left, ← Nat.mul_sub] at hm
    have hh' := hc.symm.dvd_of_dvd_mul_left hm
    by_contra! hgt
    have := Nat.le_of_dvd (by omega : 0 < u-v) hh'
    omega
  exact le_antisymm (dim hj hd hd') (dim (by omega) hd' hd)

theorem central_residue (hp : p.Prime) (hh : 2 ≤ h) (hH : H = p^(h-1))
    (hs : (p-1)*s+1 = H) (hQ : Q = p^(s+h)) (hN : N+(p+1)*H = 2*Q)
    (hr : r ≤ p-1) :
    (p:ℤ)^(s+1) ∣ central p H Q N r - (N.choose (surviving p H Q r) : ℤ) := by
  let T (j : ℕ) := (-1:ℤ)^j * ((H-1).choose j : ℤ) *
    (N.choose (Q-p*H+r+(p-1)*j) : ℤ)
  have hmain : r*s < H := by have := Nat.mul_le_mul_right s hr; omega
  have htail : (p:ℤ)^(s+1) ∣ ∑ j ∈ (range H).erase (r*s), T j := by
    apply dvd_sum
    intro j hj
    obtain ⟨hne,hmem⟩ := mem_erase.mp hj
    have hj' := mem_range.mp hmem
    have h₁ := (good_range hp hh hH hQ hN hr hj').2
      (mt (unique_index hp hH hs hQ hr hj') hne)
    apply dvd_mul_of_dvd_right
    rw [← Nat.cast_pow, Int.natCast_dvd_natCast]
    exact h₁
  have hlead : (p:ℤ)^(s+1) ∣ T (r*s) - (N.choose (surviving p H Q r) : ℤ) := by
    unfold T surviving
    have hd := (good_range hp hh hH hQ hN hr hmain).1
    rw [special_eq hs] at hd ⊢
    rw [← sub_one_mul, pow_succ']
    apply mul_dvd_mul (signed_unit hp hH hmain)
    rw [← Nat.cast_pow, Int.natCast_dvd_natCast]
    exact hd
  change (p:ℤ)^(s+1) ∣ (∑ j ∈ range H, T j) - _
  rw [← add_sum_erase (range H) T (mem_range.mpr hmain), add_sub_right_comm]
  exact dvd_add hlead htail

theorem central_next (hp : p.Prime) (hh : 2 ≤ h) (hH : H = p^(h-1))
    (hs : (p-1)*s+1 = H) (hQ : Q = p^(s+h)) (hN : N+(p+1)*H = 2*Q)
    (hr : r+1 < p) : (p:ℤ)^(s+1) ∣ central p H Q (N+1) (r+1) := by
  have he : central p H Q (N+1) (r+1) = central p H Q N r + central p H Q N (r+1) := by
    unfold central
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [show Q-p*H+(r+1)+(p-1)*j = (Q-p*H+r+(p-1)*j)+1 by omega,
      Nat.choose_succ_succ, Nat.cast_add, mul_add]
  have hd : p^s ∣ N.choose (surviving p H Q r) := by
    have hmain : r*s < H := by
      have := Nat.mul_le_mul_right s (show r ≤ p-1 by omega)
      omega
    have ht := (good_range hp hh hH hQ hN (show r ≤ p-1 by omega) hmain).1
    rw [special_eq hs] at ht
    exact ht
  have hpairs : (p:ℤ)^(s+1) ∣
      (N.choose (surviving p H Q r) : ℤ) + (N.choose (surviving p H Q (r+1)) : ℤ) := by
    rw [← Nat.cast_pow, ← Nat.cast_add, Int.natCast_dvd_natCast]
    exact successive hp hh hH hQ hN hr hd
  have ha := central_residue hp hh hH hs hQ hN (show r ≤ p-1 by omega)
  have hb := central_residue hp hh hH hs hQ hN (show r+1 ≤ p-1 by omega)
  rw [he]
  rw [show central p H Q N r + central p H Q N (r+1) =
      (central p H Q N r - (N.choose (surviving p H Q r) : ℤ)) +
      (central p H Q N (r+1) - (N.choose (surviving p H Q (r+1)) : ℤ)) +
      ((N.choose (surviving p H Q r) : ℤ) + (N.choose (surviving p H Q (r+1)) : ℤ)) by
    omega]
  exact dvd_add (dvd_add ha hb) hpairs

#print axioms central_next

end GrossCrossings.Directional.LensDirect46
