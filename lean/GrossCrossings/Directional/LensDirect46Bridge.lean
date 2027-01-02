import GrossCrossings.Directional.LensDirect46
import GrossCrossings.Directional.LensDual46

/-! # The direct coefficient in the finite triangular presentation

The central interval includes both endpoints. Its length is one more
than the difference step. The right endpoint gives the direct coefficient.
-/

namespace GrossCrossings.Directional.LensDirect46

open Finset LensData46 LensDual46

variable {p h s H Q N d i r : ℕ}

def F (d Q M : ℕ) : Vec d := fun l => (M.choose (Q-1-l.val) : ℤ)

def central (p H Q M r : ℕ) : ℤ :=
  ∑ j ∈ range H, (-1 : ℤ)^j * ((H-1).choose j : ℤ) *
    (M.choose (Q-p*H+r+(p-1)*j) : ℤ)

theorem central_arith (_hp : 1 < p) (hs : (p-1)*s+1 = H) :
    p*H = (p*s)*(p-1)+p ∧ p*H = s*(p*(p-1))+p := by
  have ha : p*H = p*(s*(p-1)+1) := by rw [Nat.mul_comm s, hs]
  rw [ha, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
  exact ⟨rfl, by rw [Nat.mul_comm p s, Nat.mul_assoc]⟩

private theorem floor_split {a m b : ℕ} (hb : 0 < b)
    (h₁ : m*b ≤ a) (h₂ : a < m*b+b) : a/b = m := by
  have hlo := (Nat.le_div_iff_mul_le hb).mpr h₁
  have hhi : a/b < m+1 := (Nat.div_lt_iff_lt_mul hb).mpr (by rw [Nat.succ_mul]; omega)
  omega

theorem central_t (hp : 1 < p) (hs : (p-1)*s+1 = H)
    (hi : i+r+1 = p*H) (hr : r ≤ p-1) : t p i = H-1 := by
  have ha := (central_arith hp hs).1
  have he : p*s = (p-1)*s+s := by
    rw [Nat.sub_mul, one_mul]
    have := Nat.le_mul_of_pos_left s (show 0 < p by omega)
    omega
  unfold t
  by_cases hr0 : r = 0
  · have hd : i/(p-1) = p*s+1 := by
      apply floor_split (by omega) <;> rw [Nat.succ_mul] <;> omega
    rw [hd, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (show 0 < p by omega)]
    omega
  · have hd : i/(p-1) = p*s := floor_split (by omega) (by omega) (by omega)
    rw [hd]
    by_cases hs0 : s = 0
    · rw [hs0, Nat.mul_zero] at hs ⊢
      simp [← hs]
    have hd' : (p*s-1)/p = s-1 := by
      apply floor_split (by omega) <;> rw [Nat.sub_mul, one_mul, Nat.mul_comm s] <;> omega
    rw [hd']
    omega

theorem phi_central (hp : 1 < p) (hs : (p-1)*s+1 = H) (hg : p*H ≤ Q)
    (l : Fin (d+1)) (hl : l.val+r+1 = p*H) (hr : r ≤ p-1) :
    phi p l (F d Q N) = central p H Q N r := by
  have ht := central_t hp hs hl hr
  rw [phi_apply hp, ht, Nat.sub_add_cancel (show 1 ≤ H by omega)]
  refine sum_congr rfl fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (mem_range.mp (show j ∈ range (t p l.val+1) by
    rw [ht, Nat.sub_add_cancel (show 1 ≤ H by omega)]; exact hj))
  have hstep := (Nat.mul_le_mul_left (p-1) hj').trans (t_le p l.val)
  simp only [F, prev]
  rw [show Q-1-(l.val-(p-1)*j) = Q-p*H+r+(p-1)*j by omega]

theorem central_zero (hp : 1 < p) (hg : p*H ≤ Q) (hN : N+(p+1)*H = 2*Q) :
    central p H Q N 0 = total p H Q N := by
  rw [Nat.succ_mul] at hN
  have hH := Nat.le_mul_of_pos_left H (show 0 < p by omega)
  refine sum_congr rfl fun j hj => ?_
  have hle := Nat.mul_le_mul_left (p-1) (mem_range.mp hj).le
  rw [Nat.sub_mul p 1 H, one_mul] at hle
  unfold term
  rw [Nat.choose_symm_of_eq_add (show N = (Q-H-(p-1)*j) + (Q-p*H+0+(p-1)*j) by omega)]

theorem phi_direct (hp : p.Prime) (hh : 2 ≤ h) (hH : H = p^(h-1))
    (hs : (p-1)*s+1 = H) (hQ : Q = p^(s+h)) (hN : N+(p+1)*H = 2*Q)
    (l : Fin (d+1)) (hl : l.val+1 = p*H) :
    phi p l (F d Q N) = total p H Q N ∧
    (p:ℤ)^s ∣ phi p l (F d Q N) ∧ ¬ (p:ℤ)^(s+1) ∣ phi p l (F d Q N) := by
  have hg : p*H ≤ Q := by
    rw [hH, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ h by omega), hQ]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  rw [phi_central hp.one_lt hs hg l (r := 0) (by omega) (by omega),
      central_zero hp.one_lt hg hN]
  exact ⟨rfl, direct hp hh hH hQ hN⟩

theorem direct_obstruction (hp : p.Prime) (hh : 2 ≤ h) (hH : H = p^(h-1))
    (hs : (p-1)*s+1 = H) (hQ : Q = p^(s+h)) (hN : N+(p+1)*H = 2*Q)
    (hd : d+2 = (p+1)*H) :
    ∃ l : Fin (d+1), l.val+1 = p*H ∧
      ¬ (p:ℤ)^(min (l.val/(p*(p-1))) ((d-l.val)/(p-1))+1) ∣ phi p l (F d Q N) := by
  have hp' := hp.one_lt
  rw [Nat.succ_mul] at hd
  have ha := (central_arith hp' hs).2
  have hm := Nat.mul_le_mul_right (p-1) hp.two_le
  let l : Fin (d+1) := ⟨p*H-1, by omega⟩
  have hl : l.val+1 = p*H := by simp only [l]; omega
  have h₁ : l.val/(p*(p-1)) = s := floor_split (by omega) (by omega) (by omega)
  have h₂ : (d-l.val)/(p-1) = s := by
    rw [Nat.mul_comm (p-1) s] at hs
    exact floor_split (by omega) (by omega) (by omega)
  refine ⟨l,hl,?_⟩
  rw [h₁,h₂,min_self]
  exact (phi_direct hp hh hH hs hQ hN l hl).2.2

#print axioms direct_obstruction

end GrossCrossings.Directional.LensDirect46
