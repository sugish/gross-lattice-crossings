import GrossCrossings.Directional.LensSpecial46Binomial
import Mathlib.Data.ZMod.Basic

/-! # Adjacent coefficient residues for an arbitrary upper block

Appending two base-p digits to the lower argument u−1 and the upper
argument c−1 preserves their carry pattern above these digits. The
second coefficient acquires one additional carry in the units digit.
-/

namespace GrossCrossings.Directional.LensTwoCarriesGeneral47

variable {p u c A : ℕ}

private theorem one_digit (hp : p.Prime) (x y : ℕ) (hx : x < p) :
    (p.digits (x + p*y)).sum = x + (p.digits y).sum := by
  by_cases h : x = 0 ∧ y = 0
  · simp [h.1, h.2]
  rw [Nat.digits_add p hp.one_lt x y hx (by omega), List.sum_cons]

private theorem two_digits (hp : p.Prime) {x y z n : ℕ}
    (hx : x < p) (hy : y < p) (hn : n = x + p*y + z*p^2) :
    (p.digits n).sum = x+y+(p.digits z).sum := by
  have h : n = x+p*(y+p*z) := by
    rw [hn, Nat.mul_add p y, ← Nat.mul_assoc, ← pow_two p, Nat.mul_comm (p^2), Nat.add_assoc]
  rw [h, one_digit hp _ _ hx, one_digit hp _ _ hy, Nat.add_assoc]

private theorem sizes (hp3 : 3 ≤ p) (hu : 0 < u) (hc : u ≤ c) :
    3*p ≤ p^2 ∧ p^2 ≤ u*p^2 ∧ u*p^2 ≤ c*p^2 := by
  refine ⟨?_, ?_, Nat.mul_le_mul_right _ hc⟩
  · rw [pow_two]
    exact Nat.mul_le_mul_right p hp3
  · exact Nat.le_mul_of_pos_left _ hu

/-- Kummer's digit-sum formula isolates the two new digits.
The lower digits are (1,p−1) and (2,p−2), written units first.
Their respective complements have digits (0,0) and (p−1,0). -/
theorem pair (hp : p.Prime) (hp3 : 3 ≤ p) (hu : 0 < u) (hc : u ≤ c)
    (h : padicValNat p ((c-1).choose (u-1)) = 1) :
    padicValNat p ((c*p^2-p+1).choose ((u*p^2-1)-(p-2))) = 1 ∧
    padicValNat p ((c*p^2-p+1).choose ((u*p^2-1)-(2*p-3))) = 2 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨h₂,hu₂,hc₂⟩ := sizes hp3 hu hc
  have htop : (p.digits (c*p^2-p+1)).sum = 1+(p-1)+(p.digits (c-1)).sum := by
    apply two_digits hp hp.one_lt (by omega)
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib, Nat.one_mul, Nat.mul_one, ← pow_two]
    omega
  have ha : (p.digits ((u*p^2-1)-(p-2))).sum = 1+(p-1)+(p.digits (u-1)).sum := by
    apply two_digits hp hp.one_lt (by omega)
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib, Nat.one_mul, Nat.mul_one, ← pow_two]
    omega
  have hb : (p.digits ((u*p^2-1)-(2*p-3))).sum = 2+(p-2)+(p.digits (u-1)).sum := by
    apply two_digits hp (by omega) (by omega)
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib, Nat.one_mul, Nat.mul_comm p 2,
      ← pow_two]
    omega
  have ha' : (p.digits (c*p^2-p+1-((u*p^2-1)-(p-2)))).sum =
      0+0+(p.digits (c-u)).sum := by
    apply two_digits hp hp.pos hp.pos
    rw [Nat.mul_sub_right_distrib, Nat.mul_zero]
    omega
  have hb' : (p.digits (c*p^2-p+1-((u*p^2-1)-(2*p-3)))).sum =
      p-1+0+(p.digits (c-u)).sum := by
    apply two_digits hp (by omega) hp.pos
    rw [Nat.mul_sub_right_distrib, Nat.mul_zero]
    omega
  have high := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := p)
    (show u-1 ≤ c-1 by omega)
  rw [h, Nat.mul_one, show c-1-(u-1) = c-u by omega] at high
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (show 0 < p-1 by omega)
    rw [sub_one_mul_padicValNat_choose_eq_sub_sum_digits (by omega), ha, ha', htop, Nat.mul_one]
    omega
  · apply Nat.eq_of_mul_eq_mul_left (show 0 < p-1 by omega)
    rw [sub_one_mul_padicValNat_choose_eq_sub_sum_digits (by omega), hb, hb', htop]
    omega

/-- The first quotient is nonzero modulo p and the second vanishes.
Both divisions take place in ℕ. -/
theorem pair_residues (hp : p.Prime) (hp3 : 3 ≤ p) (hu : 0 < u) (hc : u ≤ c)
    (h : padicValNat p ((c-1).choose (u-1)) = 1) :
    (((c*p^2-p+1).choose ((u*p^2-1)-(p-2)) / p : ℕ) : ZMod p) ≠
    (((c*p^2-p+1).choose ((u*p^2-1)-(2*p-3)) / p : ℕ) : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨h₂,hu₂,hc₂⟩ := sizes hp3 hu hc
  obtain ⟨h₁,h₂'⟩ := pair hp hp3 hu hc h
  have ha := Nat.choose_ne_zero (show (u*p^2-1)-(p-2) ≤ c*p^2-p+1 by omega)
  have hb := Nat.choose_ne_zero (show (u*p^2-1)-(2*p-3) ≤ c*p^2-p+1 by omega)
  have hna : ¬p^2 ∣ (c*p^2-p+1).choose ((u*p^2-1)-(p-2)) := by
    rw [padicValNat_dvd_iff_le ha]
    omega
  have hda := dvd_of_one_le_padicValNat h₁.ge
  have hdb : p^2 ∣ (c*p^2-p+1).choose ((u*p^2-1)-(2*p-3)) := by
    rw [padicValNat_dvd_iff_le hb]
    omega
  have hbzero : (((c*p^2-p+1).choose ((u*p^2-1)-(2*p-3)) / p : ℕ) : ZMod p) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    obtain ⟨k,hk⟩ := hdb
    rw [hk, pow_two, Nat.mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    exact dvd_mul_right _ _
  rw [hbzero, ne_eq, ZMod.natCast_eq_zero_iff]
  intro hh
  have ht := Nat.mul_dvd_mul_left p hh
  rw [Nat.mul_div_cancel' hda, ← pow_two] at ht
  exact hna ht

def K (p A : ℕ) : ℕ := 2*p^A-p^(A-1)-p+1

def j₁ (p A : ℕ) : ℕ := (p^A-1)-(p-2)

def j₂ (p A : ℕ) : ℕ := (p^A-1)-(2*p-3)

/-- For powers, the upper block has exactly one carry. -/
theorem upper (hp : p.Prime) (hA : 3 ≤ A) :
    ∃ u c : ℕ, 0 < u ∧ u ≤ c ∧ padicValNat p ((c-1).choose (u-1)) = 1 ∧
      p^A = u*p^2 ∧ 2*p^A-p^(A-1) = c*p^2 := by
  let : Fact p.Prime := ⟨hp⟩
  let u := p^(A-2)
  let R := p^(A-3)
  have hR : R < u := Nat.pow_lt_pow_right hp.one_lt (by omega : A-3 < A-2)
  have hR' : 0 < R := pow_pos hp.pos _
  have hu : p^A = u*p^2 := by unfold u; rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hr : p^(A-1) = R*p^2 := by
    unfold R
    rw [← pow_add, show A-3+2 = A-1 by omega]
  refine ⟨u,2*u-R,by omega,by omega,?_,hu,?_⟩
  · have h := LensSpecial46.binomial_val hp hR' hR
    have he : padicValNat p R = A-3 := padicValNat.prime_pow _
    change padicValNat p ((2*u-R-1).choose (u-R)) + padicValNat p R = A-2 at h
    rw [Nat.choose_symm_of_eq_add (show 2*u-R-1 = u-R+(u-1) by omega), he] at h
    omega
  · rw [hu, hr, Nat.mul_sub_right_distrib, Nat.mul_assoc]

theorem first (hp : p.Prime) (hp3 : 3 ≤ p) (hA : 3 ≤ A) :
    padicValNat p ((K p A).choose (j₁ p A)) = 1 := by
  obtain ⟨u,c,hu,hc,h,h₁,h₂⟩ := upper hp hA
  rw [K, j₁, h₂, h₁]
  exact (pair hp hp3 hu hc h).1

theorem second (hp : p.Prime) (hp3 : 3 ≤ p) (hA : 3 ≤ A) :
    padicValNat p ((K p A).choose (j₂ p A)) = 2 := by
  obtain ⟨u,c,hu,hc,h,h₁,h₂⟩ := upper hp hA
  rw [K, j₂, h₂, h₁]
  exact (pair hp hp3 hu hc h).2

theorem residues (hp : p.Prime) (hp3 : 3 ≤ p) (hA : 3 ≤ A) :
    (((K p A).choose (j₁ p A) / p : ℕ) : ZMod p) ≠
      (((K p A).choose (j₂ p A) / p : ℕ) : ZMod p) := by
  obtain ⟨u,c,hu,hc,h,h₁,h₂⟩ := upper hp hA
  rw [K, j₁, j₂, h₂, h₁]
  exact pair_residues hp hp3 hu hc h

#print axioms pair
#print axioms pair_residues
#print axioms first
#print axioms second
#print axioms residues

end GrossCrossings.Directional.LensTwoCarriesGeneral47
