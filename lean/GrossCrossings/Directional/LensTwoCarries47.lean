import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.ZMod.Basic

/-! # Two adjacent carry patterns at the next axial index

For K = 2p³ − p² − p + 1 the two exponents differ by p−1. The first
coefficient has valuation 1 and the second has valuation 2. After
division in the natural numbers by p, their residues are distinct.
-/

namespace GrossCrossings.Directional.LensTwoCarries47

open Finset

variable {p a b n : ℕ}

def K (p : ℕ) : ℕ := 2*p^3-p^2-p+1

def j₁ (p : ℕ) : ℕ := (p^3-1)-(p-2)

def j₂ (p : ℕ) : ℕ := (p^3-1)-(2*p-3)

private theorem mod_of_split {q r : ℕ} (hr : r < p) (hn : n = q*p+r) : n % p = r := by
  rw [hn, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

private theorem count (hp : p.Prime) (hab : a+b = n) (ha : a < p^3) (hb : b < p^3)
    (hn : p^3 ≤ n) (hn' : n < p^4) (h₂ : a % p^2 + b % p^2 < p^2) :
    padicValNat p (n.choose a) = if p ≤ a % p + b % p then 2 else 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < n := (pow_pos hp.pos _).trans_le hn
  have hlog := Nat.log_lt_of_lt_pow hpos.ne' hn'
  rw [padicValNat_choose (by omega) hlog, show n-a = b by omega]
  have h₃ : p^3 ≤ a % p^3 + b % p^3 := by
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, hab]
    exact hn
  have hIco : (Ico 1 4 : Finset ℕ) = {1,2,3} := by decide
  rw [hIco]
  by_cases h : p ≤ a%p + b%p
  · simp [Finset.filter_insert, Finset.filter_singleton, h, h₂.not_ge, h₃]
  · simp [Finset.filter_insert, Finset.filter_singleton, h, h₂.not_ge, h₃]

private theorem sizes (hp3 : 3 ≤ p) :
    3*p ≤ p^2 ∧ 3*p^2 ≤ p^3 ∧ 3*p^3 ≤ p^4 ∧
    p^3 ≤ K p ∧ K p < p^4 := by
  have h2 : 3*p ≤ p^2 := by rw [pow_two]; exact Nat.mul_le_mul_right p hp3
  have h3 : 3*p^2 ≤ p^3 := by
    rw [show p^3 = p*p^2 by rw [pow_succ' p 2]]
    exact Nat.mul_le_mul_right _ hp3
  have h4 : 3*p^3 ≤ p^4 := by
    rw [show p^4 = p*p^3 by rw [pow_succ' p 3]]
    exact Nat.mul_le_mul_right _ hp3
  unfold K
  omega

theorem first (hp : p.Prime) (hp3 : 3 ≤ p) :
    padicValNat p ((K p).choose (j₁ p)) = 1 := by
  obtain ⟨h2,h3,_,hn,hn'⟩ := sizes hp3
  let b := p^3-p^2
  have hab : j₁ p + b = K p := by unfold j₁ b K; omega
  have ha : j₁ p < p^3 := by unfold j₁; omega
  have hb : b < p^3 := by unfold b; omega
  have ha₁ : j₁ p % p = 1 := by
    apply mod_of_split (q := p^2-1) (by omega)
    rw [Nat.mul_sub_right_distrib, Nat.one_mul, ← pow_succ p 2, show (2+1 : ℕ) = 3 by rfl]
    unfold j₁
    omega
  have hb₁ : b % p = 0 := by
    apply mod_of_split (q := p^2-p) (by omega)
    rw [Nat.mul_sub_right_distrib, ← pow_succ p 2, ← pow_two p, show (2+1 : ℕ) = 3 by rfl, Nat.add_zero]
  have ha₂ : j₁ p % p^2 = p^2-p+1 := by
    apply mod_of_split (q := p-1) (by omega)
    rw [Nat.mul_sub_right_distrib, Nat.one_mul, ← pow_succ' p 2, show (2+1 : ℕ) = 3 by rfl]
    unfold j₁
    omega
  have hb₂ : b % p^2 = 0 := by
    apply mod_of_split (q := p-1) (by omega)
    rw [Nat.mul_sub_right_distrib, Nat.one_mul, ← pow_succ' p 2, show (2+1 : ℕ) = 3 by rfl, Nat.add_zero]
  rw [count hp hab ha hb hn hn' (by omega), if_neg (by omega)]

theorem second (hp : p.Prime) (hp3 : 3 ≤ p) :
    padicValNat p ((K p).choose (j₂ p)) = 2 := by
  obtain ⟨h2,h3,_,hn,hn'⟩ := sizes hp3
  let b := p^3-p^2+(p-1)
  have hab : j₂ p + b = K p := by unfold j₂ b K; omega
  have ha : j₂ p < p^3 := by unfold j₂; omega
  have hb : b < p^3 := by unfold b; omega
  have ha₁ : j₂ p % p = 2 := by
    apply mod_of_split (q := p^2-2) (by omega)
    rw [Nat.mul_sub_right_distrib, ← pow_succ p 2, show (2+1 : ℕ) = 3 by rfl]
    unfold j₂
    omega
  have hb₁ : b % p = p-1 := by
    apply mod_of_split (q := p^2-p) (by omega)
    rw [Nat.mul_sub_right_distrib, ← pow_succ p 2, ← pow_two p, show (2+1 : ℕ) = 3 by rfl]
  have ha₂ : j₂ p % p^2 = p^2-2*p+2 := by
    apply mod_of_split (q := p-1) (by omega)
    rw [Nat.mul_sub_right_distrib, Nat.one_mul, ← pow_succ' p 2, show (2+1 : ℕ) = 3 by rfl]
    unfold j₂
    omega
  have hb₂ : b % p^2 = p-1 := by
    apply mod_of_split (q := p-1) (by omega)
    rw [Nat.mul_sub_right_distrib, Nat.one_mul, ← pow_succ' p 2, show (2+1 : ℕ) = 3 by rfl]
  rw [count hp hab ha hb hn hn' (by omega), if_pos (by omega)]

theorem residues (hp : p.Prime) (hp3 : 3 ≤ p) :
    (((K p).choose (j₁ p) / p : ℕ) : ZMod p) ≠
      (((K p).choose (j₂ p) / p : ℕ) : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨_,_,_,hn,_⟩ := sizes hp3
  have ha : (K p).choose (j₁ p) ≠ 0 := Nat.choose_ne_zero (by unfold j₁; omega)
  have hb : (K p).choose (j₂ p) ≠ 0 := Nat.choose_ne_zero (by unfold j₂; omega)
  have h₁ := first hp hp3
  have h₂ := second hp hp3
  have hna : ¬p^2 ∣ (K p).choose (j₁ p) := by rw [padicValNat_dvd_iff_le ha]; omega
  have hda : p ∣ (K p).choose (j₁ p) := dvd_of_one_le_padicValNat h₁.ge
  have hdb : p^2 ∣ (K p).choose (j₂ p) := by rw [padicValNat_dvd_iff_le hb]; omega
  have hbzero : (((K p).choose (j₂ p) / p : ℕ) : ZMod p) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    obtain ⟨k,hk⟩ := hdb
    rw [hk, pow_two, Nat.mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    exact dvd_mul_right _ _
  rw [hbzero, ne_eq, ZMod.natCast_eq_zero_iff]
  intro h
  apply hna
  rw [pow_two]
  exact Nat.mul_div_cancel' hda ▸ Nat.mul_dvd_mul_left p h

#print axioms first
#print axioms second
#print axioms residues

end GrossCrossings.Directional.LensTwoCarries47
