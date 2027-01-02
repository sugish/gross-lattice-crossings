import GrossCrossings.Directional.LensOpt46
import Mathlib.Tactic.Linarith

/-! # Explicit exponents realizing prescribed digit corrections

Write `l` for the number of low digits equal to `p-1` (one less than
the parameter in the shifted-coefficient calculation). All results concern
the arithmetic threshold, with no assumption on the topology.
-/

namespace GrossCrossings.Directional.LensCluster46

open LensData46 LensOpt46

variable {p n v l A : ℕ}

def mass (p n : ℕ) := (p.digits n).sum

@[simp] theorem mass_zero (p : ℕ) : mass p 0 = 0 := by simp [mass]

theorem mass_step (hp : 1 < p) (n : ℕ) :
    mass p n = n % p + mass p (n / p) := by
  by_cases hn : n = 0
  · simp [hn]
  unfold mass
  rw [Nat.digits_eq_cons_digits_div hp hn, List.sum_cons]

theorem mass_le (hp : 1 < p) (hn : n < p^l) : mass p n ≤ (p-1)*l := by
  induction l generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    simp [show n = 0 by omega]
  | succ l ih =>
    rw [pow_succ] at hn
    have hs := ih ((Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr hn)
    have hm := Nat.mod_lt n (by omega : 0 < p)
    rw [mass_step hp, Nat.mul_succ]
    omega

theorem mass_rep (hp : 1 < p) (l : ℕ) : mass p (p^l-1) = (p-1)*l := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hpow : 0 < p^l := Nat.pow_pos (by omega)
    have he : p^(l+1)-1 = p-1 + p*(p^l-1) := by
      rw [pow_succ', Nat.mul_sub, Nat.mul_one]
      have := Nat.mul_le_mul_left p hpow
      omega
    rw [he, mass_step hp, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega),
      Nat.mod_eq_of_lt (show p-1 < p by omega), Nat.div_eq_of_lt (show p-1 < p by omega),
      Nat.zero_add, ih, Nat.mul_succ, Nat.add_comm]

theorem mass_concat (hp : 1 < p) (hn : n < p^v) (c : ℕ) :
    mass p (n + p^v*c) = mass p n + mass p c := by
  induction v generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    simp [show n = 0 by omega]
  | succ v ih =>
    rw [pow_succ] at hn
    have hs := ih ((Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr hn)
    rw [pow_succ', Nat.mul_assoc, mass_step hp, Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ (by omega), hs, ← Nat.add_assoc, ← mass_step hp]

theorem e_small (hp : p.Prime) (hn : (p-1)*n < p^l) : e p n ≤ l := by
  have := hp.two_le
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
  rw [e_mul hp]
  exact mass_le hp.one_lt hn

theorem e_lt_pow (hp : p.Prime) (hn : n < p^v) : e p n ≤ v+1 := by
  apply e_small hp
  rw [pow_succ']
  exact lt_of_le_of_lt (Nat.mul_le_mul_right n (Nat.sub_le p 1))
    (Nat.mul_lt_mul_of_pos_left hn hp.pos)

theorem e_shift (hp : p.Prime) (hn : (p-1)*n < p^v) :
    e p (p^v+n) = e p n + 1 := by
  have := hp.two_le
  apply Nat.eq_of_mul_eq_mul_left (show 0 < p-1 by omega)
  rw [e_mul hp, Nat.mul_add (p-1) (e p n), Nat.mul_one, e_mul hp, Nat.mul_add,
    Nat.mul_comm (p-1) (p^v), Nat.add_comm (p^v*(p-1))]
  have hw : mass p (p-1) = p-1 := by
    rw [mass, Nat.digits_of_lt _ _ (by omega) (by omega)]
    simp
  exact (mass_concat hp.one_lt hn (p-1)).trans (by rw [hw]; rfl)

def rep (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | l+1 => rep p l + p^l

theorem rep_id (hp : 1 < p) (l : ℕ) : (p-1)*rep p l + 1 = p^l := by
  induction l with
  | zero => simp [rep]
  | succ l ih =>
    rw [rep, Nat.mul_add, Nat.sub_mul p 1 (p^l), Nat.one_mul, pow_succ']
    have := Nat.mul_le_mul_right (p^l) (show 1 ≤ p by omega)
    omega

theorem rep_div (hp : 1 < p) (l : ℕ) : rep p l = (p^l-1)/(p-1) := by
  have he : p^l-1 = (p-1)*rep p l := by have := rep_id hp l; omega
  rw [he, Nat.mul_div_cancel_left _ (show 0 < p-1 by omega)]

theorem e_rep (hp : p.Prime) (l : ℕ) : e p (rep p l) = l := by
  have := hp.two_le
  apply Nat.eq_of_mul_eq_mul_left (show 0 < p-1 by omega)
  rw [e_mul hp, show (p-1)*rep p l = p^l-1 by have := rep_id hp.one_lt l; omega]
  exact mass_rep hp.one_lt l

def expo (p v l : ℕ) := p^v + rep p l + l + 2

theorem e_peak (hp : p.Prime) (hl : l ≤ v) :
    e p (p^v + rep p l) = l+1 := by
  have h : (p-1)*rep p l < p^v :=
    lt_of_lt_of_le (by have := rep_id hp.one_lt l; omega : (p-1)*rep p l < p^l)
      (Nat.pow_le_pow_right hp.pos hl)
  rw [e_shift hp h, e_rep hp]

theorem K_peak (hp : p.Prime) (hl : l ≤ v) (hv : v ≤ rep p l + l) :
    K p (expo p v l) = p^v + rep p l := by
  apply Nat.le_antisymm
  · apply K_min
    rw [e_peak hp hl, expo]
    omega
  · have hs := K_spec p (expo p v l)
    let k := K p (expo p v l)
    change expo p v l ≤ k + e p k + 1 at hs
    unfold expo at hs
    by_contra! hx
    change k < p^v+rep p l at hx
    by_cases h : k < p^v
    · have := e_lt_pow hp h
      omega
    · let b := k - p^v
      have he : k = p^v+b := by unfold b; omega
      have hb : b < rep p l := by omega
      have hs' : (p-1)*b < p^l := by
        have := rep_id hp.one_lt l
        have := Nat.mul_le_mul_left (p-1) hb.le
        omega
      have eb := e_small hp hs'
      have hshift := e_shift hp (hs'.trans_le (Nat.pow_le_pow_right hp.pos hl))
      rw [he] at hs
      omega

theorem gamma_peak (hp : p.Prime) (hl : l ≤ v) (hv : v ≤ rep p l + l) :
    gamma p (expo p v l) = 1 := by
  unfold gamma
  rw [K_peak hp hl hv, e_peak hp hl, expo]
  omega

theorem cut_peak (hp : p.Prime) (hl : l ≤ v) (hv : v ≤ rep p l + l) :
    cut p (expo p v l) = (p^2-1)*(p^v + rep p l)+(p-1) := by
  rw [cut, K_peak hp hl hv, gamma_peak hp hl hv, Nat.mul_one]

theorem log_expo (hp3 : 3 ≤ p) (hl : l ≤ v) (hv : 1 ≤ v) :
    Nat.log p (expo p v l) = v := by
  have hp : 1 < p := by omega
  have hr := (rep_id hp l).le.trans (Nat.pow_le_pow_right (by omega) hl)
  have hle := Nat.mul_le_mul_right (rep p l) (show 1 ≤ p-1 by omega)
  have hv' : v+2 ≤ p^v := by
    clear hl hr hle
    induction v, hv using Nat.le_induction with
    | base => simpa using hp3
    | succ v _ ih =>
      rw [pow_succ]
      have := Nat.mul_le_mul_left (p^v) hp3
      omega
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · unfold expo
    omega
  · unfold expo
    rw [pow_succ]
    have := Nat.mul_le_mul_left (p^v) hp3
    omega

#print axioms cut_peak
#print axioms log_expo

end GrossCrossings.Directional.LensCluster46
