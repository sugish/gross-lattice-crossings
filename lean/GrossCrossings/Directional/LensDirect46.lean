import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The finite binomial row at the special exponents

The coefficients below are ordinary binomial coefficients. The argument
uses Kummer's theorem on the row N directly. It makes no identification
of the alternating sum with a topological obstruction.
-/

namespace GrossCrossings.Directional.LensDirect46

open Finset

variable {p h s H Q N j : ℕ}

private theorem residue {m Q x : ℕ} (hm : m ∣ Q) (hx : x < Q) :
    m ≤ x % m + (Q-x) := by
  apply Nat.le_of_dvd (by omega)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod, Nat.add_sub_of_le hx.le,
    Nat.mod_eq_zero_of_dvd hm]

private theorem multiple {m x y : ℕ} (hn : m ∣ x+y) (hx : ¬ m ∣ x) :
    m ≤ x % m + y % m := by
  rw [Nat.dvd_iff_mod_eq_zero] at hx
  apply Nat.le_of_dvd (by omega)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod, Nat.add_mod_mod]
  exact Nat.mod_eq_zero_of_dvd hn

/-- The only term whose coefficient has valuation exactly s is j=0.
All the other terms have an additional carry at p^(h−1). -/
theorem row (hp : p.Prime) (hh : 2 ≤ h) (hH : H = p^(h-1))
    (hQ : Q = p^(s+h)) (hN : N+(p+1)*H = 2*Q) (hj : j < H) :
    let v := (N.choose (Q-H-(p-1)*j)).factorization p
    s ≤ v ∧ (j = 0 → v = s) ∧ (j ≠ 0 → s+1 ≤ v) := by
  let x := Q-H-(p-1)*j
  let y := Q-p*H+(p-1)*j
  have hpH : p^h = p*H := by
    rw [hH, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ h by omega)]
  have hdQ : p^h ∣ Q := hQ.symm ▸ pow_dvd_pow p (by omega)
  have hg : p*H ≤ Q := by
    rw [← hpH, hQ]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  have hb : (p-1)*j ≤ (p-1)*H := Nat.mul_le_mul_left _ hj.le
  rw [Nat.sub_mul p 1 H, one_mul] at hb
  have hHp : H ≤ p*H := Nat.le_mul_of_pos_left _ hp.pos
  have hpos := hp.two_le
  rw [Nat.succ_mul p H] at hN
  have hx : x < Q := by unfold x; omega
  have hy : y < Q := by unfold y; omega
  have hxy : x + y = N := by unfold x y; omega
  have htop : Nat.log p (x+y) < s+h+1 := by
    apply Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero _)
    rw [pow_succ, ← hQ]
    have := Nat.mul_le_mul_left Q hp.two_le
    omega
  change s ≤ (N.choose x).factorization p ∧
    (j = 0 → (N.choose x).factorization p = s) ∧
    (j ≠ 0 → s+1 ≤ (N.choose x).factorization p)
  rw [← hxy, Nat.factorization_choose hp (Nat.le_add_right x y) htop,
      Nat.add_sub_cancel_left]
  let T := (Ico 1 (s+h+1)).filter fun a => p^a ≤ x % p^a + y % p^a
  let S := Ico (h+1) (s+h+1)
  have hs : S.card = s := by unfold S; rw [Nat.card_Ico]; omega
  have hst : S ⊆ T := by
    intro a ha
    obtain ⟨hl,hr⟩ := mem_Ico.mp ha
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,hr⟩, ?_⟩
    have haQ : p^a ∣ Q := by rw [hQ]; exact pow_dvd_pow p (by omega)
    have he := residue haQ hx
    have hf := residue haQ hy
    have hsize : p*H+H ≤ p^a := by
      apply le_trans _ (Nat.pow_le_pow_right hp.pos hl)
      rw [pow_succ,hpH]
      have := Nat.mul_le_mul_left (p*H) hpos
      omega
    omega
  refine ⟨hs.ge.trans (card_le_card hst), ?_, ?_⟩
  · intro hz
    have hdy : p^h ∣ y := by
      unfold y
      rw [hz, mul_zero, add_zero, ← hpH]
      exact Nat.dvd_sub hdQ (dvd_refl _)
    have hts : T ⊆ S := by
      intro a ha
      obtain ⟨hr,he⟩ := mem_filter.mp ha
      refine mem_Ico.mpr ⟨?_, (mem_Ico.mp hr).2⟩
      by_contra! halt
      have hday := (pow_dvd_pow p (show a ≤ h by omega)).trans hdy
      rw [Nat.mod_eq_zero_of_dvd hday, add_zero] at he
      exact (Nat.mod_lt _ (Nat.pow_pos hp.pos)).not_ge he
    exact (congrArg Finset.card (Finset.Subset.antisymm hts hst)).trans hs
  · intro hne
    have hd : H ∣ Q := by
      rw [hH]
      exact (pow_dvd_pow p (Nat.sub_le h 1)).trans hdQ
    have hdN : H ∣ x+y := by
      rw [hxy]
      apply (Nat.dvd_add_iff_left (dvd_add (dvd_mul_left H p) (dvd_refl H))).mpr
      rw [hN]
      exact dvd_mul_of_dvd_right hd _
    have hnx : ¬ H ∣ x := by
      intro hdv
      have hc : (p-1).Coprime H := by
        rw [hH]
        exact hp.coprime_pow_of_not_dvd (fun hbad =>
          (Nat.le_of_dvd (by omega : 0 < p-1) hbad).not_gt (by omega))
      have h₁ : H ∣ (p-1)*j := by
        apply (Nat.dvd_sub_iff_right (show (p-1)*j ≤ Q-H by omega)
          (Nat.dvd_sub hd (dvd_refl _))).mp
        exact hdv
      exact hj.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (hc.symm.dvd_of_dvd_mul_left h₁))
    have hex : h-1 ∈ T := by
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
      rw [← hH]
      exact multiple hdN hnx
    have hlt : S ⊂ T := by
      refine ⟨hst, ?_⟩
      intro he
      have := (mem_Ico.mp (he hex)).1
      omega
    have hcard := card_lt_card hlt
    rw [hs] at hcard
    exact hcard

def term (p H Q N j : ℕ) : ℤ :=
  (-1 : ℤ)^j * ((H-1).choose j : ℤ) * (N.choose (Q-H-(p-1)*j) : ℤ)

def total (p H Q N : ℕ) : ℤ := ∑ j ∈ range H, term p H Q N j

/-- The direct alternating coefficient has exact valuation s. -/
theorem direct (hp : p.Prime) (hh : 2 ≤ h) (hH : H = p^(h-1))
    (hQ : Q = p^(s+h)) (hN : N+(p+1)*H = 2*Q) :
    (p:ℤ)^s ∣ total p H Q N ∧ ¬ (p:ℤ)^(s+1) ∣ total p H Q N := by
  have h0 : 0 < H := by rw [hH]; exact Nat.pow_pos hp.pos
  have hpH : p^h = p*H := by
    rw [hH, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ h by omega)]
  have hg : p*H ≤ Q := by
    rw [← hpH, hQ]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  have hx : H ≤ p*H := Nat.le_mul_of_pos_left _ hp.pos
  have hn : N + (p*H+H) = 2*Q := by rw [Nat.succ_mul p H] at hN; exact hN
  have hd {i j : ℕ} : (p:ℤ)^i ∣ (N.choose (Q-H-(p-1)*j) : ℤ) ↔
       i ≤ (N.choose (Q-H-(p-1)*j)).factorization p := by
    rw [← Nat.cast_pow, Int.natCast_dvd_natCast,
       hp.pow_dvd_iff_le_factorization (Nat.choose_pos (by omega)).ne']
  constructor
  · apply dvd_sum
    intro j hj
    have hr := (row hp hh hH hQ hN (mem_range.mp hj)).1
    exact dvd_mul_of_dvd_right (hd.mpr hr) _
  · have htail : (p:ℤ)^(s+1) ∣ ∑ j ∈ (range H).erase 0, term p H Q N j := by
      apply dvd_sum
      intro j hj
      obtain ⟨hne,hm⟩ := mem_erase.mp hj
      have hr := (row hp hh hH hQ hN (mem_range.mp hm)).2.2 hne
      exact dvd_mul_of_dvd_right (hd.mpr hr) _
    rw [total, ← add_sum_erase (range H) (term p H Q N) (mem_range.mpr h0),
        dvd_add_left htail]
    have hhead := (row hp hh hH hQ hN h0).2.1 rfl
    rw [term, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, one_mul, hd, hhead]
    omega

#print axioms row
#print axioms direct

end GrossCrossings.Directional.LensDirect46
