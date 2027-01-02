import Mathlib.Data.Nat.Choose.Factorization

/-! # A lower bound on the whole finite binomial row, with one extra carry

For k and N-k below Q, each power from p^(h+1) through Q contributes
a carry. If H does not divide k, there is also a carry at H.
-/

namespace GrossCrossings.Directional.LensDirect46

open Finset

variable {p h s H Q N X : ℕ}

private theorem deficit {m : ℕ} (hm : m ∣ Q) (hx : X < Q) :
    m ≤ X % m + (Q-X) := by
  apply Nat.le_of_dvd (by omega)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod, Nat.add_sub_of_le hx.le,
    Nat.mod_eq_zero_of_dvd hm]

theorem carry_row (hp : p.Prime) (hh : 2 ≤ h) (hH : H = p^(h-1))
    (hQ : Q = p^(s+h)) (hN : N+(p+1)*H = 2*Q)
    (hx : X < Q) (hy : N-X < Q) (hk : X ≤ N) :
    p^s ∣ N.choose X ∧ (¬ H ∣ X → p^(s+1) ∣ N.choose X) := by
  have hpH : p^h = p*H := by
    rw [hH, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ h by omega)]
  rw [Nat.succ_mul] at hN
  have htop : Nat.log p N < s+h+1 := by
    apply Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero _)
    rw [pow_succ, ← hQ]
    have := Nat.mul_le_mul_left Q hp.two_le
    omega
  simp only [hp.pow_dvd_iff_le_factorization (Nat.choose_pos hk).ne',
      Nat.factorization_choose hp hk htop]
  let T := (Ico 1 (s+h+1)).filter fun a => p^a ≤ X % p^a + (N-X) % p^a
  let S := Ico (h+1) (s+h+1)
  have hs : S.card = s := by unfold S; rw [Nat.card_Ico]; omega
  have hst : S ⊆ T := by
    intro a ha
    obtain ⟨hl,hr⟩ := mem_Ico.mp ha
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,hr⟩, ?_⟩
    have haQ : p^a ∣ Q := by rw [hQ]; exact pow_dvd_pow p (by omega)
    have he := deficit haQ hx
    have hf := deficit haQ hy
    have hsize : p*H+H ≤ p^a := by
      apply le_trans _ (Nat.pow_le_pow_right hp.pos hl)
      rw [pow_succ,hpH]
      have := Nat.mul_le_mul_left (p*H) hp.two_le
      have := Nat.le_mul_of_pos_left H hp.pos
      omega
    omega
  refine ⟨hs.ge.trans (card_le_card hst), ?_⟩
  intro hne
  have hdQ : H ∣ Q := by rw [hH,hQ]; exact pow_dvd_pow p (by omega)
  have hdN : H ∣ N := by
    apply (Nat.dvd_add_iff_left (dvd_add (dvd_mul_left H p) (dvd_refl H))).mpr
    rw [hN]
    exact dvd_mul_of_dvd_right hdQ _
  have hex : h-1 ∈ T := by
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    rw [← hH]
    rw [Nat.dvd_iff_mod_eq_zero] at hne
    apply Nat.le_of_dvd (by omega)
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_sub_of_le hk]
    exact Nat.mod_eq_zero_of_dvd hdN
  have hlt : S ⊂ T := by
    refine ⟨hst, ?_⟩
    intro he
    have := (mem_Ico.mp (he hex)).1
    omega
  have hcard := card_lt_card hlt
  rw [hs] at hcard
  exact hcard

#print axioms carry_row

end GrossCrossings.Directional.LensDirect46
