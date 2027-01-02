import GrossCrossings.Directional.LensDirect46LowTest

/-! # The first three exponents

At A = 0, 1, 2 the reflected threshold is exactly Q-1. Hence none
of these cases yields a witness with d strictly below Q-1.
-/

namespace GrossCrossings.Directional.LensDirect46.Low

open Finset LensData46 LensSpecial46 LensOpt46

variable {p A d : ℕ}

private theorem one_term (p Q i : ℕ) (ht : t p i = 0) (he : Q = i+1) :
    (∑ j ∈ range (t p i+1), (-1 : ℤ)^j * ((t p i).choose j : ℤ) *
      (B Q (R p i j) : ℤ)) = 1 := by
  simp [ht, R, B, he]

private theorem two_term (hp : p.Prime) :
    ¬ (p:ℤ)^2 ∣ C p 2 (p*(p-1)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hw := hp.one_lt
  have hl : (0:ℕ) < p-1 := by omega
  obtain ⟨ht,hR⟩ := formula (k := 1) hp hl.le
    (show p*(p-1) = p*(p-1)*1+0 by simp)
  rw [Nat.mul_one] at ht
  have hr (j : ℕ) : R p (p*(p-1)) j = p+(p-1)*j := by
    rw [hR, Nat.mul_one, Nat.add_zero, Nat.sub_add_cancel hp.pos]
  have hsq : p < p^2 := by
    rw [pow_two]
    have := Nat.mul_le_mul_left p hp.two_le
    omega
  have hlast : ¬ (p:ℤ)^2 ∣ (B (p^2) p : ℤ) := by
    rw [B_dvd_iff hp hp.pos hsq, padicValNat.self hp.one_lt]
    omega
  let T (j : ℕ) := (-1 : ℤ)^j * ((t p (p*(p-1))).choose j : ℤ) *
    (B (p^2) (R p (p*(p-1)) j) : ℤ)
  have htail : (p:ℤ)^2 ∣ ∑ j ∈ (range (t p (p*(p-1))+1)).erase 0, T j := by
    apply dvd_sum
    intro j hj
    obtain ⟨hn,hj'⟩ := mem_erase.mp hj
    have hj'' := Nat.le_of_lt_succ (mem_range.mp hj')
    obtain ⟨h₁,h₂⟩ := R_bounds p (p*(p-1)) hj''
    have hg : p*(p-1)+1 < p^2 := by
      rw [Nat.mul_sub, Nat.mul_one, pow_two]
      have := Nat.le_mul_of_pos_left p hp.pos
      omega
    have hn' : ¬p ∣ R p (p*(p-1)) j := by
      rw [hr]
      intro hd
      have he : p ∣ (p-1)*j := (Nat.dvd_add_iff_right (dvd_refl p)).mpr hd
      have hu := (hp.dvd_mul.mp he).resolve_left
        (show ¬ p ∣ p-1 from fun h => (Nat.le_of_dvd hl h).not_gt (by omega))
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hu
      omega
    apply dvd_mul_of_dvd_right
    rw [B_dvd_iff hp h₁ (h₂.trans_lt hg), padicValNat.eq_zero_of_not_dvd hn']
  change ¬ (p:ℤ)^2 ∣ ∑ j ∈ range (t p (p*(p-1))+1), T j
  rw [← add_sum_erase _ T (mem_range.mpr (Nat.succ_pos _)), dvd_add_left htail]
  simpa only [T,hr,pow_zero,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.mul_zero,
    Nat.add_zero] using hlast

theorem tiny_cut (hp : p.Prime) (hA : A ≤ 2) : cut p A = p^A-1 := by
  have h₀ : e p 0 = 0 := by simp [e]
  have h₁ : e p 1 = 1 := low_e hp le_rfl hp.pos
  rcases (show A = 0 ∨ A = 1 ∨ A = 2 by omega) with rfl|rfl|rfl
  · have hk : K p 0 = 0 := le_antisymm (K_min (by omega)) (Nat.zero_le _)
    simp [cut,gamma,hk]
  · have hk : K p 1 = 0 := le_antisymm (K_min (by omega)) (Nat.zero_le _)
    simp [cut,gamma,hk,h₀]
  · have hk : K p 2 = 1 := by
      have hle : K p 2 ≤ 1 := K_min (by omega)
      have hs := K_spec p 2
      by_contra! he
      rw [show K p 2 = 0 by omega, h₀] at hs
      omega
    simp [cut,gamma,hk,h₁]

private theorem tiny_head (hp : p.Prime) (hA : A ≤ 2) (hd : p^A-1 ≤ d) :
    LensData46.head p A d := by
  have hw := hp.one_lt
  have ht := mul_gt hp
  rcases (show A = 0 ∨ A = 1 ∨ A = 2 by omega) with rfl|rfl|rfl
  · refine ⟨0,by simp,?_⟩
    have hc : C p 0 0 = 1 := one_term p (p^0) 0 (by simp [t]) (by simp)
    rw [hc,Nat.zero_div,zero_add,pow_one]
    exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one
  · rw [pow_one] at hd
    have ha : t p (p-1) = 0 := by rw [t,Nat.div_self (by omega : 0 < p-1)]; simp
    have hc : C p 1 (p-1) = 1 := one_term p (p^1) _ ha (by rw [pow_one]; omega)
    refine ⟨p-1, ?_, ?_⟩
    · rw [Nat.div_eq_of_lt (by omega : p-1 < p)]
      omega
    · rw [hc,Nat.div_eq_of_lt ht,zero_add,pow_one]
      exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one
  · refine ⟨p*(p-1), ?_, ?_⟩
    · rw [Nat.mul_div_cancel_left _ hp.pos]
      have h := width hp 1
      simp only [Nat.mul_one] at h
      omega
    · rw [Nat.div_self (by omega : 0 < p*(p-1))]
      exact two_term hp

theorem tiny (hp : p.Prime) (hA : A ≤ 2) (d : ℕ) :
    (initial p A d ↔ cut p A ≤ d) ∧
    (LensData46.full p A d ↔ cut p A ≤ d) := by
  have hl : LensData46.full p A d → p^A-1 ≤ d := by
    rintro ⟨i,hi,hn⟩
    by_contra! hd
    have hpow := Nat.pow_le_pow_right hp.pos hA
    have h₁ := hp.one_lt
    have h₂ := mul_gt hp
    have hm : min (i/(p*(p-1))) ((d-i)/(p-1)) = 0 := by
      by_contra! hne
      obtain ⟨ha,hb⟩ := le_min_iff.mp
        (show 1 ≤ min (i/(p*(p-1))) ((d-i)/(p-1)) from Nat.pos_of_ne_zero hne)
      have hia := (Nat.le_div_iff_mul_le (show 0 < p*(p-1) by omega)).mp ha
      have hib := (Nat.le_div_iff_mul_le (show 0 < p-1 by omega)).mp hb
      have h := width hp 1
      simp only [Nat.mul_one] at h
      omega
    apply hn
    rw [hm]
    exact C_dvd hp (show i+1 < p^A by omega) (by omega) le_rfl
  rw [tiny_cut hp hA,initial_iff_head hp.pos]
  have hu := tiny_head (d := d) hp hA
  exact ⟨⟨fun h => hl (LensThreshold46.head_full h),hu⟩,
    ⟨hl,fun h => LensThreshold46.head_full (hu h)⟩⟩

#print axioms tiny

end GrossCrossings.Directional.LensDirect46.Low
