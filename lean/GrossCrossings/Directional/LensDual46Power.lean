import GrossCrossings.Directional.LensDual46Reverse
import GrossCrossings.Directional.LensDirect46Bridge
import GrossCrossings.Directional.LensDenom31

/-! # A finite auxiliary power in the full localized test

Repeated application of Pascal's identity proves the required negative
binomial congruence, without a formal-power-series assumption. -/

namespace GrossCrossings.Directional.LensDual46

open Finset LensData46 LensDirect46 LensOpt46

variable {p A d Q L M : ℕ}

/-- Reduce the upper index by q, one step at a time. -/
private theorem pascal_down {a : ℤ} {m : ℕ}
    (hz : ∀ k : ℕ, k < m → a ∣ (M.choose (k+1) : ℤ))
    {q : ℕ} (hq : q ≤ M) {k : ℕ} (hk : k ≤ m) :
    a ∣ ((M-q).choose k : ℤ) - (-1:ℤ)^k * ((q+k-1).choose k : ℤ) := by
  induction q generalizing k with
  | zero =>
      cases k with
      | zero => simp
      | succ k =>
          simpa only [Nat.sub_zero, zero_add, Nat.succ_sub_one,
            Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), Nat.cast_zero,
            mul_zero, sub_zero] using (hz k (by omega))
  | succ q ih =>
      induction k with
      | zero => simp
      | succ k ihk =>
          have hprev := ih (by omega) hk
          have hlow := ihk (by omega)
          rw [show M-q = M-(q+1)+1 by omega, Nat.choose_succ_succ', Nat.cast_add,
            show q+k.succ-1 = q+k by omega] at hprev
          rw [show q.succ+k-1 = q+k by omega] at hlow
          rw [show q.succ+k.succ-1 = q+k+1 by omega, Nat.choose_succ_succ', Nat.cast_add]
          convert dvd_sub hprev hlow using 1 <;> try rfl
          rw [pow_succ]
          ring

private theorem binom_dvd (hp : p.Prime) {m e : ℕ} (hm : m < p^L)
    (he : e + Nat.log p m ≤ L) (k : ℕ) (hk : k < m) :
    (p:ℤ)^e ∣ ((p^L).choose (k+1) : ℤ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hval := LensDenom31.choose_val_add (show k < p^L by omega)
  have hv : padicValNat p (k+1) ≤ Nat.log p m :=
    (padicValNat_le_nat_log _).trans (Nat.log_mono_right hk)
  rw [← Nat.cast_pow, Int.natCast_dvd_natCast]
  exact dvd_trans (pow_dvd_pow p (show e ≤ padicValNat p ((p^L).choose (k+1)) by omega))
    pow_padicValNat_dvd

theorem phi_power (hp : p.Prime) (hp3 : 3 ≤ p) (hd : d < Q-1)
    (hM : Q ≤ p^L) (hL : 1+d/(p*(p-1)) + Nat.log p (Q-1) ≤ L)
    (i : Fin (d+1)) :
    (p:ℤ)^(1+d/(p*(p-1))) ∣
      phi p i (F d Q (p^L-Q)) - (-1:ℤ)^(Q-1-i.val) * phi p i (revVec d Q) := by
  have hw : (-1:ℤ)^(p-1) = 1 := by
    obtain ⟨s,hs⟩ := hp.odd_of_ne_two (by omega)
    rw [show p-1 = 2*s by omega, pow_mul]
    simp
  rw [phi_apply hp.one_lt, phi_apply hp.one_lt, Finset.mul_sum, ← sum_sub_distrib]
  apply dvd_sum
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have hs := (Nat.mul_le_mul_left (p-1) hj').trans (t_le p i.val)
  let k := Q-1-(prev i ((p-1)*j)).val
  have hk : k ≤ Q-1 := Nat.sub_le _ _
  have hstep : k = Q-1-i.val+(p-1)*j := by simp only [k,prev]; omega
  have hsign : (-1:ℤ)^k = (-1:ℤ)^(Q-1-i.val) := by
    rw [hstep,pow_add,pow_mul,hw,one_pow,mul_one]
  have ha := pascal_down (binom_dvd hp (show Q-1 < p^L by omega) hL) hM hk
  rw [hsign] at ha
  let b := (-1:ℤ)^j * ((t p i.val).choose j:ℤ)
  have heq : B Q ((prev i ((p-1)*j)).val+1) = (Q+k-1).choose k := by
    unfold B k
    congr 1 <;> omega
  change _ ∣ b * ((p^L-Q).choose k : ℤ) -
    (-1:ℤ)^(Q-1-i.val) * (b * (B Q ((prev i ((p-1)*j)).val+1):ℤ))
  rw [heq, mul_left_comm, ← mul_sub]
  exact dvd_mul_of_dvd_right ha b

private theorem dvd_sign_iff (a x y : ℤ) (r : ℕ) (h : a ∣ x - (-1:ℤ)^r * y) :
    a ∣ x ↔ a ∣ y := by
  constructor
  · intro hx
    have h' := dvd_mul_of_dvd_right (dvd_sub hx h) ((-1:ℤ)^r)
    rw [sub_sub_cancel, ← mul_assoc, ← mul_pow] at h'
    simpa using h'
  · intro hy
    simpa only [sub_add_cancel] using dvd_add h (dvd_mul_of_dvd_right hy ((-1:ℤ)^r))

/-- The auxiliary finite binomial vector gives the full test, row by row. -/
theorem detected_power_iff (hp : p.Prime) (hp3 : 3 ≤ p) (hd : d < p^A-1)
    (hM : p^A ≤ p^L) (hL : 1+d/(p*(p-1)) + Nat.log p (p^A-1) ≤ L) :
    detected hp (F d (p^A) (p^L-p^A)) ↔ full p A d := by
  rw [← detected_revVec_iff hp, detected, detected, not_local_span_iff hp, not_local_span_iff hp]
  refine exists_congr fun i => not_congr (dvd_sign_iff _ _ _ (p^A-1-i.val) ?_)
  refine dvd_trans (pow_dvd_pow _ ?_) (phi_power hp hp3 hd hM hL i)
  have h : i.val/(p*(p-1)) ≤ d/(p*(p-1)) := Nat.div_le_div_right (by omega)
  omega

/-- A single auxiliary power works simultaneously at all admissible d. -/
theorem power_last (hp : p.Prime) (hp3 : 3 ≤ p) (hA : 7 ≤ A)
    (hM : p^A ≤ p^L) (hL : 1+(p^A-2)/(p*(p-1)) + Nat.log p (p^A-1) ≤ L) :
    IsGreatest {N : ℕ | ∃ d : ℕ, d < p^A - 1 ∧ N+d+2 = 2*p^A ∧
      detected hp (F d (p^A) (p^L-p^A))} (2*p^A-2-cut p A) := by
  have he (d : ℕ) (hd : d < p^A-1) :
      detected hp (F d (p^A) (p^L-p^A)) ↔ detected hp (revVec d (p^A)) := by
    rw [detected_power_iff hp hp3 hd hM, detected_revVec_iff hp]
    have h : d/(p*(p-1)) ≤ (p^A-2)/(p*(p-1)) := Nat.div_le_div_right (by omega)
    omega
  obtain ⟨⟨d,hd,hn,hdet⟩,hmax⟩ := revVec_last hp hp3 hA
  constructor
  · exact ⟨d,hd,hn,(he d hd).mpr hdet⟩
  · rintro N ⟨d,hd,hn,hdet⟩
    exact hmax ⟨d,hd,hn,(he d hd).mp hdet⟩

#print axioms phi_power
#print axioms detected_power_iff
#print axioms power_last

end GrossCrossings.Directional.LensDual46
