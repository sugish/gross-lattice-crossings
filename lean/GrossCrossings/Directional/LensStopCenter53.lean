import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! # The surviving strip of the central binomial expansion

Write Q = p^A and P = p^(A−1). Among the terms of (x+y)^(2(Q−P))
with both exponents below Q, only the center survives modulo p².
In fact each such coefficient has valuation A minus the valuation
of its lower index. This follows by counting all carries directly.
-/

namespace GrossCrossings.Directional.LensStop53

open Finset

variable {p A r : ℕ}

private theorem carry {m x y : ℕ} (hd : m ∣ x+y) (hx : ¬m ∣ x) :
    m ≤ x%m + y%m := by
  rw [Nat.dvd_iff_mod_eq_zero] at hx
  apply Nat.le_of_dvd (by omega)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod, Nat.add_mod_mod]
  exact Nat.mod_eq_zero_of_dvd hd

private theorem strip (hp : p.Prime) (h3 : 3 ≤ p) (hA : 3 ≤ A) :
    0 < p^(A-1) ∧ 3*p^(A-1) ≤ p^A ∧ 2*p^A < p^(A+1) := by
  have hP : 0 < p^(A-1) := pow_pos hp.pos _
  refine ⟨hP, ?_, ?_⟩
  · exact (Nat.mul_le_mul_right (p^(A-1)) h3).trans_eq (by rw [← pow_succ', Nat.sub_add_cancel (by omega)])
  · rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hp.pos _)

private theorem val_lt (hp : p.Prime) (hr : r < p^A) (hr0 : 0 < r) :
    padicValNat p r < A := by
  let : Fact p.Prime := ⟨hp⟩
  by_contra! h
  exact hr.not_ge (Nat.le_of_dvd hr0 ((padicValNat_dvd_iff_le hr0.ne').mpr h))

/-- All lower moduli divide the top index. The highest modulus p^A
always sees a carry, as the two summands are smaller than p^A. -/
theorem central_val (hp : p.Prime) (h3 : 3 ≤ p) (hA : 3 ≤ A) (hr : r < p^A)
    (ht : 2*(p^A-p^(A-1))-r < p^A) :
    padicValNat p ((2*(p^A-p^(A-1))).choose r) + padicValNat p r = A := by
  let : Fact p.Prime := ⟨hp⟩
  let N := 2*(p^A-p^(A-1))
  obtain ⟨hP,hQ,hQ'⟩ := strip hp h3 hA
  have hr0 : 0 < r := by omega
  have hnr : r ≤ N := by unfold N; omega
  have hv := val_lt hp hr hr0
  have hd : p^(A-1) ∣ N :=
    dvd_mul_of_dvd_right (Nat.dvd_sub (pow_dvd_pow p (Nat.sub_le A 1)) (dvd_refl _)) 2
  have hlog : Nat.log p N < A+1 := by
    apply Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero _)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)) hQ'
  have hc : ((Ico 1 (A+1)).filter fun i => p^i ≤ r%p^i + (N-r)%p^i) =
      Ico (padicValNat p r+1) (A+1) := by
    ext i
    rw [mem_filter, mem_Ico, mem_Ico]
    constructor
    · rintro ⟨⟨_,hi⟩,hc⟩
      refine ⟨?_,hi⟩
      by_contra! h
      have hdiv : p^i ∣ r := (padicValNat_dvd_iff_le hr0.ne').mpr (by omega)
      rw [Nat.mod_eq_zero_of_dvd hdiv, zero_add] at hc
      exact (Nat.mod_lt _ (pow_pos hp.pos _)).not_ge hc
    · rintro ⟨hi,hi'⟩
      refine ⟨⟨by omega,hi'⟩, ?_⟩
      by_cases he : i = A
      · subst i
        rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (show N-r < p^A from ht), Nat.add_sub_of_le hnr]
        unfold N
        omega
      · apply carry
        · rw [Nat.add_sub_of_le hnr]
          exact (pow_dvd_pow p (show i ≤ A-1 by omega)).trans hd
        · rw [padicValNat_dvd_iff_le hr0.ne']
          omega
  change padicValNat p (N.choose r) + padicValNat p r = A
  rw [padicValNat_choose hnr hlog, hc, Nat.card_Ico]
  omega

/-- Within the surviving strip the midpoint is the only multiple of P. -/
theorem central (hp : p.Prime) (h3 : 3 ≤ p) (hA : 3 ≤ A) (hr : r < p^A)
    (ht : 2*(p^A-p^(A-1))-r < p^A) (hne : r ≠ p^A-p^(A-1)) :
    p^2 ∣ (2*(p^A-p^(A-1))).choose r := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hP,hQ,_⟩ := strip hp h3 hA
  have hv := central_val hp h3 hA hr ht
  have hd : p^(A-1) ∣ p^A-p^(A-1) :=
    Nat.dvd_sub (pow_dvd_pow p (Nat.sub_le A 1)) (dvd_refl _)
  have hnr : ¬p^(A-1) ∣ r := by
    intro hd'
    rcases lt_or_gt_of_ne hne with h|h
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hd hd')
      omega
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hd' hd)
      omega
  rw [padicValNat_dvd_iff_le (show r ≠ 0 by omega)] at hnr
  rw [padicValNat_dvd_iff_le (Nat.choose_ne_zero (by omega))]
  omega

theorem central_exact (hp : p.Prime) (h3 : 3 ≤ p) (hA : 3 ≤ A) :
    padicValNat p ((2*(p^A-p^(A-1))).choose (p^A-p^(A-1))) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hP,hQ,_⟩ := strip hp h3 hA
  have hv := central_val (r := p^A-p^(A-1)) hp h3 hA (by omega) (by omega)
  have hd : p^(A-1) ∣ p^A-p^(A-1) :=
    Nat.dvd_sub (pow_dvd_pow p (Nat.sub_le A 1)) (dvd_refl _)
  have hlo := (padicValNat_dvd_iff_le (show p^A-p^(A-1) ≠ 0 by omega)).mp hd
  have hhi := val_lt (r := p^A-p^(A-1)) (A := A) hp (by omega) (by omega)
  omega

theorem central_dvd (hp : p.Prime) (h3 : 3 ≤ p) (hA : 3 ≤ A) :
    p ∣ (2*(p^A-p^(A-1))).choose (p^A-p^(A-1)) := by
  let : Fact p.Prime := ⟨hp⟩
  exact dvd_of_one_le_padicValNat (central_exact hp h3 hA).ge

#print axioms central_val
#print axioms central
#print axioms central_exact
#print axioms central_dvd

end GrossCrossings.Directional.LensStop53
