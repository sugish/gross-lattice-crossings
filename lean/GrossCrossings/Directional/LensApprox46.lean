import GrossCrossings.Directional.LensData46

/-! # A uniform approximation to the binomial terms

Write `W Q r = choose (2Q-r-1) (Q-r-1)`.  Two adjacent-binomial identities
give `W Q (r-1) = W Q r + B Q r` and `(Q-r) B Q r = Q W Q r`.
Thus no division by a potentially nonunit denominator is needed.
-/

namespace GrossCrossings.Directional.LensApprox46

open LensData46

def U (Q : ℕ) : ℕ := (2*Q-1).choose (Q-1)

private def W (Q r : ℕ) : ℕ := (2*Q-r-1).choose (Q-r-1)

variable {Q p A L r : ℕ}

private theorem step (h : r+1 < Q) : W Q r = W Q (r+1) + B Q (r+1) := by
  unfold W B
  have hn : 2*Q-(r+1)-1+1 = 2*Q-r-1 := by omega
  have hk : Q-(r+1)-1+1 = Q-r-1 := by omega
  have hstep := Nat.choose_succ_succ' (2*Q-(r+1)-1) (Q-(r+1)-1)
  rw [hn, hk, show Q-r-1 = Q-(r+1) by omega] at hstep
  rw [show Q-r-1 = Q-(r+1) by omega]
  exact hstep

private theorem ratio (h : r < Q) : B Q r * (Q-r) = W Q r * Q := by
  have hstep := Nat.choose_succ_right_eq (2*Q-r-1) (Q-r-1)
  rw [show Q-r-1+1 = Q-r by omega, show 2*Q-r-1-(Q-r-1) = Q by omega] at hstep
  exact hstep

private theorem scaled (h : r < Q) : r * B Q r + Q * W Q r = Q * B Q r := by
  rw [mul_comm Q (W Q r), ← ratio h, mul_comm (B Q r) (Q-r), ← Nat.add_mul,
    Nat.add_sub_of_le h.le]

private theorem term_dvd (hp : p.Prime) (hA : L+1 ≤ A) (hr : 0 < r)
    (hr' : r < p^(L+1)) : p^(A-L) ∣ B (p^A) r := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h : r < p^A := hr'.trans_le (Nat.pow_le_pow_right hp.pos hA)
  have hB : B (p^A) r ≠ 0 := (Nat.choose_pos (by omega : p^A-r ≤ 2*p^A-r-1)).ne'
  have hd : p^A ∣ r * B (p^A) r := by
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right (p^A) (W (p^A) r))).mpr
    rw [scaled h]
    exact Nat.dvd_mul_right _ _
  have hvr : padicValNat p r < L+1 := by
    apply lt_of_not_ge
    intro hv
    exact hr'.not_ge (Nat.le_of_dvd hr ((padicValNat_dvd_iff_le hr.ne').mpr hv))
  have hprod := (padicValNat_dvd_iff_le (mul_ne_zero hr.ne' hB)).mp hd
  rw [padicValNat.mul hr.ne' hB] at hprod
  apply (padicValNat_dvd_iff_le hB).mpr
  omega

private theorem tail (hp : p.Prime) (hA : L+1 ≤ A) (hr' : r < p^(L+1)) :
    ∃ d : ℕ, U (p^A) = W (p^A) r + p^(A-L)*d := by
  induction r with
  | zero =>
    exact ⟨0, by simp [U, W]⟩
  | succ r ih =>
    have h : r+1 < p^A := hr'.trans_le (Nat.pow_le_pow_right hp.pos hA)
    obtain ⟨d, hd⟩ := ih (by omega)
    obtain ⟨e, he⟩ := term_dvd hp hA (Nat.succ_pos r) hr'
    refine ⟨e+d, ?_⟩
    rw [hd, step h, he, Nat.mul_add, Nat.add_assoc]

/-- The auxiliary binomial is a unit. In fact it is one modulo p. -/
theorem unit (hp : p.Prime) (hA : 0 < A) : ¬ p ∣ U (p^A) := by
  have h : A-1+1 = A := by omega
  have hQ : 0 < p^A := pow_pos hp.pos _
  obtain ⟨d, hd⟩ := tail (L := A-1) (r := p^A-1) hp h.le (by rw [h]; omega)
  have hW : W (p^A) (p^A-1) = 1 := by
    unfold W
    rw [show p^A-(p^A-1)-1 = 0 by omega, Nat.choose_zero_right]
  rw [hd, hW, show A-(A-1) = 1 by omega, pow_one]
  intro hu
  exact hp.not_dvd_one ((Nat.dvd_add_iff_left (Nat.dvd_mul_right p d)).mpr hu)

/-- Integral form of the common approximation. Dividing by r costs
at most L powers of p in the specified range. -/
theorem approx (hp : p.Prime) (hA : 2*L+1 ≤ A) (hr : 0 < r)
    (hr' : r < p^(L+1)) : p^(2*A-L) ∣ r * B (p^A) r + p^A * U (p^A) := by
  have hL : L+1 ≤ A := by omega
  have h : r < p^A := hr'.trans_le (Nat.pow_le_pow_right hp.pos hL)
  obtain ⟨d, hd⟩ := tail hp hL hr'
  obtain ⟨e, he⟩ := term_dvd hp hL hr hr'
  refine ⟨e+d, ?_⟩
  rw [hd, Nat.mul_add (p^A), ← Nat.add_assoc, scaled h, he,
    show 2*A-L = A+(A-L) by omega, pow_add, Nat.mul_add _ e d, Nat.mul_assoc, Nat.mul_assoc]

#print axioms unit
#print axioms approx

end GrossCrossings.Directional.LensApprox46
