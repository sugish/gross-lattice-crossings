import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace GrossCrossings.Directional.LensCenter37

variable {p u A B q : ℕ}

private theorem small [Fact p.Prime] (hq : 0 < q) (hqu : q < p ^ u) :
    padicValNat p q < u := by
  by_contra! h
  exact hqu.not_ge (Nat.le_of_dvd hq ((padicValNat_dvd_iff_le hq.ne').mpr h))

private theorem same [Fact p.Prime] {r : ℕ} (hr : 0 < r) (hq : 0 < q) (hqu : q < p ^ u)
    (h : ∀ i ≤ u, p ^ i ∣ r ↔ p ^ i ∣ q) : padicValNat p r = padicValNat p q := by
  have hv := small hq hqu
  have he (i : ℕ) (hi : i ≤ u) : i ≤ padicValNat p r ↔ i ≤ padicValNat p q := by
    rw [← padicValNat_dvd_iff_le hr.ne', ← padicValNat_dvd_iff_le hq.ne']
    exact h i hi
  have h₁ := he (padicValNat p q) hv.le
  have h₂ := he (padicValNat p q + 1) hv
  omega

/-- A shift smaller than the common power dividing the two row parts.
The formulation with addition avoids truncated subtraction of valuations. -/
theorem shift (hp : p.Prime) (ha : 0 < A) (hd : p ^ u ∣ A) (hb : p ^ u ∣ B)
    (hq : 0 < q) (hqu : q < p ^ u) :
    padicValNat p ((A + B).choose (B + q)) + padicValNat p q =
      padicValNat p ((A + B).choose B) + padicValNat p A := by
  let := Fact.mk hp
  induction q with
  | zero => omega
  | succ q ih =>
    have hqa := hqu.trans_le (Nat.le_of_dvd ha hd)
    have hplus : padicValNat p (B + (q + 1)) = padicValNat p (q + 1) :=
      same (by omega) hq hqu fun _ hi => Nat.dvd_add_right ((pow_dvd_pow p hi).trans hb)
    have he := Nat.choose_succ_right_eq (A + B) (B + q)
    rw [show A + B - (B + q) = A - q by omega, Nat.add_assoc B q 1] at he
    have hv := congrArg (padicValNat p) he
    rw [padicValNat.mul (Nat.choose_ne_zero (by omega)) (by omega),
      padicValNat.mul (Nat.choose_ne_zero (by omega)) (by omega), hplus] at hv
    rw [hv]
    by_cases hz : q = 0
    · simp [hz]
    have hminus : padicValNat p (A - q) = padicValNat p q :=
      same (by omega) (by omega) (by omega : q < p ^ u) fun _ hi =>
        Nat.dvd_sub_iff_right (by omega) ((pow_dvd_pow p hi).trans hd)
    rw [hminus]
    exact ih (by omega) (by omega)

/-- The two central neighbors at distance `q` have the same positive
valuation increment, equal to the valuation of the short row coefficient. -/
theorem values (hp : p.Prime) (ha : 0 < A) (hd : p ^ u ∣ A) (hq : 0 < q) (hqu : q < p ^ u) :
    padicValNat p (A.choose q) = padicValNat p A - padicValNat p q ∧
    padicValNat p ((2 * A).choose (A + q)) =
      padicValNat p ((2 * A).choose A) + (padicValNat p A - padicValNat p q) ∧
    padicValNat p ((2 * A).choose (A - q)) =
      padicValNat p ((2 * A).choose A) + (padicValNat p A - padicValNat p q) := by
  have h₁ := shift hp ha hd (dvd_zero (p ^ u)) hq hqu
  simp only [add_zero, zero_add, Nat.choose_zero_right, padicValNat_one_right] at h₁
  have h₂ := shift hp ha hd hd hq hqu
  rw [← two_mul] at h₂
  have hqa := hqu.trans_le (Nat.le_of_dvd ha hd)
  rw [Nat.choose_symm_of_eq_add (show 2 * A = A - q + (A + q) by omega)]
  omega

theorem center (hp : p.Prime) (ha : 0 < A) (hd : p ^ u ∣ A) (hq : 0 < q) (hqu : q < p ^ u) :
    padicValNat p ((2 * A).choose A) < padicValNat p ((2 * A).choose (A + q)) ∧
    padicValNat p ((2 * A).choose A) < padicValNat p ((2 * A).choose (A - q)) ∧
    p ∣ A.choose q := by
  let := Fact.mk hp
  obtain ⟨h₁, h₂, h₃⟩ := values hp ha hd hq hqu
  have hv := (small hq hqu).trans_le ((padicValNat_dvd_iff_le ha.ne').mp hd)
  exact ⟨by omega, by omega, dvd_of_one_le_padicValNat (by omega)⟩

#print axioms values
#print axioms center

end GrossCrossings.Directional.LensCenter37
