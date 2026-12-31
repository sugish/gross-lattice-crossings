import GrossCrossings.Directional.LensCarry31

/-! The carry contribution for a term with j copies of the filtration error. -/

namespace GrossCrossings.Directional.LensCut37

theorem carry {p w d j k l : ℕ} (hp : p.Prime) (hwd : w ≤ d)
    (hj : 0 < j) (hjw : j ≤ w) (hk : k < p^d) (hl : l < p^d)
    (hsum : k + l + j + 1 = 2 * p^d) :
    0 < k ∧ p^(w+1-j) ∣ (k+l).choose k := by
  have hjQ : j < p ^ d := (hjw.trans hwd).trans_lt (Nat.lt_pow_self hp.one_lt)
  have hlog := Nat.log_lt_self p hj.ne'
  exact ⟨by omega, (Nat.pow_dvd_pow p (by omega : w + 1 - j ≤ d - Nat.log p j)).trans
    (LensCarry31.carry_dvd hp hj hjQ hk hl hsum)⟩

/-- With w=10, d=12 and j=9 the coefficient has valuation exactly 10.
Kummer counts the carries at positions 3 through 12 without evaluating the binomial. -/
theorem counterexample :
    let Q : ℕ := 3^12
    let k := Q - 1
    let l := Q - 9
    k < Q ∧ l < Q ∧ k + l + 9 + 1 = 2 * Q ∧
      3^10 ∣ (k+l).choose k ∧ ¬3^11 ∣ (k+l).choose k := by
  intro Q k l
  have htop : Nat.log 3 (k+l) < 13 := by
    apply Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero _)
    decide
  have hn := (Nat.choose_pos (Nat.le_add_right k l)).ne'
  have hval : ((k+l).choose k).factorization 3 = 10 := by
    rw [Nat.factorization_choose Nat.prime_three (Nat.le_add_right k l) htop,
      Nat.add_sub_cancel_left]
    decide
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · rw [Nat.prime_three.pow_dvd_iff_le_factorization hn, hval]
  · rw [Nat.prime_three.pow_dvd_iff_le_factorization hn, hval]
    decide

#print axioms carry
#print axioms counterexample

end GrossCrossings.Directional.LensCut37
