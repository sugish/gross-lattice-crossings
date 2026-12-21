import GrossCrossings.Directional.FrobeniusComparison
import GrossCrossings.Directional.FrobeniusBandWeak
import GrossCrossings.Directional.FrobeniusMarkov
import GrossCrossings.Directional.FrobeniusSmall
import GrossCrossings.Directional.FrobeniusRepeatedMoment
import GrossCrossings.Directional.FrobeniusPartsSum
import GrossCrossings.Directional.FrobeniusLargePrime

/-!
# The fixed-modulus classification by bands of prime divisors

Both constants below are functions of the dimension alone. The prime
statistic uses the half-open intervals [exp u, exp (2u)), including
the left endpoint. The gcd statistic uses the complete residue system,
including zero.
-/

open Finset
namespace GrossCrossings.Directional.FrobeniusClassification

open FrobeniusWitness FrobeniusTailLower FrobeniusBandWeak FrobeniusParts
  FrobeniusMarkov

variable {q n r : ℕ}

noncomputable def factor (r : ℕ) : ℝ :=
  3 ^ r * (Real.exp 6 * r.factorial +
    Real.exp 12 * r.factorial * 2^r + 2 * Real.exp (2^(r+1)))

private theorem exp_weak {A : ℝ} (hq : 0 < q) (hr : 1 ≤ r) (hA : 1 ≤ A)
    (hb : FrobeniusLargePrime.BandBound q r A) {u : ℝ} (hu : 0 < u) :
    u ^ r * gcdTail q u ≤ factor r * A^r := by
  have ha : 0 < A := by linarith
  have h₁ (v : ℝ) (hv : 0 < v) :
      v^r * (((range q).filter fun t => v ≤ X1 q A t).card : ℝ) ≤
        q * (Real.exp 6 * r.factorial * A^r) :=
    (moment_tail q r (X1 q A) ha hv (FrobeniusSmall.exp_X1 hq hA)).trans_eq (by ring)
  have h₂ (v : ℝ) (hv : 0 < v) :
      v^r * (((range q).filter fun t => v ≤ X2 q t).card : ℝ) ≤
        q * (Real.exp 12 * r.factorial * 2^r * A^r) := by
    have hh := moment_tail q r (X2 q) (show (0:ℝ) < 2 by norm_num)
      hv (FrobeniusRepeated.x2_moment q)
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
    exact hh.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hA))
  have h₃ (v : ℝ) (hv : 0 < v) :
      v^r * (((range q).filter fun t => v ≤ X3 q A t).card : ℝ) ≤
        q * (2 * Real.exp (2^(r+1)) * A^r) := by
    have hh := FrobeniusLargePrime.X3_tail hq hr hA hb hv
    rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr hq), mul_comm _ (q : ℝ)] at hh
    exact hh
  have hh := three_tail_uniform q r (X1 q A) (X2 q) (X3 q A) h₁ h₂ h₃ u hu
  simp_rw [parts_sum hq] at hh
  rw [gcdTail, ← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr hq)]
  exact hh.trans_eq (by unfold factor; ring)

/-- The reverse implication in the arithmetic part of Theorem A. -/
theorem gcd_to_bands (r : ℕ) (hq : 0 < q) :
    1 + gcdWeak r q ≤ (2 + factor r) * (1 + P r q) := by
  have hp := P_nonneg r q
  have hf : 0 ≤ factor r := by unfold factor; positivity
  cases Nat.eq_zero_or_pos r with
  | inl h =>
    subst r
    have hg := gcdWeak_zero_le_one hq
    nlinarith only [hg, hf, hp, mul_nonneg hf hp]
  | inr h =>
    obtain ⟨A, hA, ha⟩ := exists_scale h q
    have hb : FrobeniusLargePrime.BandBound q r A := by
      intro y hy
      rw [ha]
      exact (le_P r q hy).trans (le_add_of_nonneg_left zero_le_one)
    have hS : gcdWeak r q ≤ factor r * A^r := by
      apply csSup_le (Set.nonempty_Ici.image _)
      rintro _ ⟨u, hu, rfl⟩
      exact exp_weak hq h hA hb (zero_lt_one.trans_le hu)
    rw [ha] at hS
    linarith

noncomputable def upperFactor (n : ℕ) : ℝ :=
  FrobeniusComparison.upperFactor n * (2 + factor (n-2))

noncomputable def lowerFactor (n : ℕ) : ℝ :=
  3 * FrobeniusTailLower.lowerFactor (n-2)

theorem upperFactor_pos (hn : 2 ≤ n) : 0 < upperFactor n := by
  have h := FrobeniusComparison.upperFactor_pos n (by omega)
  unfold upperFactor factor
  positivity

theorem lowerFactor_pos (n : ℕ) : 0 < lowerFactor n :=
  mul_pos (by norm_num) (FrobeniusTailLower.lowerFactor_pos _)

/-- Upper bound in terms of prime divisors, for all positive thresholds. -/
theorem upper (hn : 2 ≤ n) (hq : 1 < q) :
    C (Fin n) q ≤ upperFactor n * (1 + P (n-2) q) := by
  rw [upperFactor, mul_assoc]
  exact (FrobeniusComparison.fixed_modulus hn hq).2.trans
    (mul_le_mul_of_nonneg_left (gcd_to_bands _ (by omega))
      (FrobeniusComparison.upperFactor_pos n (by omega)).le)

/-- The matching lower bound, with the same supremum on each side. -/
theorem lower (hn : 2 ≤ n) (hq : 1 < q) :
    1 + P (n-2) q ≤ lowerFactor n * C (Fin n) q := by
  have hb := (FrobeniusComparison.fixed_modulus hn hq).1
  have hp := P_le_gcdWeak (n-2) (show 0 < q by omega)
  rw [lowerFactor, mul_assoc]
  linarith

/-- A dimension-only comparison, valid simultaneously at every modulus. -/
theorem fixed_maximum (hn : 2 ≤ n) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ q : ℕ, 1 < q →
      (1 + P (n-2) q ≤ A * C (Fin n) q ∧
       C (Fin n) q ≤ B * (1 + P (n-2) q)) :=
  ⟨_, _, lowerFactor_pos n, upperFactor_pos hn, fun _ hq => ⟨lower hn hq, upper hn hq⟩⟩

end GrossCrossings.Directional.FrobeniusClassification
