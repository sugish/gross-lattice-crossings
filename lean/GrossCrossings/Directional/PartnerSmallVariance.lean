import GrossCrossings.Directional.PartnerPoissonShell
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small Möbius divisors on a finite partner grid

The variance bound for each individual divisor is an input. We keep the
weight 1/b + B/X inside Cauchy, so each occurrence of m_E² in the
second factor is charged only to a divisor of E. The conclusion retains
the exact sum of the weights.
-/

namespace GrossCrossings.Directional.PartnerSmallVariance

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Exact multiplicities after exchanging the two finite sums. -/
theorem divisor_reindex (Q S : Finset ℕ) (m : ℕ → ℕ) :
    (∑ b ∈ Q, ∑ E ∈ S with b ∣ E, (m E : ℝ)^2) =
      ∑ E ∈ S, ((Q.filter fun b => b ∣ E).card : ℝ) * (m E : ℝ)^2 := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro E _
  rw [← sum_filter,sum_const,nsmul_eq_mul]

/-- Positive determinant labels matter because 0 has no divisor list
in Mathlib, while every positive divisor divides 0. -/
theorem divisor_le (Q S : Finset ℕ) (m : ℕ → ℕ) (hE : ∀ E ∈ S, 0 < E) :
    (∑ b ∈ Q, ∑ E ∈ S with b ∣ E, (m E : ℝ)^2) ≤
      ∑ E ∈ S, (E.divisors.card : ℝ) * (m E : ℝ)^2 := by
  rw [divisor_reindex]
  apply sum_le_sum
  intro E h
  have hsub : (Q.filter fun b => b ∣ E) ⊆ E.divisors :=
    fun _ hb => Nat.mem_divisors.mpr ⟨(mem_filter.mp hb).2,(hE E h).ne'⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (sq_nonneg _)

/-- Weighted Cauchy at one grid point, with the actual Möbius signs. -/
theorem pointwise (Q : Finset ℕ) (w x : ℕ → ℝ)
    (hw : ∀ b ∈ Q, 0 < w b) :
    (∑ b ∈ Q, (μ b : ℝ) * x b)^2 ≤ (∑ b ∈ Q, w b) * ∑ b ∈ Q, x b ^ 2 / w b := by
  have h : |∑ b ∈ Q, (μ b : ℝ) * x b| ≤ ∑ b ∈ Q, |x b| := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro b _
    rw [abs_mul]
    have hμ : |(μ b : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := b))
    exact mul_le_of_le_one_left (abs_nonneg _) hμ
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans ?_
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun b hb => (hw b hb).le)
    (fun b hb => div_nonneg (sq_nonneg _) (hw b hb).le) ?_
  intro b hb
  rw [sq_abs,mul_div_cancel₀ _ (hw b hb).ne']

/-- The same Cauchy estimate on an arbitrary finite grid, allowing the
normalizing divisor to be specified independently of the grid type. -/
theorem grid {ι : Type*} (J : Finset ι) (Q : Finset ℕ)
    (w M : ℕ → ℝ) (e : ℕ → ι → ℝ) {d : ℝ} (hd : 0 < d)
    (hw : ∀ b ∈ Q, 0 < w b)
    (he : ∀ b ∈ Q, (∑ j ∈ J, e b j ^ 2) / d ≤ w b * M b) :
    (∑ j ∈ J, (∑ b ∈ Q, (μ b : ℝ) * e b j)^2) / d ≤
      (∑ b ∈ Q, w b) * ∑ b ∈ Q, M b := by
  calc
    _ ≤ (∑ j ∈ J, (∑ b ∈ Q, w b) * ∑ b ∈ Q, e b j ^ 2 / w b) / d :=
      div_le_div_of_nonneg_right (sum_le_sum (fun j _ => pointwise Q w (fun b => e b j) hw)) hd.le
    _ = (∑ b ∈ Q, w b) * ∑ b ∈ Q, ((∑ j ∈ J, e b j ^ 2) / d) / w b := by
      rw [← mul_sum,sum_comm,mul_div_assoc]
      apply congrArg ((∑ b ∈ Q, w b) * ·)
      simp_rw [div_eq_mul_inv, sum_mul]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun b hb => (hw b hb).le)
      apply sum_le_sum
      intro b hb
      exact (div_le_iff₀ (hw b hb)).mpr ((he b hb).trans_eq (mul_comm _ _))


variable {D : ℕ} [NeZero D] {C δ B X : ℝ}

/-- The finite form of (4) for real grid observations. The hypotheses
include the separate variance estimate (3) for each b up to P. -/
theorem small_variance (S : Finset ℕ) (P : ℕ) (m : ℕ → ℕ) (e : ℕ → ZMod D → ℝ)
    (hE : ∀ E ∈ S, 0 < E) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hX : 0 < X)
    (he : ∀ b ∈ Icc 1 P, (∑ j : ZMod D, e b j ^ 2) / (D:ℝ) ≤
      C*δ*(1/(b:ℝ) + B/X) * ∑ E ∈ S with b ∣ E, (m E : ℝ)^2) :
    (∑ j : ZMod D, (∑ b ∈ Icc 1 P, (μ b : ℝ) * e b j)^2) / (D:ℝ) ≤
      C*δ*(∑ b ∈ Icc 1 P, (1/(b:ℝ) + B/X)) *
        ∑ E ∈ S, (E.divisors.card : ℝ) * (m E : ℝ)^2 := by
  let w : ℕ → ℝ := fun b => 1/(b:ℝ) + B/X
  let M : ℕ → ℝ := fun b => C*δ * ∑ E ∈ S with b ∣ E, (m E : ℝ)^2
  have hw : ∀ b ∈ Icc 1 P, 0 < w b := by
    intro b hb
    have h : 0 < b := (mem_Icc.mp hb).1
    dsimp only [w]
    positivity
  have hd : (0:ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  refine (grid univ (Icc 1 P) w M e hd hw ?_).trans ?_
  · intro b hb
    refine (he b hb).trans_eq ?_
    dsimp only [M,w]
    ring
  · unfold M
    rw [← mul_sum]
    have hw' : 0 ≤ ∑ b ∈ Icc 1 P, w b := sum_nonneg (fun b hb => (hw b hb).le)
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (divisor_le (Icc 1 P) S m hE) (mul_nonneg hC hδ)) hw').trans_eq ?_
    dsimp only [w]
    ring

open PartnerPoisson

/-- Applied to the actual periodized samples and continuous means. -/
theorem partner_small_variance (S : Finset ℕ) (P : ℕ) (m : ℕ → ℕ) (ψ : ℝ → ℝ)
    (hE : ∀ E ∈ S, 0 < E) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hX : 0 < X)
    (he : ∀ b ∈ Icc 1 P,
      (∑ j : ZMod D, (sample S b δ ψ m j - mainTerm S D b δ ψ m)^2) / (D:ℝ) ≤
        C*δ*(1/(b:ℝ) + B/X) * ∑ E ∈ S with b ∣ E, (m E : ℝ)^2) :
    (∑ j : ZMod D, (∑ b ∈ Icc 1 P,
      (μ b : ℝ) * (sample S b δ ψ m j - mainTerm S D b δ ψ m))^2) / (D:ℝ) ≤
      C*δ*(∑ b ∈ Icc 1 P, (1/(b:ℝ) + B/X)) *
        ∑ E ∈ S, (E.divisors.card : ℝ) * (m E : ℝ)^2 :=
  small_variance S P m (fun b j => sample S b δ ψ m j - mainTerm S D b δ ψ m)
    hE hC hδ hB hX he

end GrossCrossings.Directional.PartnerSmallVariance
