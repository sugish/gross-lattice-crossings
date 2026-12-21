import GrossCrossings.Directional.FrobeniusMomentLower
import GrossCrossings.Directional.FrobeniusMomentUpper

/-!
# From a linear bound for the dyadic grid to the critical moment

Only the grid at the terminal exponent is used. The factor converting
the grid bound into a logarithmic one is explicit. The lower bound
comes from the separate geometric count.
-/

namespace GrossCrossings.Directional.FrobeniusMomentFinish

open FrobeniusMoments FrobeniusMomentLower

variable {ι : Type*} [Fintype ι] {n q : ℕ} {C : ℝ}

noncomputable def K (n : ℕ) (C : ℝ) : ℝ :=
  C * (((n : ℝ) + 3) / Real.log 2 + 1)

theorem K_pos (n : ℕ) (hC : 0 < C) : 0 < K n C := by
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold K
  positivity

theorem from_terminal (hn : 0 < Fintype.card ι) (hq : 1 < q) (hC : 0 < C)
    (hg : grid ι q (terminal (Fintype.card ι) q) 2 ≤
      C * ((terminal (Fintype.card ι) q : ℝ) + Real.log q)) :
    moment ι q ≤ K (Fintype.card ι) C * Real.log q := by
  have : Nonempty ι := Fintype.card_pos_iff.mp hn
  refine ((dyadic_sandwich (ι := ι) (by omega : 0 < q)).1.trans hg).trans ?_
  have ht := add_le_add_left (FrobeniusMomentUpper.terminal_le hn hq) (Real.log q)
  exact (mul_le_mul_of_nonneg_left ht hC.le).trans_eq (by unfold K; ring)

/-- A grid estimate uniform in the number of layers at a single modulus. -/
theorem upper (hn : 0 < Fintype.card ι) (hq : 1 < q) (hC : 0 < C)
    (hg : ∀ N : ℕ, grid ι q N 2 ≤ C * ((N : ℝ) + Real.log q)) :
    moment ι q ≤ K (Fintype.card ι) C * Real.log q :=
  from_terminal hn hq hC (hg _)

theorem two_sided (hn : 2 ≤ n) (hq : 1 < q) (hC : 0 < C)
    (hg : ∀ N : ℕ, grid (Fin n) q N 2 ≤ C * ((N : ℝ) + Real.log q)) :
    Real.log q ≤ lowerFactor n * moment (Fin n) q ∧
      moment (Fin n) q ≤ K n C * Real.log q := by
  refine ⟨lower hn hq, ?_⟩
  have hpos : 0 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  simpa only [Fintype.card_fin] using upper hpos hq hC hg

/-- A dimension-only grid bound gives positive comparison constants
simultaneously for all moduli, including q = 2. -/
theorem uniform (hn : 2 ≤ n) (hC : 0 < C)
    (hg : ∀ q : ℕ, 1 < q → ∀ N : ℕ, grid (Fin n) q N 2 ≤ C * ((N : ℝ) + Real.log q)) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ q : ℕ, 1 < q →
      (Real.log q ≤ A * moment (Fin n) q ∧ moment (Fin n) q ≤ B * Real.log q) :=
  ⟨_, _, lowerFactor_pos n, K_pos n hC, fun _ hq => two_sided hn hq hC (hg _ hq)⟩

/-- The same uniform comparison with the critical moment in the middle. -/
theorem uniform_mul (hn : 2 ≤ n) (hC : 0 < C)
    (hg : ∀ q : ℕ, 1 < q → ∀ N : ℕ, grid (Fin n) q N 2 ≤ C * ((N : ℝ) + Real.log q)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ q : ℕ, 1 < q →
      c₁ * Real.log q ≤ moment (Fin n) q ∧ moment (Fin n) q ≤ c₂ * Real.log q := by
  obtain ⟨A, B, hA, hB, h⟩ := uniform hn hC hg
  exact ⟨A⁻¹, B, inv_pos.mpr hA, hB, fun q hq =>
    ⟨(inv_mul_le_iff₀ hA).mpr (h q hq).1, (h q hq).2⟩⟩

end GrossCrossings.Directional.FrobeniusMomentFinish
