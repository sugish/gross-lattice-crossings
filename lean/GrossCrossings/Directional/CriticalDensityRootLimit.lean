import GrossCrossings.Directional.CriticalDensityRoot

/-!
# From the spans of the integral blocks to the critical-width obstruction

For fixed span bounds H₁,H₂,U and normalizing mass T set
δ = 2 (H₁+1)(H₂+1) / T. The only scale inputs for the two-root step
are an upper bound for δ U and smallness of δ (1+log Q), where Q is
an upper bound on the determinants. The position of the box is free.
-/

namespace GrossCrossings.Directional.CriticalDensity
open Finset Filter
noncomputable section

structure Spans (F : Grid) where
  blocks : Finset Block
  T : ℝ
  Q : ℕ
  H₁ : ℕ
  H₂ : ℕ
  U : ℕ
  x : ℤ
  y : ℤ
  l : ℤ
  Tpos : 0 < T
  diag₁ : ∀ C ∈ blocks, x ≤ C.1.1 ∧ C.1.1 ≤ x+H₁
  diag₂ : ∀ C ∈ blocks, y ≤ C.1.2 ∧ C.1.2 ≤ y+H₂
  offDiag : ∀ C ∈ blocks, l ≤ C.2 ∧ C.2 ≤ l+U
  mass : ∀ D ∈ F.s, F.m D = blockMass blocks T D
  odd : ∀ D ∈ F.s, ¬2 ∣ D
  bound : ∀ D ∈ F.s, D ≤ Q

variable {F : Grid}

def Spans.loss (b : Spans F) : ℝ := 2 * ↑((b.H₁+1)*(b.H₂+1)) / b.T

theorem Spans.loss_nonneg (b : Spans F) : 0 ≤ b.loss :=
  div_nonneg (by positivity) b.Tpos.le

theorem Spans.prime_bound (b : Spans F) {p : ℕ} (hp : Nat.Prime p) :
    divisibleMass F.s F.m p ≤ b.loss * b.U * (1/(p : ℝ)) + b.loss := by
  have hm : divisibleMass F.s F.m p = divisibleMass F.s (blockMass b.blocks b.T) p :=
    sum_congr rfl (fun D hd => b.mass D (mem_filter.mp hd).1)
  rw [hm]
  refine (block_mass_bound b.blocks F.s b.Tpos hp b.offDiag).trans ?_
  have hc : ((b.blocks.image Prod.fst).card : ℝ) ≤ ↑((b.H₁+1)*(b.H₂+1)) :=
    Nat.cast_le.mpr (diagonal_count b.diag₁ b.diag₂)
  have h0 : 2 * ((b.blocks.image Prod.fst).card : ℝ) / b.T ≤ b.loss :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) b.Tpos.le
  rw [mul_div_right_comm]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h0 (Nat.cast_nonneg _)) (by positivity)) h0

theorem Spans.card_loss (b : Spans F) {D : ℕ} (hd : D ∈ F.s) {ε : ℝ}
    (h : b.loss * (1 + Real.log b.Q) ≤ ε * Real.log 2) :
    (D.primeFactors.card : ℝ) * b.loss ≤ ε := by
  have hc := card_log (F.hs D hd) (b.bound D hd)
  apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  linarith only [h,b.loss_nonneg,mul_le_mul_of_nonneg_left hc b.loss_nonneg]

/-- The individual prime estimate and the average over the large primes
are conclusions of the proof. The remaining inputs concern only scales,
fixed-cutoff box counts and the graph approximation. -/
theorem intervals_of_spans {α : Type*} {l : Filter α} [l.NeBot]
    {f : α → Grid} {a A : ℝ} (ha : 0 < a) (hA : 0 < A)
    (basic : ∀ᶠ i in l,
      (∀ D ∈ (f i).s, a ≤ (f i).scale / D ∧ (f i).scale / D ≤ A) ∧
      (∑ D ∈ (f i).s, (f i).m D) ≤ A ∧
      (∀ D ∈ (f i).s, a * (f i).m D ≤ (f i).G D ∧ (f i).G D ≤ A * (f i).m D))
    (graph : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
      (∑ D ∈ (f i).s, |(f i).W D - rho D * (f i).G D|) ≤ ε)
    (spans : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∃ b : Spans (f i),
      b.loss * b.U ≤ A / 2 ∧ b.loss * (1 + Real.log b.Q) ≤ ε)
    (box : ∃ N : ℕ, ∀ n ≥ N, ∃ μ : ℝ, 0 < μ ∧ ∀ᶠ i in l,
      μ ≤ (∑ D ∈ sources (f i).s (small n), (f i).m D) ∧
      a * factor (small n) ≤ freeMass (f i).s (small n) (f i).m ∧
      freeMass (f i).s (small n) (f i).m ≤ A * factor (small n))
    (K : ℝ → ℝ → α → ℕ → ℕ → ℕ) (x y : ℝ) (hxy : x < y) :
    0 < liminf (fun i =>
      (({ f i with K := K x y i } : Grid).relative (y-x) : EReal)) l := by
  refine intervals_of_roots ha hA basic graph ?_ box K x y hxy
  intro ε hε
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  filter_upwards [spans (min ε (ε * Real.log 2)) (lt_min hε (mul_pos hε hlog))] with i hi
  obtain ⟨b,hU,hδ⟩ := hi
  obtain ⟨hδ₁,hδ₂⟩ := le_min_iff.mp hδ
  refine ⟨b.Q,b.loss,b.loss_nonneg,?_,?_,hδ₁⟩
  · exact fun D hd => ⟨b.odd D hd,b.bound D hd,b.card_loss hd hδ₂⟩
  · exact fun p hp _ => (b.prime_bound hp).trans (add_le_add
      (mul_le_mul_of_nonneg_right hU (by positivity)) le_rfl)

end
end GrossCrossings.Directional.CriticalDensity
