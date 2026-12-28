import GrossCrossings.Directional.PartnerPoissonBound
import GrossCrossings.Directional.PartnerSmallVariance

/-!
# The small Möbius divisors on the actual partner grid

Combine the single-divisor estimates with the same constant for all b ≤ P.
Use one divisor-count maximum at the largest frequency scale.
-/

namespace GrossCrossings.Directional.PartnerPoisson

open PartnerDecay Finset
open scoped ContDiff ArithmeticFunction.Moebius

/-- Enlarging the product window can only increase the maximum divisor count. -/
theorem peak_mono : Monotone peak := by
  intro M N h
  unfold peak
  refine Finset.sup_le fun n hn => ?_
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
  exact le_sup (f := fun r : ℕ => r.divisors.card) (mem_Icc.mpr ⟨h₁,h₂.trans h⟩)

/-- All cutoffs up to P have a common divisor-count bound. -/
theorem peak_cutoff {b P B Z : ℕ} {δ : ℝ} (hδ : 0 < δ) (hb : b ≤ P)
    (hz : ⌈(P:ℝ)/δ⌉₊ * B ≤ Z) :
    (peak (⌈(b:ℝ)/δ⌉₊ * B) : ℝ) ≤ (peak Z : ℝ) := by
  apply Nat.cast_le.mpr
  apply peak_mono
  exact (Nat.mul_le_mul_right B
    (Nat.ceil_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) hδ.le))).trans hz

/-- The same peak also bounds the multiplicity of each E in the sum over b. -/
theorem peak_weighted_sum {D B Z : ℕ} (S : Finset ℕ) (m : ℕ → ℕ)
    (hpos : ∀ E ∈ S, 0 < E) (he : ∀ E ∈ S, ((E:ℤ)-D).natAbs ≤ B)
    (hz : D+B ≤ Z) :
    (∑ E ∈ S, (E.divisors.card : ℝ) * (m E : ℝ)^2) ≤
      (peak Z : ℝ) * ∑ E ∈ S, (m E : ℝ)^2 := by
  rw [mul_sum]
  refine sum_le_sum fun E h => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  apply Nat.cast_le.mpr
  have hp := hpos E h
  have hE := he E h
  exact le_sup (f := fun r : ℕ => r.divisors.card)
    (show E ∈ Icc 1 Z from mem_Icc.mpr ⟨hp,by omega⟩)

/-- Small-divisor estimate (4) of short-partners-v21 on the original
grid, keeping the individual divisor counts in the second factor. -/
theorem partner_small_grid {ψ : ℝ → ℝ} (hc : HasCompactSupport ψ)
    (hψ : ContDiff ℝ ∞ ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : ℕ} [NeZero D] (S : Finset ℕ) (P : ℕ)
      (δ : ℝ) (m : ℕ → ℕ) (B Z : ℕ), 1 < D → 0 < δ → δ ≤ 1 →
      (∀ E ∈ S, 0 < E) → (∀ E ∈ S, ((E : ℤ)-D).natAbs ≤ B) →
      ⌈(P:ℝ)/δ⌉₊ * B ≤ Z →
      (∑ j : ZMod D, (∑ b ∈ Icc 1 P, (μ b : ℝ) *
        (sample S b δ ψ m j - mainTerm S D b δ ψ m))^2) / (D:ℝ) ≤
        C * (peak Z : ℝ) * δ * (∑ b ∈ Icc 1 P, (1/(b:ℝ) + B/((D:ℝ)*δ))) *
          ∑ E ∈ S, (E.divisors.card : ℝ) * (m E : ℝ)^2 := by
  obtain ⟨C,hC,H⟩ := partner_estimate_peak hc hψ
  refine ⟨C,hC,?_⟩
  intro D _ S P δ m B Z hd hδ hs hpos he hz
  have hd' : 0 < (D:ℝ) := Nat.cast_pos.mpr (show 0 < D by omega)
  refine PartnerSmallVariance.partner_small_variance S P m ψ hpos
    (by positivity) hδ.le (Nat.cast_nonneg _) (mul_pos hd' hδ) ?_
  intro b hb
  obtain ⟨hb₁,hb₂⟩ := mem_Icc.mp hb
  apply (H S b δ m B hd hb₁ hδ hs he).trans
  have hp := peak_cutoff hδ hb₂ hz
  gcongr

/-- With a common cutoff for E and all frequency products, the two
divisor factors may be replaced by the square of a single maximum. -/
theorem partner_small_peak {ψ : ℝ → ℝ} (hc : HasCompactSupport ψ)
    (hψ : ContDiff ℝ ∞ ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : ℕ} [NeZero D] (S : Finset ℕ) (P : ℕ)
      (δ : ℝ) (m : ℕ → ℕ) (B Z : ℕ), 1 < D → 0 < δ → δ ≤ 1 →
      (∀ E ∈ S, 0 < E) → (∀ E ∈ S, ((E : ℤ)-D).natAbs ≤ B) →
      ⌈(P:ℝ)/δ⌉₊ * B ≤ Z → D+B ≤ Z →
      (∑ j : ZMod D, (∑ b ∈ Icc 1 P, (μ b : ℝ) *
        (sample S b δ ψ m j - mainTerm S D b δ ψ m))^2) / (D:ℝ) ≤
        C * (peak Z : ℝ)^2 * δ * (∑ b ∈ Icc 1 P, (1/(b:ℝ) + B/((D:ℝ)*δ))) *
          ∑ E ∈ S, (m E : ℝ)^2 := by
  obtain ⟨C,hC,H⟩ := partner_small_grid hc hψ
  refine ⟨C,hC,?_⟩
  intro D _ S P δ m B Z hd hδ hs hpos he hz hu
  apply (H S P δ m B Z hd hδ hs hpos he hz).trans
  refine (mul_le_mul_of_nonneg_left (peak_weighted_sum S m hpos he hu)
    (by positivity)).trans_eq ?_
  ring

end GrossCrossings.Directional.PartnerPoisson
