import GrossCrossings.Directional.PartnerScaleSplit
import GrossCrossings.Directional.PartnerSmallGrid
import GrossCrossings.Directional.PartnerLargeVariance

/-!
# The whole coprime partner count on a fixed grid

A finite, explicit form of §§2–3 of short-partners-v21. Both ranges of
Möbius divisors are estimated for the original numerator count. No
bound on an exponential sum or on a discrepancy occurs as a hypothesis.
-/

namespace GrossCrossings.Directional.PartnerPoisson

open PartnerDecay PartnerScale Finset MeasureTheory
open scoped ContDiff ArithmeticFunction.Moebius

private theorem split_cost {ι : Type*} [Fintype ι] (F G : ι → ℝ) {d U V : ℝ}
    (hd : 0 < d) (hU : (∑ j, F j ^ 2) / d ≤ U) (hV : (∑ j, G j ^ 2) / d ≤ V) :
    (∑ j, (F j + G j) ^ 2) / d ≤ 2 * (U + V) := by
  calc
    _ ≤ (∑ j, 2 * (F j ^ 2 + G j ^ 2)) / d := by
      exact div_le_div_of_nonneg_right (sum_le_sum fun j _ => by
        nlinarith only [sq_nonneg (F j - G j)]) hd.le
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, mul_div_assoc, add_div]
      exact mul_le_mul_of_nonneg_left (add_le_add hU hV) (by norm_num)

/-- Smooth discrepancy with multiplicities on the full numerator grid.
The arithmetic scale is x / R². B bounds |E-D|, L bounds the support of ψ,
P is the integer division point and Z caps the short frequency products. -/
theorem coprime_grid {ψ : ℝ → ℝ} (hc : HasCompactSupport ψ) (hψ : ContDiff ℝ ∞ ψ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ {D : ℕ} [NeZero D] (s : Finset ℕ) (m : ℕ → ℕ) (P B Z : ℕ) (x R L M : ℝ),
      1 < D → 0 < P → 0 < x → 0 < R → x / R ^ 2 ≤ 1 →
      (∀ E ∈ s, 0 < E) → (∀ E ∈ s, ((E : ℤ)-D).natAbs ≤ B) →
      ⌈(P:ℝ)/(x / R ^ 2)⌉₊ * B ≤ Z →
      0 ≤ L → (∀ t, 0 ≤ ψ t) → (∀ t, ψ t ≠ 0 → 0 < t ∧ t ≤ L) → (∀ t, ψ t ≤ M) →
      let δ := x / R ^ 2
      let A := (tauPeak s : ℝ)
      let C := mainTerm s D 1 δ ψ m
      let tail := (M * L + (∫ t, ψ t)) * δ / P *
        ∑ E ∈ s, (E.divisors.card : ℝ) * m E
      let U := C₁ * (peak Z : ℝ) * δ * (∑ b ∈ Icc 1 P, (1/(b:ℝ) + B/((D:ℝ)*δ))) *
        ∑ E ∈ s, (E.divisors.card : ℝ) * (m E : ℝ)^2
      let V := C₂ * (peak (⌈(1:ℝ)/δ⌉₊ * B) : ℝ) * δ * (1 + B/((D:ℝ)*δ)) *
        ∑ E ∈ s, (m E : ℝ)^2
      (∑ j : ZMod D, (PartnerIncidence.smooth s m x R ψ D j.val -
        smoothMean s m x R (∫ z, ψ z) D)^2) / (D:ℝ) ≤
        2 * (U + (2*A*C*tail + A^2*V + tail^2)) := by
  obtain ⟨C₁,h₁,hsmall⟩ := partner_small_grid hc hψ
  obtain ⟨C₂,h₂,hgrid⟩ := partner_estimate_peak hc hψ
  refine ⟨C₁,C₂,h₁,h₂,?_⟩
  intro D _ s m P B Z x R L M hD hP hx hR hs hpos he hz hL hn ht hm δ A C tail U V
  have hδ : 0 < δ := by unfold δ; positivity
  have hV : (∑ j : ZMod D, (sample s 1 δ ψ m j - mainTerm s D 1 δ ψ m)^2) /
      (D:ℝ) ≤ V := by
    simpa only [V, Nat.cast_one, div_one, one_dvd, filter_true] using
      hgrid s 1 δ m B hD (le_refl 1) hδ hs he
  let J := (rowDivisors s D).filter (P < ·)
  have hJ : ∀ b ∈ J, (P:ℝ) < b := fun b hb => Nat.cast_lt.mpr (mem_filter.mp hb).2
  have hbig := partner_large_variance s J m hpos (Nat.cast_pos.mpr hP) hJ hδ hL hn ht hm hV
  have hsup : ∀ t, ψ t ≠ 0 → 0 ≤ t ∧ t ≤ L := fun t h => ⟨(ht t h).1.le,(ht t h).2⟩
  simp_rw [fun (j : ZMod D) => centered_eq_split s m D j P hx hR hpos hsup]
  exact split_cost _ _ (Nat.cast_pos.mpr (show 0 < D by omega))
    (hsmall s P δ m B Z hD hδ hs hpos he hz) hbig

end GrossCrossings.Directional.PartnerPoisson
