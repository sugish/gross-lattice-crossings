import GrossCrossings.Directional.EndpointLimit

/-!
# Summing the middle band and removing the low frequencies

The input is a pointwise Fourier decomposition, a uniform low-frequency
estimate on primes and a local middle-frequency estimate on integers.
The same estimates apply to each member of a pair of tests.
-/

namespace GrossCrossings.Directional.EndpointLimit

open Filter Finset Arrival
open scoped Topology
noncomputable section

abbrev Signal := ℝ → ℕ → ℂ
abbrev Count := ℝ → ℕ → ℝ

/-- The partition may vary with P. The bound is for all the integers
in each interval, before the restriction to primes. -/
def LocalSaving (M : Signal) (P C δ : ℝ) : Prop :=
  ∃ S : Finset (Finset ℕ), (S.biUnion id = Ioc ⌊P⌋₊ ⌊2*P⌋₊) ∧
    Set.PairwiseDisjoint (↑S : Set (Finset ℕ)) id ∧
      ∀ I ∈ S, (∑ i ∈ I, ‖M P i‖^2) ≤ C/P^δ * I.card

theorem aggregate {M : Signal} {P C δ : ℝ} (hp : 0 < P) (hc : 0 ≤ C)
    (h : LocalSaving M P C δ) :
    (∑ i ∈ Ioc ⌊P⌋₊ ⌊2*P⌋₊, ‖M P i‖^2) ≤ (2*C) * P^(1-δ) := by
  obtain ⟨S, he, hd, hb⟩ := h
  have hcard : ((S.biUnion id).card : ℝ) ≤ 2*P := by
    rw [he, Nat.card_Ioc]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
  rw [← he, sum_biUnion hd]
  calc
    _ ≤ ∑ I ∈ S, C/P^δ * I.card := sum_le_sum hb
    _ = C/P^δ * ((S.biUnion id).card : ℝ) := by
      rw [← mul_sum, card_biUnion hd]
      simp
    _ ≤ C/P^δ * (2*P) := mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = _ := by rw [Real.rpow_sub hp, Real.rpow_one]; ring

/-- Analytic input for one test. The main term may depend on a
congruence class of p. No high-frequency error bound is assumed. -/
structure Bands (F main : Count) (high : Signal) where
  low : Signal
  middle : Signal
  C : ℝ
  δ : ℝ
  hc : 0 ≤ C
  hd : 0 < δ
  decomposition : ∀ᶠ P in atTop, ∀ p ∈ dyadic P,
    ↑(F P p) = low P p + middle P p + high P p
  uniform : ∀ᶠ P in atTop, ∀ p ∈ dyadic P,
    ‖low P p - ↑(main P p)‖^2 ≤ C/P^δ
  localSaving : ∀ᶠ P in atTop, LocalSaving middle P C δ

/-- One coordinate of (P4). -/
theorem Bands.residual {F main : Count} {high : Signal} (s : Bands F main high) :
    Tendsto (fun P => ms (dyadic P) (fun i => high P i - ↑(F P i - main P i)))
      atTop (𝓝 0) := by
  have hm : Tendsto (fun P => ms (dyadic P) (s.middle P)) atTop (𝓝 0) := by
    refine on_primes (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) s.hc) s.hd ?_
    filter_upwards [s.localSaving, eventually_gt_atTop (0:ℝ)] with P h hP
    exact aggregate hP s.hc h
  have hl : Tendsto (fun P : ℝ => s.C/P^s.δ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop s.hd)
  have hu : Tendsto (fun P => 2 * (s.C/P^s.δ + ms (dyadic P) (s.middle P)))
      atTop (𝓝 0) := by simpa using (hl.add hm).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun P => ms_nonneg _ _) ?_
  filter_upwards [s.decomposition, s.uniform, eventually_ge_atTop (8192:ℝ)] with P h hu' hP
  have hc := large_sample hP
  have hpoint (p : ℕ) (hp : p ∈ dyadic P) :
      ‖high P p - ↑(F P p - main P p)‖^2 ≤
        2 * (s.C/P^s.δ + ‖s.middle P p‖^2) := by
    have he : high P p - ↑(F P p - main P p) =
        -((s.low P p - ↑(main P p)) + s.middle P p) := by
      rw [Complex.ofReal_sub, h p hp]
      ring
    rw [he, norm_neg]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    nlinarith only [sq_nonneg (‖s.low P p - ↑(main P p)‖ - ‖s.middle P p‖), hu' p hp]
  refine (div_le_div_of_nonneg_right (sum_le_sum hpoint) hc.le).trans_eq ?_
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
  unfold ms
  field_simp

/-- Both coordinates simultaneously, also for the restricted family. -/
theorem p4 {F G A B : Count} {f g : Signal} (s : Bands F A f) (t : Bands G B g) :
    Tendsto (fun P => error (dyadic P) (fun i => F P i - A P i)
      (fun i => G P i - B P i) (f P) (g P)) atTop (𝓝 0) := by
  simpa only [error, zero_add] using s.residual.add t.residual

end
end GrossCrossings.Directional.EndpointLimit
