import GrossCrossings.Directional.PartnerDenseBox
import GrossCrossings.Directional.PartnerSparseBox
import GrossCrossings.Directional.PartnerSparseBoxSharp
import GrossCrossings.Directional.PartnerGridScaleOccupied
import GrossCrossings.Directional.PartnerComparable
import GrossCrossings.Directional.FullDFTScaledLaw
import GrossCrossings.Directional.SourceMassRect

/-!
# One-seventh law for the actual weighted integer count

The source is a parity-resolved sum on the full integer plane, grouped
by determinant before squaring, and supported on unit numerators. The
partner count uses the half-open test on integer gaps. No fourth moment,
density, discrepancy, lower bound or finite-support hypothesis is needed.
The law concerns positive occupancy, not the distribution at equality.
-/

open Finset Filter
open scoped Topology ContDiff

namespace GrossCrossings.Directional.PartnerLaw
open FullDFT PartnerSieve PartnerScale PartnerIncidence

noncomputable section

variable (Ω : Rect) (φ : Plane → ℝ) (ρ : Parity)

theorem nonneg (R : ℝ) (D j : ℕ) :
    0 ≤ intrinsicWeight Ω φ ρ R D j := by
  unfold intrinsicWeight
  split
  · exact le_rfl
  split <;> positivity

theorem source_lower (hc : HasCompactSupport φ) (hs : Continuous φ)
    (hp : ∀ x, 0 ≤ φ x) (hn : φ ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ R in atTop, ∀ ρ : Parity,
      d * weightScale R ≤ Real.log R ^ 2 *
        total (Ω.support R) (intrinsicWeight Ω φ ρ R) := by
  obtain ⟨J,V,hJ,hV⟩ := support_exists hc
  obtain ⟨d,hd,hl⟩ := SourceMass.rect_lower Ω hc hs hp hn hJ
  refine ⟨d,hd,?_⟩
  filter_upwards [hV,hl] with R hv h
  intro ρ
  rw [← grid_intrinsic Ω (hv.1 ρ)]
  exact h ρ V (hv.1 ρ) hv.2.1 hv.2.2

theorem source_pos (hc : HasCompactSupport φ) (hs : Continuous φ)
    (hp : ∀ x, 0 ≤ φ x) (hn : φ ≠ 0) :
    ∀ᶠ R in atTop, 0 < total (Ω.support R) (intrinsicWeight Ω φ ρ R) := by
  obtain ⟨d,hd,hl⟩ := source_lower Ω φ hc hs hp hn
  filter_upwards [hl,eventually_gt_atTop (1:ℝ)] with R h hr
  exact mass_pos hd (weightScale_pos (zero_lt_one.trans hr))
    (sq_pos_of_pos (Real.log_pos hr)) (h ρ)

theorem fourth (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ R in atTop, ∀ D ∈ Ω.support R, ∀ [NeZero D],
        (∑ j : ZMod D, intrinsicWeight Ω φ ρ R D j.val ^ 2) / (D : ℝ) ≤
          (C * R^ε * h R * (Ω.mult R D : ℝ)^2)^2 := by
  intro ε hε
  obtain ⟨C,hC,hf⟩ := intrinsic_bound Ω hc hs hε
  exact ⟨C,hC,hf.mono fun _ h => h ρ⟩

/-- The integer model, including multiplicities on both sides. -/
def hit (a b x R : ℝ) : ℝ :=
  PartnerScale.probability (Ω.support R) (K (Ω.support R) (Ω.mult R) a b x)
    (intrinsicWeight Ω φ ρ R)

variable {η a b c C : ℝ}

theorem fixed (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ)
    (hp : ∀ x, 0 ≤ φ x) (hn : φ ≠ 0)
    (ha : 0 < a) (hab : a < b) (he : η ≠ 1/7) :
    Tendsto (fun R => hit Ω φ ρ a b (X η R) R) atTop (𝓝 (if η < 1/7 then 0 else 1)) := by
  obtain ⟨d,hd,hl⟩ := source_lower Ω φ hc hs.continuous hp hn
  have hw : ∀ᶠ R in atTop, ∀ D ∈ Ω.support R, ∀ j ∈ range D, 0 ≤ intrinsicWeight Ω φ ρ R D j :=
    Eventually.of_forall fun R D _ j _ => nonneg Ω φ ρ R D j
  have hf := fourth Ω φ ρ hc hs
  have ht := hl.mono fun _ h => h ρ
  split
  · rename_i hη
    exact Ω.sparse_probability hη ha (ha.trans hab) hd _ hw hf Ω.mult_grid ht
  · rename_i hη
    rcases le_or_gt η 1 with hl' | hl'
    · exact Ω.dense_probability (lt_of_le_of_ne (not_lt.mp hη) he.symm) hl'
        ha hab hd _ hw hf ht
    exact PartnerGridScale.probability_one Ω hl' hab _ (source_pos Ω φ ρ hc hs.continuous hp hn)

/-- The ratio of the actual width to the nominal power need not converge. -/
theorem comparable (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ)
    (hp : ∀ x, 0 ≤ φ x) (hn : φ ≠ 0)
    (ha : 0 < a) (hab : a < b) (he : η ≠ 1/7) (hl : 0 < c)
    {x : ℝ → ℝ} (hx : ∀ᶠ R in atTop, c * X η R ≤ x R ∧ x R ≤ C * X η R) :
    Tendsto (fun R => hit Ω φ ρ a b (x R) R) atTop (𝓝 (if η < 1/7 then 0 else 1)) :=
  PartnerComparable.comparable Ω.support Ω.mult (intrinsicWeight Ω φ ρ) hl ha hab
    (Eventually.of_forall fun R D _ j _ => nonneg Ω φ ρ R D j)
    (fun _ _ hu huv => fixed Ω φ ρ hc hs hp hn hu huv he) hx

/-- Physical normalization h = k R^(-6/7) for any fixed k > 0. -/
theorem threshold (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ)
    (hp : ∀ x, 0 ≤ φ x) (hn : φ ≠ 0) {k : ℝ} (hk : 0 < k)
    (ha : 0 < a) (hab : a < b) (he : η ≠ 1/7) (hl : 0 < c)
    {x : ℝ → ℝ} (hx : ∀ᶠ R in atTop, c * X η R ≤ x R ∧ x R ≤ C * X η R) :
    Tendsto (fun R => scaledProbability Ω φ ρ k R a b (x R))
      atTop (𝓝 (if η < 1/7 then 0 else 1)) :=
  tendsto_scaled Ω φ ρ hk (comparable (dilate Ω k hk) (rescale φ k) ρ
    (rescale_compact hk hc) (rescale_smooth k hs) (rescale_nonneg k hp)
    (rescale_ne hk hn) ha hab he hl hx)

end
end GrossCrossings.Directional.PartnerLaw
