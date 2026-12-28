import GrossCrossings.Directional.HaarMarkedNormal

/-! # The marked primitive-pair formula in dimension three

Equation (4) of the full-law manuscript, for the orthogonal displacement
in the positive completion. This is the intensity of all ordered primitive
pairs, before imposing any successive-minimum or Voronoi restrictions.
-/
namespace GrossCrossings.Directional.HaarMarked
open MeasureTheory Set HaarUnfold ThreeZetaIntensity
open HaarGroup (surfaceSL)
open scoped ENNReal
noncomputable section

theorem volume_square : volume square = 1 := by
  rw [square, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
  simp

/-- Counting measure on the marked pairs of a given lattice. -/
def marked (g : G 3) : Measure (Pair × Mark) :=
  Measure.sum fun p : Pr g => Measure.dirac (p.val,mark g p)

theorem marked_apply (g : G 3) {s : Set (Pair × Mark)} (hs : MeasurableSet s) :
    marked g s = ∑' p : Pr g, s.indicator (1 : Pair × Mark → ℝ≥0∞) (p.val,mark g p) := by
  rw [marked,Measure.sum_apply _ hs]
  exact tsum_congr (fun _ => Measure.dirac_apply' _ hs)

variable [MeasurableSpace (G 3)] [BorelSpace (G 3)] {D : Set (G 3)}

/-- Product Lebesgue intensity for all ordered saturated pairs with their
intrinsic torus marks, before imposing any shortest-pair test. -/
theorem mean (hD : IsFundamentalDomain (Γ 3).op D (surfaceSL 3))
    {f : Pair × Mark → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun g : G 3 => ∑' p : Pr g, f (p.val,mark g p)) ∧
      (∫⁻ g, ∑' p : Pr g, f (p.val,mark g p) ∂HaarLaw.probability D) =
        primitiveIntensity * ∫⁻ p, ∫⁻ m in square, f (p,m) := by
  let F (u : Pair × Mark) := f (u.1,shift u.2 (correction u.1))
  have hF : Measurable F :=
    hf.comp (measurable_fst.prodMk (measurable_shift.comp
      (measurable_snd.prodMk (measurable_correction.comp measurable_fst))))
  have he : avg F = avg f := funext (avg_shift hf correction)
  have H := pivot_mean hD hF
  rw [he] at H
  exact H

/-- The Borel-set version includes unbounded sets and sets of infinite intensity. -/
theorem law (hD : IsFundamentalDomain (Γ 3).op D (surfaceSL 3))
    {s : Set (Pair × Mark)} (hs : MeasurableSet s) :
    Measurable (fun g : G 3 => marked g s) ∧
      (∫⁻ g, marked g s ∂HaarLaw.probability D) =
        primitiveIntensity * volume.prod (volume.restrict square) s := by
  have hf : Measurable (s.indicator (1 : Pair × Mark → ℝ≥0∞)) := measurable_one.indicator hs
  simp_rw [fun g => marked_apply g hs]
  rw [← lintegral_indicator_one hs,lintegral_prod _ hf.aemeasurable]
  exact mean hD hf

/-- Every Borel restriction on the mark gives its area fraction of the pair mean. -/
theorem rectangle (hD : IsFundamentalDomain (Γ 3).op D (surfaceSL 3))
    {s : Set Pair} {T : Set Mark} (hs : MeasurableSet s)
    (hT : MeasurableSet T) (hsub : T ⊆ square) :
    (∫⁻ g, marked g (s ×ˢ T) ∂HaarLaw.probability D) =
      primitiveIntensity * (volume s * volume T) := by
  rw [(law hD (hs.prod hT)).2,Measure.prod_prod,Measure.restrict_apply hT,
    inter_eq_self_of_subset_left hsub]

/-- There is a common Haar probability space for every test. -/
theorem exists_law :
    ∃ D : Set (G 3), MeasurableSet D ∧ IsFundamentalDomain (Γ 3).op D (surfaceSL 3) ∧
      IsProbabilityMeasure (HaarLaw.probability D) ∧
      ∀ s : Set (Pair × Mark), MeasurableSet s →
        Measurable (fun g : G 3 => marked g s) ∧
          (∫⁻ g, marked g s ∂HaarLaw.probability D) =
            primitiveIntensity * volume.prod (volume.restrict square) s := by
  obtain ⟨D,h,hD⟩ := HaarAverage.domain 3
  exact ⟨D,h,hD,HaarLaw.isProbability hD,fun _ hs => law hD hs⟩

end
end GrossCrossings.Directional.HaarMarked
