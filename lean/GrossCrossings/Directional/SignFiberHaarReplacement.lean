import GrossCrossings.Directional.SignFiberHaarPair
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Replacing two independent horizontal variables by Haar measure

The product law expresses independence. A uniform discrepancy on each
one-variable section is charged once per variable. With a discrepancy
given only for single arcs, splitting each intersection into two disjoint
arcs doubles each of the two charges.
-/

namespace GrossCrossings.Directional.SignFiberHaarReplacement

open MeasureTheory MeasureTheory.Measure Set SignFiberHaarPair

section General

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private theorem average_bound {μ : Measure X} [IsProbabilityMeasure μ]
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) {δ : ℝ}
    (h : ∀ x, |f x - g x| ≤ δ) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ δ := by
  rw [← integral_sub hf hg]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ _ : X, δ ∂μ := integral_mono (hf.sub hg).abs (integrable_const _) h
    _ = _ := by simp

/-- First replace the left marginal and then the right one. The two error
bounds may differ. The marginals may have atoms. -/
theorem replace_product {μ μ' : Measure X} {ν ν' : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    {E : Set (X × Y)} (hE : MeasurableSet E) {δ₁ δ₂ : ℝ}
    (hl : ∀ y, |μ.real ((fun x => (x,y)) ⁻¹' E) - μ'.real ((fun x => (x,y)) ⁻¹' E)| ≤ δ₁)
    (hr : ∀ x, |ν.real (Prod.mk x ⁻¹' E) - ν'.real (Prod.mk x ⁻¹' E)| ≤ δ₂) :
    |(μ.prod ν).real E - (μ'.prod ν').real E| ≤ δ₁ + δ₂ := by
  have hi (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
      Integrable (E.indicator (1 : X × Y → ℝ)) ρ := (integrable_const (1 : ℝ)).indicator hE
  refine (abs_sub_le _ ((μ'.prod ν).real E) _).trans (add_le_add ?_ ?_)
  · rw [← integral_indicator_one hE, ← integral_indicator_one hE,
      integral_prod_symm _ (hi (μ.prod ν)), integral_prod_symm _ (hi (μ'.prod ν))]
    apply average_bound (hi _).integral_prod_right (hi _).integral_prod_right
    intro y
    have hy := hl y
    rw [← integral_indicator_one (hE.preimage measurable_prodMk_right),
      ← integral_indicator_one (hE.preimage measurable_prodMk_right)] at hy
    exact hy
  · rw [← integral_indicator_one hE, ← integral_indicator_one hE,
      integral_prod _ (hi (μ'.prod ν)), integral_prod _ (hi (μ'.prod ν'))]
    apply average_bound (hi _).integral_prod_left (hi _).integral_prod_left
    intro x
    have hx := hr x
    rw [← integral_indicator_one (hE.preimage measurable_prodMk_left),
      ← integral_indicator_one (hE.preimage measurable_prodMk_left)] at hx
    exact hx

end General

open Metric

/-- The event for two horizontal sums with possibly different arc centers. -/
def event (a b : Circle) (ℓ : ℝ) : Set (Circle × Circle) :=
  {z | z.1 + z.2 ∈ closedBall a (ℓ/2) ∧ z.1 - z.2 ∈ closedBall b (ℓ/2)}

theorem measurable_event (a b : Circle) (ℓ : ℝ) : MeasurableSet (event a b ℓ) :=
  (measurableSet_closedBall.preimage (continuous_fst.add continuous_snd).measurable).inter
    (measurableSet_closedBall.preimage (continuous_fst.sub continuous_snd).measurable)

variable {μ ν : Measure Circle} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {a b : Circle} {ℓ δ ε : ℝ}

/-- A discrepancy of δ on each fixed-coordinate section costs at most 2δ. -/
theorem joint (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ 1)
    (hl : ∀ y, |μ.real ((fun x => (x,y)) ⁻¹' event a b ℓ) -
      volume.real ((fun x => (x,y)) ⁻¹' event a b ℓ)| ≤ δ)
    (hr : ∀ x, |ν.real (Prod.mk x ⁻¹' event a b ℓ) -
      volume.real (Prod.mk x ⁻¹' event a b ℓ)| ≤ δ) :
    |(μ.prod ν).real (event a b ℓ) - ℓ ^ 2| ≤ 2 * δ := by
  let _ := unit_probability
  have h := replace_product (measurable_event a b ℓ) hl hr
  rw [← two_mul] at h
  rw [← closed_arcs a b hℓ hℓ']
  exact h

/-- Fixing the second variable gives two translated arcs. -/
theorem left_section (a b y : Circle) (ℓ : ℝ) :
    (fun x => (x, y)) ⁻¹' event a b ℓ =
      closedBall (a-y) (ℓ/2) ∩ closedBall (b+y) (ℓ/2) := by
  ext x
  simp only [event, mem_preimage, mem_ofPred_eq, mem_inter_iff, mem_closedBall]
  rw [← dist_sub_right (x+y) a y, add_sub_cancel_right,
    ← dist_add_right (x-y) b y, sub_add_cancel]

/-- Fixing the first variable also reflects the second arc. -/
theorem right_section (a b x : Circle) (ℓ : ℝ) :
    Prod.mk x ⁻¹' event a b ℓ =
      closedBall (a-x) (ℓ/2) ∩ closedBall (x-b) (ℓ/2) := by
  ext y
  simp only [event, mem_preimage, mem_ofPred_eq, mem_inter_iff, mem_closedBall]
  rw [add_comm x y, ← dist_sub_right (y+x) a x, add_sub_cancel_right,
    ← dist_sub_left x y (x-b), sub_sub_cancel]

/-- A negative radius represents an empty arc. The disjointness includes
endpoints, since the measures being compared can have atoms. -/
def TwoArcs (S : Set Circle) : Prop :=
  ∃ (c d : Circle) (r q : ℝ), S = closedBall c r ∪ closedBall d q ∧
    Disjoint (closedBall c r) (closedBall d q)

/-- Uniform error on individual closed arcs. -/
def ArcError (μ : Measure Circle) (ε : ℝ) : Prop :=
  ∀ (c : Circle) (r : ℝ), |μ.real (closedBall c r) - volume.real (closedBall c r)| ≤ ε

omit [IsProbabilityMeasure ν] in
theorem two_error (hμ : ArcError μ ε) {S : Set Circle} (hS : TwoArcs S) :
    |μ.real S - volume.real S| ≤ 2 * ε := by
  obtain ⟨c, d, r, q, rfl, hd⟩ := hS
  rw [measureReal_union hd measurableSet_closedBall,
    measureReal_union hd measurableSet_closedBall, add_sub_add_comm, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (hμ c r) (hμ d q))

/-- When each intersection splits into at most two disjoint arcs, single-arc
errors of ε give a joint error of at most 4ε. -/
theorem joint_of_arcs (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ 1)
    (hμ : ArcError μ ε) (hν : ArcError ν ε)
    (hsplit : ∀ c d : Circle, TwoArcs (closedBall c (ℓ/2) ∩ closedBall d (ℓ/2))) :
    |(μ.prod ν).real (event a b ℓ) - ℓ ^ 2| ≤ 4 * ε := by
  rw [show 4 * ε = 2 * (2 * ε) by ring]
  apply joint hℓ hℓ'
  · intro y
    rw [left_section]
    exact two_error hμ (hsplit _ _)
  · intro x
    rw [right_section]
    exact two_error hν (hsplit _ _)

private theorem real_mem (x c r : ℝ) :
    (x : Circle) ∈ closedBall (c : Circle) r ↔
      ∃ j : ℤ, c + j - r ≤ x ∧ x ≤ c + j + r := by
  change x ∈ ((↑) : ℝ → Circle) ⁻¹' closedBall (c : Circle) r ↔ _
  rw [AddCircle.coe_real_preimage_closedBall_eq_iUnion]
  simp only [mem_iUnion, Real.closedBall_eq_Icc, mem_Icc, zsmul_eq_mul, mul_one]

private theorem lift_mem (z : Circle) (c r : ℝ) :
    z ∈ closedBall (c : Circle) r ↔
      ∃ x : ℝ, (x : Circle) = z ∧ c-r ≤ x ∧ x ≤ c+r := by
  constructor
  · intro hz
    let x : ℝ := AddCircle.equivIco 1 0 z
    have hx : (x : Circle) = z := AddCircle.coe_equivIco
    rw [← hx, real_mem] at hz
    obtain ⟨k, hl, hu⟩ := hz
    have hk : ((k : ℝ) : Circle) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨k, by simp⟩
    exact ⟨x - k, by rw [AddCircle.coe_sub, hk, sub_zero, hx], by linarith, by linarith⟩
  · rintro ⟨x, rfl, hl, hu⟩
    exact (real_mem x c r).mpr ⟨0, by simpa using hl, by simpa using hu⟩

private theorem proper_arcs {a b r : ℝ} (hab : a ≤ b) (hba : b < a+1) (hr : r < 1/2) :
    TwoArcs (closedBall (a : Circle) r ∩ closedBall (b : Circle) r) := by
  refine ⟨(((a+b)/2 : ℝ) : Circle), (((a+b-1)/2 : ℝ) : Circle),
    r - (b-a)/2, r - (a+1-b)/2, ?_, ?_⟩
  · ext z
    rw [mem_inter_iff, mem_union, lift_mem z a, lift_mem z ((a+b)/2),
      lift_mem z ((a+b-1)/2)]
    constructor
    · rintro ⟨⟨x, rfl, hx, hx'⟩, hb⟩
      obtain ⟨k, hk, hk'⟩ := (real_mem x b r).mp hb
      have hk1 : (-2 : ℤ) < k := by exact_mod_cast (show (-2:ℝ) < k by linarith)
      have hk2 : k < 1 := by exact_mod_cast (show (k:ℝ) < 1 by linarith)
      have hcases : k = 0 ∨ k = -1 := by omega
      rcases hcases with rfl | rfl
      · norm_num at hk hk'
        exact Or.inl ⟨x, rfl, by linarith, by linarith⟩
      · norm_num at hk hk'
        exact Or.inr ⟨x, rfl, by linarith, by linarith⟩
    · rintro (⟨x, rfl, hx, hx'⟩ | ⟨x, rfl, hx, hx'⟩)
      · refine ⟨⟨x, rfl, by linarith, by linarith⟩, (real_mem x b r).mpr ⟨0, ?_, ?_⟩⟩ <;>
          norm_num <;> linarith
      · refine ⟨⟨x, rfl, by linarith, by linarith⟩, (real_mem x b r).mpr ⟨-1, ?_, ?_⟩⟩ <;>
          norm_num <;> linarith
  · refine Set.disjoint_left.mpr ?_
    intro z hl hu
    rw [lift_mem] at hl hu
    obtain ⟨x, hx, hxl, hxu⟩ := hl
    obtain ⟨y, hy, hyl, hyu⟩ := hu
    have hxi : x ∈ Ico (a-r) (a-r+1) := ⟨by linarith, by linarith⟩
    have hyi : y ∈ Ico (a-r) (a-r+1) := ⟨by linarith, by linarith⟩
    have hxy := (AddCircle.coe_eq_coe_iff_of_mem_Ico hxi hyi).mp (hx.trans hy.symm)
    linarith

/-- Two closed arcs of equal radius meet in at most two disjoint closed arcs. -/
theorem split_intersection (r : ℝ) (c d : Circle) :
    TwoArcs (closedBall c r ∩ closedBall d r) := by
  by_cases hr : r < 1/2
  · let a : ℝ := AddCircle.equivIco 1 0 c
    let b : ℝ := AddCircle.equivIco 1 a d
    have hb : b ∈ Ico a (a+1) := (AddCircle.equivIco 1 a d).property
    have ha' : (a : Circle) = c := AddCircle.coe_equivIco
    have hb' : (b : Circle) = d := AddCircle.coe_equivIco
    rw [← ha', ← hb']
    exact proper_arcs hb.1 hb.2 hr
  · have hd : closedBall d r = univ :=
      AddCircle.closedBall_eq_univ_of_half_period_le 1 one_ne_zero d (by simpa using le_of_not_gt hr)
    refine ⟨c, d, r, -1, ?_, ?_⟩
    · rw [hd, inter_univ, closedBall_eq_empty.mpr (by norm_num : (-1:ℝ) < 0), union_empty]
    · rw [closedBall_eq_empty.mpr (by norm_num : (-1:ℝ) < 0)]
      exact disjoint_empty _

/-- Single-arc discrepancy for each independent marginal suffices.
This includes atomic measures and closed endpoints. -/
theorem joint_arc_error {μ ν : Measure Circle}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : Circle} {ℓ ε : ℝ} (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ 1)
    (hμ : ArcError μ ε) (hν : ArcError ν ε) :
    |(μ.prod ν).real (event a b ℓ) - ℓ ^ 2| ≤ 4 * ε :=
  joint_of_arcs hℓ hℓ' hμ hν (split_intersection _)

end GrossCrossings.Directional.SignFiberHaarReplacement
