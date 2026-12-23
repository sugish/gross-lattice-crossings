import GrossCrossings.Directional.ThreeConditionalPortmanteau

/-!
# Conditional limits from a lower-box CDF

The CDF identity on lower closed boxes implies support in the cube by
taking every endpoint equal to one. It also rules out atoms on every
coordinate face. No hypothesis on shifted or degenerate interior boxes
and no separate support hypothesis are required.
-/

namespace GrossCrossings.Directional.ThreeConditionalLower

open MeasureTheory Set Filter Topology ThreeConditionalPortmanteau

noncomputable section

variable {Ω ι J : Type*} [MeasurableSpace Ω] [Fintype J]
    {μ : ProbabilityMeasure Ω} {μs : ι → ProbabilityMeasure Ω} {L : Filter ι}
    {E : Set Ω} {f : J → Ω → ℝ}

/-- Only lower boxes, including the full cube and endpoints at zero. -/
def LowerLaw (μ : ProbabilityMeasure Ω) (E : Set Ω) (f : J → Ω → ℝ) : Prop :=
  ∀ b : J → ℝ, (∀ j, b j ∈ Icc 0 1) →
    (μ : Measure Ω).real (E ∩ box f (fun _ => 0) b) =
      (∏ j, b j) * (μ : Measure Ω).real E

theorem measurable_lower (hmE : MeasurableSet E) (hmeas : ∀ j, Measurable (f j))
    (b : J → ℝ) : MeasurableSet (E ∩ box f (fun _ => 0) b) := by
  apply hmE.inter
  have he : box f (fun _ => 0) b = ⋂ j, f j ⁻¹' Icc 0 (b j) := by
    ext x
    rw [mem_iInter]
    rfl
  rw [he]
  exact MeasurableSet.iInter fun j => (hmeas j) measurableSet_Icc

/-- The full cube exhausts the conditioning event up to a null set. -/
theorem support (hmE : MeasurableSet E) (hmeas : ∀ j, Measurable (f j))
    (hlaw : LowerLaw μ E f) :
    ∀ᵐ x ∂(μ : Measure Ω), x ∈ E → ∀ j, f j x ∈ Icc 0 1 := by
  let T := E ∩ box f (fun _ => 0) (fun _ => 1)
  have hT : (μ : Measure Ω).real T = (μ : Measure Ω).real E := by
    simpa only [Finset.prod_const_one, one_mul] using
      hlaw (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
  have hnull : (μ : Measure Ω) (E \ T) = 0 := by
    rw [← measureReal_eq_zero_iff (measure_ne_top _ _),
      measureReal_sdiff (show T ⊆ E from inter_subset_left)
        (measurable_lower hmE hmeas _), hT, sub_self]
  have hgood : ∀ᵐ x ∂(μ : Measure Ω), x ∉ E \ T := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hnull
  filter_upwards [hgood] with x hx he
  have hmem : x ∈ T := by
    by_contra hn
    exact hx ⟨he, hn⟩
  exact hmem.2

/-- Intersect with the whole cube first. A coordinate threshold then
amounts to changing a single endpoint of the lower box. -/
def below (E : Set Ω) (f : J → Ω → ℝ) (j : J) (c : ℝ) : Set Ω :=
  (E ∩ box f (fun _ => 0) (fun _ => 1)) ∩ {x | f j x ≤ c}

theorem measurable_below (hmE : MeasurableSet E) (hmeas : ∀ j, Measurable (f j))
    (j : J) (c : ℝ) : MeasurableSet (below E f j c) :=
  (measurable_lower hmE hmeas _).inter ((hmeas j) measurableSet_Iic)

theorem marginal (hlaw : LowerLaw μ E f) (j : J) {c : ℝ} (hc : c ∈ Icc 0 1) :
    (μ : Measure Ω).real (below E f j c) = c * (μ : Measure Ω).real E := by
  classical
  let b : J → ℝ := fun i => if i = j then c else 1
  have hbox : below E f j c = E ∩ box f (fun _ => 0) b := by
    ext x
    constructor
    · rintro ⟨⟨hx, hx'⟩, hy⟩
      refine ⟨hx, ?_⟩
      intro i
      by_cases hi : i = j
      · subst i
        exact ⟨(hx' j).1, by simpa only [b, if_pos rfl] using (show f j x ≤ c from hy)⟩
      · simpa only [b, if_neg hi] using (hx' i)
    · rintro ⟨hx, hx'⟩
      have hj : f j x ∈ Icc 0 c := by simpa only [b, if_pos rfl] using hx' j
      refine ⟨⟨hx, ?_⟩, hj.2⟩
      intro i
      by_cases hi : i = j
      · subst i
        exact ⟨hj.1, hj.2.trans hc.2⟩
      · simpa only [b, if_neg hi] using hx' i
  have hb (i : J) : b i ∈ Icc 0 1 := by
    by_cases hi : i = j
    · simpa only [b, if_pos hi] using hc
    · simp [b, hi]
  have he : (∏ i, b i) = c := by
    exact (Finset.prod_ite_eq' Finset.univ j (fun _ => c)).trans (if_pos (Finset.mem_univ _))
  rw [hbox, hlaw b hb, he]

/-- A face at zero is already covered by a zero-mass lower box.
For a positive threshold c, take the difference of lower boxes ending
at c and at max(0,c-ε). -/
theorem no_atom (hmE : MeasurableSet E) (hmeas : ∀ j, Measurable (f j))
    (hlaw : LowerLaw μ E f) (j : J) {c : ℝ} (hc : c ∈ Icc 0 1) :
    ∀ᵐ x ∂(μ : Measure Ω), x ∈ E → f j x ≠ c := by
  let T := (E ∩ box f (fun _ => 0) (fun _ => 1)) ∩ {x | f j x = c}
  have ht : T ⊆ below E f j c := fun _ hx => ⟨hx.1, le_of_eq hx.2⟩
  have hle : (μ : Measure Ω).real T ≤ 0 := by
    rcases hc.1.eq_or_lt with he | hp
    · exact (measureReal_mono ht).trans (by rw [marginal hlaw j hc, ← he, zero_mul])
    apply le_of_forall_pos_le_add
    intro ε hε
    let d := max 0 (c - ε)
    have hd : d < c := max_lt hp (sub_lt_self _ hε)
    have hd' : d ∈ Icc 0 1 := ⟨le_max_left _ _, hd.le.trans hc.2⟩
    have hi : below E f j d ⊆ below E f j c :=
      fun _ hx => ⟨hx.1, le_trans hx.2 hd.le⟩
    have hs : T ⊆ below E f j c \ below E f j d := by
      intro x hx
      refine ⟨ht hx, fun hh => ?_⟩
      have he : f j x = c := hx.2
      exact hd.not_ge (he.ge.trans hh.2)
    refine (measureReal_mono hs).trans ?_
    rw [measureReal_sdiff hi (measurable_below hmE hmeas j d),
      marginal hlaw j hc, marginal hlaw j hd', ← sub_mul, zero_add]
    have hε' : c - d ≤ ε := by linarith [show c - ε ≤ d from le_max_right _ _]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hd.le) measureReal_le_one).trans hε'
  have hz : (μ : Measure Ω) T = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm hle measureReal_nonneg)
  have hav : ∀ᵐ x ∂(μ : Measure Ω), x ∉ T := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hz
  filter_upwards [support hmE hmeas hlaw, hav] with x hx hx' he hface
  exact hx' ⟨⟨he, hx he⟩, hface⟩

variable [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]

/-- All hypotheses on the distribution of the limiting coordinates are
contained in the lower-box formula. Coordinate continuity is only required
almost everywhere inside E. -/
theorem product_cdf (h : Tendsto μs L (𝓝 μ))
    (hE : (μ : Measure Ω) (frontier E) = 0) (hp : 0 < (μ : Measure Ω).real E)
    (hmE : MeasurableSet E) (hmeas : ∀ j, Measurable (f j))
    (hf : ∀ j, ∀ᵐ x ∂(μ : Measure Ω), x ∈ interior E → ContinuousAt (f j) x)
    (hlaw : LowerLaw μ E f) (b : J → ℝ) (hb : ∀ j, b j ∈ Icc 0 1) :
    (∀ᶠ i in L, 0 < (μs i : Measure Ω).real E) ∧
      Tendsto (fun i => conditional (μs i) E (box f (fun _ => 0) b)) L (𝓝 (∏ j, b j)) := by
  have hface (j : J) :
      ∀ᵐ x ∂(μ : Measure Ω), x ∈ interior E → f j x ≠ 0 ∧ f j x ≠ b j := by
    filter_upwards [no_atom hmE hmeas hlaw j (c := 0) ⟨le_rfl, zero_le_one⟩,
      no_atom hmE hmeas hlaw j (hb j)] with x hx hy hi
    exact ⟨hx (interior_subset hi), hy (interior_subset hi)⟩
  have hh := closed_box (a := fun _ => 0) h hE hp hf hface
  have heq : conditional μ E (box f (fun _ => 0) b) = ∏ j, b j := by
    rw [conditional, hlaw b hb, mul_div_cancel_right₀ _ hp.ne']
  rwa [heq] at hh

end

end GrossCrossings.Directional.ThreeConditionalLower
