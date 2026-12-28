import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Conditional probabilities from weak convergence on the sample space

Work on the space carrying the measures, before evaluating the statistics.
For a conditional limit the observables only need to be continuous almost
everywhere inside the conditioning event. They may jump at ties and may
be assigned arbitrary values outside. All sets and thresholds are fixed.
-/

namespace GrossCrossings.Directional.ThreeConditionalPortmanteau

open MeasureTheory Set Filter Topology

noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    {μ : ProbabilityMeasure Ω} {μs : ι → ProbabilityMeasure Ω} {L : Filter ι}
    {E A : Set Ω}

/-- Probability of A conditional on E. Positivity is proved eventually
for the approximating measures, so no convention at zero is needed. -/
def conditional (ν : ProbabilityMeasure Ω) (E A : Set Ω) : ℝ :=
  (ν : Measure Ω).real (E ∩ A) / (ν : Measure Ω).real E

/-- Within the conditioning event only its interior has to be examined. -/
theorem null_inter (hE : (μ : Measure Ω) (frontier E) = 0)
    (hA : ∀ᵐ x ∂(μ : Measure Ω), x ∈ interior E → x ∉ frontier A) :
    (μ : Measure Ω) (frontier (E ∩ A)) = 0 := by
  have h : ∀ᵐ x ∂(μ : Measure Ω), x ∉ frontier E := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hE
  have h' : ∀ᵐ x ∂(μ : Measure Ω), x ∉ frontier (E ∩ A) := by
    filter_upwards [h, hA] with x hx ha hx'
    rcases frontier_inter_subset E A hx' with h₁ | h₂
    · exact hx h₁.1
    · have hi : x ∈ interior E := by
        by_contra hn
        exact hx ⟨h₂.1, hn⟩
      exact ha hi h₂.2
  simpa only [ae_iff, not_not, ofPred_mem_eq] using h'

omit [MeasurableSpace Ω] in
/-- A local form of the frontier inclusion for preimages. -/
theorem frontier_at {Y : Type*} [TopologicalSpace Y] {f : Ω → Y} {S : Set Y} {x : Ω}
    (hf : ContinuousAt f x) (hx : x ∈ frontier (f ⁻¹' S)) :
    f x ∈ frontier S := by
  constructor
  · apply mem_closure_iff_nhds.mpr
    intro U hU
    obtain ⟨y, hy, hy'⟩ := (mem_closure_iff_nhds.mp hx.1) _ (hf.preimage_mem_nhds hU)
    exact ⟨f y, hy, hy'⟩
  · intro hi
    exact hx.2 (mem_interior_iff_mem_nhds.mpr
      (hf.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hi)))

variable [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]

/-- A fixed event classified by the limiting measure alone. -/
theorem event (h : Tendsto μs L (𝓝 μ)) (hA : (μ : Measure Ω) (frontier A) = 0) :
    Tendsto (fun i => (μs i : Measure Ω).real A) L (𝓝 ((μ : Measure Ω).real A)) :=
  (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure Ω) A)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hA)

/-- The conditioning event and the subevent are continuity sets. -/
theorem subevent (h : Tendsto μs L (𝓝 μ)) (hAE : A ⊆ E)
    (hE : (μ : Measure Ω) (frontier E) = 0) (hA : (μ : Measure Ω) (frontier A) = 0)
    (hp : 0 < (μ : Measure Ω).real E) :
    (∀ᶠ i in L, 0 < (μs i : Measure Ω).real E) ∧
      Tendsto (fun i => conditional (μs i) E A) L (𝓝 (conditional μ E A)) := by
  have he := event h hE
  simp only [conditional, inter_eq_self_of_subset_right hAE]
  exact ⟨he.eventually (lt_mem_nhds hp), (event h hA).div he hp.ne'⟩

/-- Conditional convergence without any regularity of A away from E. -/
theorem given (h : Tendsto μs L (𝓝 μ))
    (hE : (μ : Measure Ω) (frontier E) = 0)
    (hp : 0 < (μ : Measure Ω).real E)
    (hA : ∀ᵐ x ∂(μ : Measure Ω), x ∈ interior E → x ∉ frontier A) :
    (∀ᶠ i in L, 0 < (μs i : Measure Ω).real E) ∧
      Tendsto (fun i => conditional (μs i) E A) L (𝓝 (conditional μ E A)) := by
  have he := event h hE
  exact ⟨he.eventually (lt_mem_nhds hp), (event h (null_inter hE hA)).div he hp.ne'⟩

/-- The target space need not carry a probability measure. The hypotheses
are expressed entirely on the source space. -/
theorem statistic {Y : Type*} [TopologicalSpace Y] {f : Ω → Y} {S : Set Y}
    (h : Tendsto μs L (𝓝 μ)) (hE : (μ : Measure Ω) (frontier E) = 0)
    (hp : 0 < (μ : Measure Ω).real E)
    (hf : ∀ᵐ x ∂(μ : Measure Ω), x ∈ interior E → ContinuousAt f x)
    (hs : ∀ᵐ x ∂(μ : Measure Ω), x ∈ interior E → f x ∉ frontier S) :
    (∀ᶠ i in L, 0 < (μs i : Measure Ω).real E) ∧
      Tendsto (fun i => conditional (μs i) E (f ⁻¹' S)) L (𝓝 (conditional μ E (f ⁻¹' S))) := by
  apply given h hE hp
  filter_upwards [hf, hs] with x hx hx' hi hmem
  exact hx' hi (frontier_at (hx hi) hmem)

variable {J : Type*} [Finite J] {f : J → Ω → ℝ} {a b : J → ℝ}

/-- Inverse image of a finite-dimensional closed box. -/
def box (f : J → Ω → ℝ) (a b : J → ℝ) : Set Ω :=
  {x | ∀ j, f j x ∈ Icc (a j) (b j)}

omit [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω] in
/-- A continuity point off every face is not on the boundary of the test.
This also handles degenerate intervals. -/
theorem off_faces {x : Ω} (hf : ∀ j, ContinuousAt (f j) x)
    (hface : ∀ j, f j x ≠ a j ∧ f j x ≠ b j) : x ∉ frontier (box f a b) := by
  intro hx
  have hmem (j : J) : f j x ∈ Icc (a j) (b j) := by
    by_contra hn
    have ht : (f j) ⁻¹' (Icc (a j) (b j))ᶜ ∈ 𝓝 x :=
      (hf j).preimage_mem_nhds (isClosed_Icc.isOpen_compl.mem_nhds hn)
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.mp hx.1 _ ht
    exact hy (hy' j)
  apply hx.2
  apply mem_interior_iff_mem_nhds.mpr
  change ∀ᶠ y in 𝓝 x, ∀ j, f j y ∈ Icc (a j) (b j)
  apply eventually_all.mpr
  intro j
  have h₁ := (hmem j).1.lt_of_ne (Ne.symm (hface j).1)
  have h₂ := (hmem j).2.lt_of_ne (hface j).2
  exact (hf j).preimage_mem_nhds (Icc_mem_nhds h₁ h₂)

/-- A conditional box law from coordinatewise continuity and absence of
atoms on the faces *within* the conditioning event. In particular one can
take J = Fin 3 for the three marked observables. -/
theorem closed_box (h : Tendsto μs L (𝓝 μ))
    (hE : (μ : Measure Ω) (frontier E) = 0) (hp : 0 < (μ : Measure Ω).real E)
    (hf : ∀ j, ∀ᵐ x ∂(μ : Measure Ω), x ∈ interior E → ContinuousAt (f j) x)
    (hface : ∀ j, ∀ᵐ x ∂(μ : Measure Ω), x ∈ interior E → f j x ≠ a j ∧ f j x ≠ b j) :
    (∀ᶠ i in L, 0 < (μs i : Measure Ω).real E) ∧
      Tendsto (fun i => conditional (μs i) E (box f a b)) L (𝓝 (conditional μ E (box f a b))) := by
  apply given h hE hp
  filter_upwards [ae_all_iff.mpr hf, ae_all_iff.mpr hface] with x hx hx' hi
  exact off_faces (fun j => hx j hi) (fun j => hx' j hi)

end

noncomputable section

variable {Ω ι J : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [Fintype J]
    {μ : ProbabilityMeasure Ω} {μs : ι → ProbabilityMeasure Ω} {L : Filter ι}
    {E : Set Ω} {f : J → Ω → ℝ}

/-- The unnormalized box formula includes degenerate boxes. -/
def ProductLaw (μ : ProbabilityMeasure Ω) (E : Set Ω) (f : J → Ω → ℝ) : Prop :=
  ∀ a b : J → ℝ, (∀ j, 0 ≤ a j ∧ a j ≤ b j ∧ b j ≤ 1) →
    (μ : Measure Ω).real (E ∩ box f a b) =
      (∏ j, (b j - a j)) * (μ : Measure Ω).real E

/-- A box with one zero width shows that ties with a fixed face are null.
The statistic needs to lie in the cube only almost everywhere on the interior. -/
theorem face_null (hlaw : ProductLaw μ E f)
    (hs : ∀ᵐ x ∂(μ : Measure Ω), x ∈ interior E → ∀ j, f j x ∈ Icc 0 1)
    (j : J) {c : ℝ} (hc : c ∈ Icc 0 1) :
    ∀ᵐ x ∂(μ : Measure Ω), x ∈ interior E → f j x ≠ c := by
  classical
  let a : J → ℝ := fun i => if i = j then c else 0
  let b : J → ℝ := fun i => if i = j then c else 1
  have hb : ∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1 := by
    intro i
    by_cases hi : i = j
    · simp only [a, b, if_pos hi]
      exact ⟨hc.1, le_rfl, hc.2⟩
    · simp [a, b, hi]
  have hz := hlaw a b hb
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [a, b]), zero_mul] at hz
  have hnull : (μ : Measure Ω) (E ∩ box f a b) = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz
  have havoid : ∀ᵐ x ∂(μ : Measure Ω), x ∉ E ∩ box f a b := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hnull
  filter_upwards [hs, havoid] with x hx hx' hi he
  apply hx'
  refine ⟨interior_subset hi, ?_⟩
  intro i
  by_cases hij : i = j
  · subst i
    simp [a, b, he]
  · simpa [a, b, hij] using hx hi i

/-- Fixed conditional boxes inherit the product-uniform law directly from
the weak limit and its box formula. The approximating measures can put
mass on the faces or at discontinuities of the observables. -/
theorem product_limit [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
    (h : Tendsto μs L (𝓝 μ)) (hE : (μ : Measure Ω) (frontier E) = 0)
    (hp : 0 < (μ : Measure Ω).real E)
    (hf : ∀ j, ∀ᵐ x ∂(μ : Measure Ω), x ∈ interior E → ContinuousAt (f j) x)
    (hs : ∀ᵐ x ∂(μ : Measure Ω), x ∈ interior E → ∀ j, f j x ∈ Icc 0 1)
    (hlaw : ProductLaw μ E f) (a b : J → ℝ)
    (hab : ∀ j, 0 ≤ a j ∧ a j ≤ b j ∧ b j ≤ 1) :
    (∀ᶠ i in L, 0 < (μs i : Measure Ω).real E) ∧
      Tendsto (fun i => conditional (μs i) E (box f a b)) L (𝓝 (∏ j, (b j - a j))) := by
  have hface (j : J) : ∀ᵐ x ∂(μ : Measure Ω), x ∈ interior E → f j x ≠ a j ∧ f j x ≠ b j := by
    obtain ⟨h₁, h₂, h₃⟩ := hab j
    filter_upwards [face_null hlaw hs j (c := a j) ⟨h₁, h₂.trans h₃⟩,
      face_null hlaw hs j (c := b j) ⟨h₁.trans h₂, h₃⟩] with x hx hy hi
    exact ⟨hx hi, hy hi⟩
  have hh := closed_box h hE hp hf hface
  have heq : conditional μ E (box f a b) = ∏ j, (b j - a j) := by
    rw [conditional, hlaw a b hab, mul_div_cancel_right₀ _ hp.ne']
  rwa [heq] at hh

/-- For lower boxes the limit is the product of the thresholds. -/
theorem product_cdf [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
    (h : Tendsto μs L (𝓝 μ)) (hE : (μ : Measure Ω) (frontier E) = 0)
    (hp : 0 < (μ : Measure Ω).real E)
    (hf : ∀ j, ∀ᵐ x ∂(μ : Measure Ω), x ∈ interior E → ContinuousAt (f j) x)
    (hs : ∀ᵐ x ∂(μ : Measure Ω), x ∈ interior E → ∀ j, f j x ∈ Icc 0 1)
    (hlaw : ProductLaw μ E f) (b : J → ℝ) (hb : ∀ j, b j ∈ Icc 0 1) :
    (∀ᶠ i in L, 0 < (μs i : Measure Ω).real E) ∧
      Tendsto (fun i => conditional (μs i) E (box f (fun _ => 0) b)) L (𝓝 (∏ j, b j)) := by
  simpa only [sub_zero] using product_limit h hE hp hf hs hlaw (fun _ => 0) b
    (fun j => ⟨le_rfl, (hb j).1, (hb j).2⟩)

end

end GrossCrossings.Directional.ThreeConditionalPortmanteau
