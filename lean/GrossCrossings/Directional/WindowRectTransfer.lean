import GrossCrossings.Directional.WindowRect

/-! # Transfer of the first correction to weakly convergent samples

All three lengths are infima for actual full discrete lattices. The
primitive-pair mean rules out boundary mass even for the *third* length.
The changing countable samples can carry arbitrary ties, also at the
endpoints. Weak convergence of their triples of lengths is an input.
-/

namespace GrossCrossings.Directional.WindowRectTransfer

noncomputable section

open Filter MeasureTheory Topology Module ThreeIncidence ThreeZetaIntensity
open ThreePlaneUnique (planes)
open ThreeJointLaw (minima PlaneMeasurable)
open WindowThree (Rigid triple_iff)

section Geometry

/-- The least radius of a ball containing an independent triple. -/
def third (L : Lattice) : ℝ := sInf {t | triple L t t}

/-- The two coordinates used in the joint law, followed by the third. -/
def lengths (L : Lattice) : (ℝ × ℝ) × ℝ := (minima L, third L)

variable (L : Lattice) [DiscreteTopology L] [IsZLattice ℝ L]

private theorem some_triple : ∃ t, triple L t t := by
  let B : Basis (Fin 3) ℤ L := (Free.chooseBasis ℤ L).reindex (Fintype.equivOfCardEq
    (by rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ, finrank_euclideanSpace]))
  let e := B.ofZLatticeBasis ℝ L
  have hm (i : Fin 3) : e i ∈ L := by
    rw [show e i = (B i : Space) from B.ofZLatticeBasis_apply ℝ L i]
    exact (B i).property
  have he : (Fin.cons (e 0) ![e 1,e 2] : Fin 3 → Space) = e := by
    funext i
    fin_cases i <;> rfl
  exact ⟨max ‖e 1‖ (max ‖e 2‖ ‖e 0‖), _, hm 1, _, hm 2, _, hm 0,
    he.symm ▸ e.linearIndependent, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

omit [IsZLattice ℝ L] in
private theorem finite_ball (r : ℝ) : {x : Space | x ∈ L ∧ ‖x‖ ≤ r}.Finite := by
  have hf : Set.Finite (Metric.closedBall (0 : Space) r ∩ (L : Set Space)) := by
    change ((_ : Set Space) ∩ L.toAddSubgroup).Finite
    have : DiscreteTopology L.toAddSubgroup := (inferInstance : DiscreteTopology L)
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall inferInstance
  exact hf.subset (fun _ h => ⟨mem_closedBall_zero_iff.mpr h.2, h.1⟩)

/-- Discreteness gives attainment, including at an atomic sample point. -/
theorem third_le (b : ℝ) : third L ≤ b ↔ triple L b b := by
  obtain ⟨t, x, hx, y, hy, z, hz, hi, hxt, hyt, hzt⟩ := some_triple L
  let S := {u : Space | u ∈ L ∧ ‖u‖ ≤ t}
  let T := {p ∈ S ×ˢ (S ×ˢ S) |
    LinearIndependent ℝ (Fin.cons p.2.2 ![p.1,p.2.1] : Fin 3 → Space)}
  let rad (p : Space × Space × Space) := max ‖p.1‖ (max ‖p.2.1‖ ‖p.2.2‖)
  have hS : S.Finite := finite_ball L t
  have hT : T.Finite := (hS.prod (hS.prod hS)).subset fun _ h => h.1
  obtain ⟨⟨u,v,w⟩, h, hmin⟩ := Set.exists_min_image T rad hT
    ⟨(x,y,z), ⟨⟨hx,hxt⟩,⟨hy,hyt⟩,⟨hz,hzt⟩⟩, hi⟩
  have radius : ∀ r : ℝ, rad (u,v,w) ≤ r ↔ triple L r r := by
    intro r
    constructor
    · intro hr
      obtain ⟨hu, h'⟩ := max_le_iff.mp hr
      exact ⟨u, h.1.1.1, v, h.1.2.1.1, w, h.1.2.2.1, h.2, hu, max_le_iff.mp h'⟩
    rintro ⟨i, hi', j, hj, k, hk, hijk, hir, hjr, hkr⟩
    rcases le_total r t with hrt | htr
    · exact (hmin (i,j,k) ⟨⟨⟨hi',hir.trans hrt⟩,⟨hj,hjr.trans hrt⟩,
        ⟨hk,hkr.trans hrt⟩⟩, hijk⟩).trans (max_le hir (max_le hjr hkr))
    exact (max_le h.1.1.2 (max_le h.1.2.1.2 h.1.2.2.2)).trans htr
  have hleast : IsLeast {t | triple L t t} (rad (u,v,w)) :=
    ⟨(radius _).mp le_rfl, fun _ h' => (radius _).mpr h'⟩
  rw [third, hleast.csInf_eq, radius]

/-- A third length at the given radius forces at least one qualifying
plane to have second length on the sphere. -/
theorem third_ne {b : ℝ} (hin : ThreeJointLaw.Inside L b b) : third L ≠ b := by
  intro he
  have h2 := triple_iff.mp ((third_le L b).mp he.le)
  obtain ⟨W, hW, V, hV, hne⟩ := (Set.one_lt_ncard (finite_planes L (le_refl b))).mp h2
  obtain ⟨p, hp, rfl⟩ := exists_frame le_rfl hW
  obtain ⟨q, hq, rfl⟩ := exists_frame le_rfl hV
  let r := max ‖p.2‖ ‖q.2‖
  have hr : r < b := max_lt (hin p hp).2 (hin q hq).2
  have hpr : p ∈ frames L r r :=
    ⟨hp.1, hp.1.ordered.trans (le_max_left _ _), le_max_left _ _⟩
  have hqr : q ∈ frames L r r :=
    ⟨hq.1, hq.1.ordered.trans (le_max_right _ _), le_max_right _ _⟩
  apply hr.not_ge
  rw [← he, third_le, triple_iff]
  exact (Set.one_lt_ncard (finite_planes L (le_refl r))).mpr
    ⟨spanPair p, frames_map L r r hpr, spanPair q, frames_map L r r hqr, hne⟩

end Geometry

abbrev Values := (ℝ × ℝ) × ℝ

/-- Test the first two lengths, with an optional third cutoff. -/
def lower (a b : ℝ) : Set Values := Prod.fst ⁻¹' ThreeMinimaTransfer.both a b

def last (t : ℝ) : Set Values := Prod.snd ⁻¹' Set.Iic t

private theorem closed_lower (a b : ℝ) : IsClosed (lower a b) :=
  ((isClosed_le continuous_fst continuous_const).inter
    (isClosed_le continuous_snd continuous_const)).preimage continuous_fst

private theorem closed_last (t : ℝ) : IsClosed (last t) := isClosed_Iic.preimage continuous_snd

variable {Ω : Type*} [MeasurableSpace Ω] (Λ : Ω → Lattice)
    [∀ ω, DiscreteTopology (Λ ω)] [∀ ω, IsZLattice ℝ (Λ ω)]
    (μ : ProbabilityMeasure Ω) (hN : PlaneMeasurable Λ)

theorem measurable_lengths (hN : PlaneMeasurable Λ) :
    Measurable (fun ω => lengths (Λ ω)) := by
  refine (ThreeJointLaw.measurable_minima Λ hN).prodMk ?_
  apply measurable_of_Iic
  intro t
  have he : (fun ω => third (Λ ω)) ⁻¹' Set.Iic t =
      {ω | 2 ≤ (planes (Λ ω) t t).ncard} := by
    ext ω
    exact (third_le _ _).trans triple_iff
  rw [he]
  exact measurableSet_le measurable_const (hN _ _ le_rfl)

def law : ProbabilityMeasure Values := μ.map (measurable_lengths Λ hN).aemeasurable

theorem null_lower {a b : ℝ} (hm : ThreeJointLaw.FrameMean Λ (μ : Measure Ω) zetaThree)
    (ha : 0 < a) (hab : a ≤ b) :
    (law Λ μ hN : Measure Values) (frontier (lower a b)) = 0 := by
  have hn := ThreeJointLaw.null_frontier Λ μ hN zetaThree_pos hm ha hab
  rw [ThreeJointLaw.law, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply_of_aemeasurable (ThreeJointLaw.measurable_minima Λ hN).aemeasurable
      isClosed_frontier.measurableSet] at hn
  rw [law, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply_of_aemeasurable (measurable_lengths Λ hN).aemeasurable
      isClosed_frontier.measurableSet]
  exact measure_mono_null (Set.preimage_mono (continuous_fst.frontier_preimage_subset _)) hn

theorem null_last {t : ℝ} (hm : ThreeJointLaw.FrameMean Λ (μ : Measure Ω) zetaThree)
    (ht : 0 < t) :
    (law Λ μ hN : Measure Values) (frontier (last t)) = 0 := by
  rw [law, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply_of_aemeasurable (measurable_lengths Λ hN).aemeasurable
      isClosed_frontier.measurableSet]
  have hn := ThreeJointLaw.inside_ae Λ zetaThree_pos hm ht le_rfl
  apply measure_mono_null _ (ae_iff.mp hn)
  intro ω hω h
  exact third_ne _ h ((Set.preimage_mono (frontier_Iic_subset _))
    ((continuous_snd.frontier_preimage_subset _) hω))

theorem real_law {S : Set Values} (hS : MeasurableSet S) :
    (law Λ μ hN : Measure Values).real S = (μ : Measure Ω).real {ω | lengths (Λ ω) ∈ S} := by
  rw [measureReal_def, law, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply_of_aemeasurable (measurable_lengths Λ hN).aemeasurable hS]
  rfl

variable {ι : Type*} {l : Filter ι} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (Γ : ∀ i, X i → Lattice) [∀ i x, DiscreteTopology (Γ i x)] [∀ i x, IsZLattice ℝ (Γ i x)]
    (ν : ∀ i, ProbabilityMeasure (X i)) (hΓ : ∀ i, PlaneMeasurable (Γ i))
    (hw : Tendsto (fun i => law (Γ i) (ν i) (hΓ i)) l (𝓝 (law Λ μ hN)))

include hw in
theorem tendsto_event {S : Set Values} (hS : MeasurableSet S)
    (hnull : (law Λ μ hN : Measure Values) (frontier S) = 0) :
    Tendsto (fun i => (ν i : Measure (X i)).real {x | lengths (Γ i x) ∈ S}) l
      (𝓝 ((μ : Measure Ω).real {ω | lengths (Λ ω) ∈ S})) := by
  have h : Tendsto (fun i => (law (Γ i) (ν i) (hΓ i) : Measure Values).real S) l
      (𝓝 ((law Λ μ hN : Measure Values).real S)) :=
    (ENNReal.tendsto_toReal (measure_ne_top (law Λ μ hN : Measure Values) S)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hw hnull)
  simpa only [real_law _ _ _ hS] using h

variable {a b t : ℝ} (hmean : ThreeJointLaw.FrameMean Λ (μ : Measure Ω) zetaThree)

include hw hmean in
theorem tendsto_two (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun i => (ν i : Measure (X i)).real {x | jointEvent (Γ i x) a b}) l
      (𝓝 ((μ : Measure Ω).real {ω | jointEvent (Λ ω) a b})) := by
  have h := tendsto_event Λ μ hN Γ ν hΓ hw (closed_lower a b).measurableSet
    (null_lower Λ μ hN hmean ha hab)
  have he (L : Lattice) [DiscreteTopology L] [IsZLattice ℝ L] :
      lengths L ∈ lower a b ↔ jointEvent L a b := ThreeJointLaw.minima_iff _ _ _
  simpa only [he] using h

include hw hmean in
theorem tendsto_last (ht : 0 < t) :
    Tendsto (fun i => (ν i : Measure (X i)).real {x | triple (Γ i x) t t}) l
      (𝓝 ((μ : Measure Ω).real {ω | triple (Λ ω) t t})) := by
  have h := tendsto_event Λ μ hN Γ ν hΓ hw (closed_last t).measurableSet
    (null_last Λ μ hN hmean ht)
  have he (L : Lattice) [DiscreteTopology L] [IsZLattice ℝ L] :
      lengths L ∈ last t ↔ triple L t t := third_le _ _
  simpa only [he] using h

include hw hmean in
/-- Convergence of each individual rectangular triple, irrespective of
the relative position of t. -/
theorem tendsto_three (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t) :
    Tendsto (fun i => (ν i : Measure (X i)).real
      {x | jointEvent (Γ i x) a b ∧ triple (Γ i x) t t}) l
      (𝓝 ((μ : Measure Ω).real {ω | jointEvent (Λ ω) a b ∧ triple (Λ ω) t t})) := by
  have hnull : (law Λ μ hN : Measure Values) (frontier (lower a b ∩ last t)) = 0 :=
    measure_mono_null (frontier_inter_subset _ _) (measure_union_null
      (measure_mono_null Set.inter_subset_left (null_lower Λ μ hN hmean ha hab))
      (measure_mono_null Set.inter_subset_right (null_last Λ μ hN hmean ht)))
  have h := tendsto_event Λ μ hN Γ ν hΓ hw
    ((closed_lower a b).inter (closed_last t)).measurableSet hnull
  have he (L : Lattice) [DiscreteTopology L] [IsZLattice ℝ L] :
      lengths L ∈ lower a b ∩ last t ↔ jointEvent L a b ∧ triple L t t :=
    and_congr (ThreeJointLaw.minima_iff _ _ _) (third_le _ _)
  simpa only [he] using h

section Samples

variable [∀ i, Countable (X i)] [∀ i, MeasurableSingletonClass (X i)]
    [(μ : Measure Ω).IsComplete]
    (hm : ThreeNull.FrameMean (μ : Measure Ω) (ThreeFrameRealization.primitive ∘ Λ)
      primitiveIntensity)
    (hr : ∀ᵐ ω ∂(μ : Measure Ω), ∀ r : ℝ, 0 < r → r < b → Rigid (Λ ω) r)
    (hweak : Tendsto (fun i => law (Γ i) (ν i)
        (ThreeJointLaw.planeMeasurable_of_countable (Γ i))) l
      (𝓝 (law Λ μ (ThreePlaneMeasurable.planeMeasurable Λ hm))))

include hweak hr

/-- Only the limit ensemble needs the three-direction property strictly
below b. In particular no sample-side treatment of exceptional ties is
required at either cutoff. -/
theorem samples (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun i => (ν i : Measure (X i)).real {x | jointEvent (Γ i x) a b} +
      (ν i : Measure (X i)).real {x | jointEvent (Γ i x) a b ∧ triple (Γ i x) b b} +
      (ν i : Measure (X i)).real {x | jointEvent (Γ i x) a a ∧ triple (Γ i x) b b}) l
      (𝓝 (ThreeJointLaw.J a b zetaThree)) := by
  have h := ThreePrimitiveLaw.reduced_mean Λ hm ThreeEvaluatedLaw.sector
  have h₂ := tendsto_two Λ μ _ Γ ν _ hweak h ha hab
  have h₁₃ := tendsto_three Λ μ _ Γ ν _ hweak h ha hab (ha.trans_le hab)
  have h₂₃ := tendsto_three Λ μ _ Γ ν _ hweak h ha le_rfl (ha.trans_le hab)
  rw [← WindowRect.correction_closed Λ ha hab hm hr]
  exact (h₂.add h₁₃).add h₂₃

/-- Diagonal specialization in terms of only the second and third
successive-minimum events. -/
theorem diagonal (hb : 0 < b) :
    Tendsto (fun i => (ν i : Measure (X i)).real {x | jointEvent (Γ i x) b b} +
      2 * (ν i : Measure (X i)).real {x | triple (Γ i x) b b}) l
      (𝓝 (b ^ 6 / (2 * zetaThree))) := by
  have h := ThreePrimitiveLaw.reduced_mean Λ hm ThreeEvaluatedLaw.sector
  have h₂ := tendsto_two Λ μ _ Γ ν _ hweak h hb le_rfl
  have h₃ := tendsto_last Λ μ _ Γ ν _ hweak h hb
  rw [← eq_sub_iff_add_eq.mp (WindowThree.correction_closed Λ hb hm hr)]
  exact h₂.add (h₃.const_mul 2)

end Samples

end

end GrossCrossings.Directional.WindowRectTransfer
