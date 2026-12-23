import GrossCrossings.Directional.ThreeOpenFrames
import GrossCrossings.Directional.ThreeMinimaTransfer

/-! # Joint lower tail of the first two actual lattice minima

The only limiting-distribution input is weak convergence of the two
successive lengths. The limiting ensemble has a frame mean, measurable
plane counts, generic lengths, covolume one and an open, full-support
model. No sphere or rectangle boundary hypothesis is needed.
-/

namespace GrossCrossings.Directional.ThreeJointLaw

noncomputable section

open MeasureTheory Filter Topology Module ThreeIncidence ThreeMinimaTransfer
open scoped RealInnerProductSpace

variable {a b Z : ℝ}

def singles (L : Lattice) := {u : Space | u ∈ L ∧ u ≠ 0}

def pairs (L : Lattice) :=
  {p : Space × Space | p.1 ∈ L ∧ p.2 ∈ L ∧ LinearIndependent ℝ ![p.1, p.2]}

/-- Infima of the radii of balls containing one or two independent vectors. -/
def minima (L : Lattice) : ℝ × ℝ :=
  (sInf (norm '' singles L), sInf ((fun p => max ‖p.1‖ ‖p.2‖) '' pairs L))

private theorem sublevel {X : Type*} {S : Set X} {f : X → ℝ} (hne : S.Nonempty)
    (hf : ∀ r, {x ∈ S | f x ≤ r}.Finite) (a : ℝ) :
    sInf (f '' S) ≤ a ↔ ∃ x ∈ S, f x ≤ a := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨z, hz, hmin⟩ := Set.exists_min_image _ f (hf (f y)) ⟨y, hy, le_rfl⟩
  have hleast : IsLeast (f '' S) (f z) := by
    refine ⟨⟨z, hz.1, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rcases le_total (f x) (f y) with h | h
    · exact hmin x ⟨hx, h⟩
    exact hz.2.trans h
  rw [hleast.csInf_eq]
  exact ⟨fun h => ⟨z, hz.1, h⟩, fun ⟨x, hx, he⟩ => (hleast.2 ⟨x, hx, rfl⟩).trans he⟩

section Geometry

variable (L : Lattice) [DiscreteTopology L] [IsZLattice ℝ L]

private theorem pair_exists : (pairs L).Nonempty := by
  let B : Basis (Fin 3) ℤ L := (Free.chooseBasis ℤ L).reindex (Fintype.equivOfCardEq
    (by rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ, finrank_euclideanSpace]))
  let e := B.ofZLatticeBasis ℝ L
  have hm (i : Fin 3) : e i ∈ L := by
    rw [show e i = (B i : Space) from B.ofZLatticeBasis_apply ℝ L i]
    exact (B i).property
  refine ⟨(e 0, e 1), hm 0, hm 1, ?_⟩
  have he : ![e 0, e 1] = e ∘ (Fin.castSucc : Fin 2 → Fin 3) := by
    funext i
    fin_cases i <;> rfl
  change LinearIndependent ℝ ![e 0, e 1]
  rw [he]
  exact e.linearIndependent.comp _ (Fin.castSucc_injective 2)

omit [IsZLattice ℝ L] in
private theorem finite_ball (r : ℝ) : {x : Space | x ∈ L ∧ ‖x‖ ≤ r}.Finite := by
  have hf : Set.Finite (Metric.closedBall (0 : Space) r ∩ (L : Set Space)) := by
    change ((_ : Set Space) ∩ L.toAddSubgroup).Finite
    have : DiscreteTopology L.toAddSubgroup := (inferInstance : DiscreteTopology L)
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall inferInstance
  exact hf.subset (fun _ h => ⟨mem_closedBall_zero_iff.mpr h.2, h.1⟩)

theorem first_le (a : ℝ) :
    (minima L).1 ≤ a ↔ ∃ x ∈ L, x ≠ 0 ∧ ‖x‖ ≤ a := by
  obtain ⟨p, hu, _, hi⟩ := pair_exists L
  have hn : (singles L).Nonempty := ⟨p.1, hu, hi.ne_zero 0⟩
  have hf (r : ℝ) : {x ∈ singles L | ‖x‖ ≤ r}.Finite :=
    (finite_ball L r).subset fun _ h => ⟨h.1.1, h.2⟩
  simpa only [singles, Set.mem_ofPred_eq, and_assoc, minima] using sublevel hn hf a

theorem second_le (b : ℝ) :
    (minima L).2 ≤ b ↔
      ∃ u ∈ L, ∃ v ∈ L, LinearIndependent ℝ ![u, v] ∧ ‖u‖ ≤ b ∧ ‖v‖ ≤ b := by
  have hf (r : ℝ) : {p ∈ pairs L | max ‖p.1‖ ‖p.2‖ ≤ r}.Finite := by
    apply ((finite_ball L r).prod (finite_ball L r)).subset
    intro p hp
    obtain ⟨h₁, h₂⟩ := max_le_iff.mp hp.2
    exact ⟨⟨hp.1.1, h₁⟩, hp.1.2.1, h₂⟩
  refine (sublevel (pair_exists L) hf b).trans ?_
  constructor
  · rintro ⟨p, ⟨hu, hv, hi⟩, h⟩
    exact ⟨_, hu, _, hv, hi, max_le_iff.mp h⟩
  rintro ⟨u, hu, v, hv, hi, hs, ht⟩
  exact ⟨(u, v), ⟨hu, hv, hi⟩, max_le hs ht⟩

theorem ordered : (minima L).1 ≤ (minima L).2 := by
  obtain ⟨u, hu, _, _, hi, h, _⟩ := (second_le L _).mp le_rfl
  exact (first_le L _).mpr ⟨u, hu, hi.ne_zero 0, h⟩

theorem minima_iff (a b : ℝ) :
    (minima L).1 ≤ a ∧ (minima L).2 ≤ b ↔ jointEvent L a b :=
  and_congr (first_le L a) (second_le L b)

end Geometry

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω] (Λ : Ω → Lattice)
    [∀ ω, DiscreteTopology (Λ ω)] [∀ ω, IsZLattice ℝ (Λ ω)]

/-- Count the incident planes before applying the multiplicity theorem. -/
def PlaneMeasurable : Prop :=
  ∀ x y : ℝ, x ≤ y → Measurable (fun ω => (ThreePlaneUnique.planes (Λ ω) x y).ncard)

omit [∀ ω, DiscreteTopology (Λ ω)] [∀ ω, IsZLattice ℝ (Λ ω)] in
/-- In particular the finite samples need no plane-count input. -/
theorem planeMeasurable_of_countable [Countable Ω] [MeasurableSingletonClass Ω] :
    PlaneMeasurable Λ := fun _ _ _ => measurable_of_countable _

/-- Plane-count measurability suffices for a measurable pair of minima. -/
theorem measurable_minima (hN : PlaneMeasurable Λ) :
    Measurable (fun ω => minima (Λ ω)) := by
  have hm (x y : ℝ) :
      MeasurableSet {ω | (minima (Λ ω)).1 ≤ x ∧ (minima (Λ ω)).2 ≤ y} := by
    have he : {ω | (minima (Λ ω)).1 ≤ x ∧ (minima (Λ ω)).2 ≤ y} =
        {ω | 0 < (ThreePlaneUnique.planes (Λ ω) (min x y) y).ncard} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [Set.ncard_pos (finite_planes _ (min_le_right x y)), ← joint_iff (min_le_right x y),
        ← minima_iff, le_min_iff]
      exact ⟨fun h => ⟨⟨h.1, (ordered _).trans h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [he]
    exact measurableSet_lt measurable_const (hN _ _ (min_le_right x y))
  have hs : Measurable (fun ω => (minima (Λ ω)).1) := by
    apply measurable_of_Iic
    intro x
    have he : (fun ω => (minima (Λ ω)).1) ⁻¹' Set.Iic x =
        ⋃ n : ℕ, {ω | (minima (Λ ω)).1 ≤ x ∧ (minima (Λ ω)).2 ≤ n} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iUnion, Set.mem_ofPred_eq]
      obtain ⟨n, hn⟩ := exists_nat_gt (minima (Λ ω)).2
      exact ⟨fun h => ⟨n, h, hn.le⟩, fun ⟨_, h, _⟩ => h⟩
    rw [he]
    exact MeasurableSet.iUnion (fun n : ℕ => hm x n)
  have ht : Measurable (fun ω => (minima (Λ ω)).2) := by
    apply measurable_of_Iic
    intro y
    have he : (fun ω => (minima (Λ ω)).2) ⁻¹' Set.Iic y =
        {ω | (minima (Λ ω)).1 ≤ y ∧ (minima (Λ ω)).2 ≤ y} := by
      ext ω
      exact ⟨fun h => ⟨(ordered _).trans h, h⟩, fun h => h.2⟩
    rw [he]
    exact hm y y
  exact hs.prodMk ht

end Measurability

section Mean

variable {Ω : Type*} [MeasurableSpace Ω] (Λ : Ω → Lattice) [∀ ω, DiscreteTopology (Λ ω)]
    {μ : Measure Ω} [IsFiniteMeasure μ]

def count (Λ : Ω → Lattice) (a b : ℝ) (ω : Ω) : ℝ := (frames (Λ ω) a b).ncard

/-- Primitive frame input on positive, ordered rectangles. The factor
four corresponds to independent changes of sign in the two columns. -/
def FrameMean (Λ : Ω → Lattice) (μ : Measure Ω) (Z : ℝ) : Prop :=
  ∀ x y : ℝ, 0 < x → x ≤ y →
    (∫ ω, count Λ x y ω ∂μ) / 4 = ThreeFrameIntegral.joint x y Z

omit [∀ ω, DiscreteTopology (Λ ω)] [IsFiniteMeasure μ] in
theorem count_integrable (hZ : 0 < Z) (hmean : FrameMean Λ μ Z) (ha : 0 < a) (hab : a ≤ b) :
    Integrable (count Λ a b) μ := by
  by_contra hn
  have he := hmean a b ha hab
  rw [integral_undef hn, zero_div, ThreeFrameIntegral.joint_eq] at he
  have hsq : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha.le hab 2
  have hp : 0 < 3*a^4*b^2/2 - a^6 := by
    nlinarith only [pow_pos ha 6, mul_le_mul_of_nonneg_left hsq (pow_nonneg ha.le 4)]
  exact (div_pos hp hZ).ne he

/-- No reduced frame falls on the top or right edge. -/
def Inside (L : Lattice) (a b : ℝ) : Prop :=
  ∀ p ∈ frames L a b, ‖p.1‖ < a ∧ ‖p.2‖ < b

/-- Markov's inequality on the difference of two nested frame counts.
The inner rectangle is shrunk in both coordinates, also when a = b. -/
theorem inside_ae (hZ : 0 < Z) (hmean : FrameMean Λ μ Z) (ha : 0 < a) (hab : a ≤ b) :
    ∀ᵐ ω ∂μ, Inside (Λ ω) a b := by
  let S := {ω | ¬ Inside (Λ ω) a b}
  let g : ℝ → ℝ := fun c =>
    4 * ThreeFrameIntegral.joint a b Z - 4 * ThreeFrameIntegral.joint (c*a) (c*b) Z
  have hg : Continuous g := by
    unfold g
    simp only [ThreeFrameIntegral.joint_eq]
    fun_prop
  have ht : Tendsto g (𝓝[<] 1) (𝓝 0) := by
    have h1 : g 1 = 0 := by simp [g]
    simpa only [h1] using (hg.tendsto 1).mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
  have hle : μ.real S ≤ 0 := by
    refine ge_of_tendsto ht ?_
    have hpos : ∀ᶠ c in 𝓝[<] (1 : ℝ), 0 < c :=
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
    filter_upwards [hpos, self_mem_nhdsWithin] with c hc hc'
    have hca := mul_lt_of_lt_one_left ha (show c < 1 from hc')
    have hcb := mul_lt_of_lt_one_left (ha.trans_le hab) (show c < 1 from hc')
    have hsub (ω : Ω) : frames (Λ ω) (c*a) (c*b) ⊆ frames (Λ ω) a b :=
      fun _ hp => ⟨hp.1, hp.2.1.trans hca.le, hp.2.2.trans hcb.le⟩
    have hnn : 0 ≤ᵐ[μ] count Λ a b - count Λ (c*a) (c*b) := by
      refine Eventually.of_forall fun ω => sub_nonneg.mpr ?_
      exact Nat.cast_le.mpr (Set.ncard_le_ncard (hsub ω) (finite_frames _ _ _))
    have hs : S ⊆ {ω | 1 ≤ (count Λ a b - count Λ (c*a) (c*b)) ω} := by
      intro ω hω
      have hlt : frames (Λ ω) (c*a) (c*b) ⊂ frames (Λ ω) a b := by
        refine ⟨hsub ω, fun h => hω ?_⟩
        exact fun p hp => ⟨(h hp).2.1.trans_lt hca, (h hp).2.2.trans_lt hcb⟩
      have hn := Set.ncard_lt_ncard hlt (finite_frames _ _ _)
      change 1 ≤ ((frames (Λ ω) a b).ncard : ℝ) - (frames (Λ ω) (c*a) (c*b)).ncard
      rw [le_sub_iff_add_le, add_comm]
      exact_mod_cast hn
    have h1 := count_integrable Λ hZ hmean ha hab
    have h2 := count_integrable Λ hZ hmean (mul_pos hc ha) (mul_le_mul_of_nonneg_left hab hc.le)
    have hmk := mul_meas_ge_le_integral_of_nonneg hnn (h1.sub h2) 1
    rw [one_mul, integral_sub' h1 h2] at hmk
    refine (measureReal_mono hs).trans (hmk.trans ?_)
    unfold g
    rw [← hmean a b ha hab,
      ← hmean (c*a) (c*b) (mul_pos hc ha) (mul_le_mul_of_nonneg_left hab hc.le)]
    exact le_of_eq (by ring)
  exact ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top μ S)).mp
    (le_antisymm hle measureReal_nonneg))

end Mean

/-- The exceptional set for the geometric uniqueness argument can be
specified entirely by ties in the lattice length spectrum. -/
def Distinct (L : Lattice) : Prop :=
  ∀ u ∈ L, ∀ v ∈ L, LinearIndependent ℝ ![u, v] → ‖u‖ ≠ ‖v‖

theorem regular_of_distinct {L : Lattice} (hd : Distinct L) (a b : ℝ) :
    Regular L a b := by
  rintro ⟨u, v⟩ hp
  have h := hp.1
  have hi : LinearIndependent ℝ ![u, v] := h.indep
  have hu : u ∈ L := h.left.1
  have hv : v ∈ L := h.right.1
  refine ⟨lt_of_le_of_ne h.ordered (hd u hu v hv hi), lt_of_le_of_ne h.reduced ?_⟩
  change 2 * |⟪u, v⟫| ≠ ‖u‖ ^ 2
  intro he
  rcases le_total 0 ⟪u, v⟫ with hs | hs
  · rw [abs_of_nonneg hs] at he
    have hj : LinearIndependent ℝ ![v, v - u] := by
      apply LinearIndependent.pair_iff.mpr
      intro c d hcd
      rw [smul_sub, sub_eq_add_neg, ← add_assoc, ← add_smul, add_comm, ← neg_smul] at hcd
      obtain ⟨hd', hc'⟩ := LinearIndependent.pair_iff.mp hi _ _ hcd
      exact ⟨by linarith, by linarith⟩
    apply hd v hv _ (L.sub_mem hv hu) hj
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real, real_inner_comm u v]
    linarith
  rw [abs_of_nonpos hs] at he
  have hj : LinearIndependent ℝ ![v, v + u] := by
    apply LinearIndependent.pair_iff.mpr
    intro c d hcd
    rw [smul_add, ← add_assoc, ← add_smul, add_comm] at hcd
    obtain ⟨hd', hc'⟩ := LinearIndependent.pair_iff.mp hi _ _ hcd
    exact ⟨by linarith, hd'⟩
  apply hd v hv _ (L.add_mem hv hu) hj
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_add_sq_real, real_inner_comm u v]
  linarith

private theorem closed_both (a b : ℝ) : IsClosed (both a b) :=
  (isClosed_le continuous_fst continuous_const).inter (isClosed_le continuous_snd continuous_const)

section Law

variable {Ω : Type*} [MeasurableSpace Ω] (Λ : Ω → Lattice)
    [∀ ω, DiscreteTopology (Λ ω)] [∀ ω, IsZLattice ℝ (Λ ω)]
    (μ : ProbabilityMeasure Ω) (hN : PlaneMeasurable Λ)

/-- Pushforward of an actual lattice ensemble. -/
def law : ProbabilityMeasure (ℝ × ℝ) :=
  μ.map (measurable_minima Λ hN).aemeasurable

theorem cdf_law (a b : ℝ) :
    cdf (law Λ μ hN) a b = (μ : Measure Ω).real {ω | jointEvent (Λ ω) a b} := by
  have he : (fun ω => minima (Λ ω)) ⁻¹' both a b = {ω | jointEvent (Λ ω) a b} := by
    ext ω
    exact minima_iff _ _ _
  rw [cdf, mass, measureReal_def, law, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply_of_aemeasurable (measurable_minima Λ hN).aemeasurable
      (closed_both a b).measurableSet, he]
  rfl

/-- The joint rectangle has null frontier. This uses both length cutoffs
at once, so does not require any marginal atom assumption. -/
theorem null_frontier (hZ : 0 < Z) (hmean : FrameMean Λ (μ : Measure Ω) Z)
    (ha : 0 < a) (hab : a ≤ b) :
    (law Λ μ hN : Measure (ℝ × ℝ)) (frontier (both a b)) = 0 := by
  rw [law, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply_of_aemeasurable (measurable_minima Λ hN).aemeasurable
      isClosed_frontier.measurableSet]
  apply measure_mono_null _ (ae_iff.mp (inside_ae Λ hZ hmean ha hab))
  intro ω hω hin
  change minima (Λ ω) ∈ frontier (both a b) at hω
  rw [frontier, (closed_both a b).closure_eq] at hω
  have hj := (minima_iff (Λ ω) a b).mp hω.1
  obtain ⟨W, hW⟩ := (joint_iff hab).mp hj
  obtain ⟨p, hp, _⟩ := exists_frame hab hW
  obtain ⟨hu, hv⟩ := hin p hp
  have h1 := ((first_le (Λ ω) ‖p.1‖).mpr
    ⟨_, hp.1.left.1, hp.1.indep.ne_zero 0, le_rfl⟩).trans_lt hu
  have h2 := ((second_le (Λ ω) ‖p.2‖).mpr
    ⟨_, hp.1.left.1, _, hp.1.right.1, hp.1.indep, hp.1.ordered, le_rfl⟩).trans_lt hv
  apply hω.2
  have ho : IsOpen {p : ℝ × ℝ | p.1 < a ∧ p.2 < b} :=
    (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_snd continuous_const)
  have hsub : {p : ℝ × ℝ | p.1 < a ∧ p.2 < b} ⊆ both a b :=
    fun _ h => ⟨h.1.le, h.2.le⟩
  exact mem_interior.mpr ⟨_, hsub, ho, h1, h2⟩

end Law

section Joint

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] (Λ : Ω → Lattice)
    [∀ ω, DiscreteTopology (Λ ω)] [∀ ω, IsZLattice ℝ (Λ ω)]
    (μ : ProbabilityMeasure Ω)

/-- Inputs from the limiting ensemble. The open projection needs neither
a global continuous choice of basis nor a regular diagonal lattice. -/
structure Ensemble (Λ : Ω → Lattice) (μ : ProbabilityMeasure Ω) (Z : ℝ) : Prop where
  positive : 0 < Z
  unit : ∀ ω, ZLattice.covolume (Λ ω) = 1
  generic : ∀ᵐ ω ∂(μ : Measure Ω), Distinct (Λ ω)
  measurable : PlaneMeasurable Λ
  mean : FrameMean Λ (μ : Measure Ω) Z
  projection : ∃ π : ThreeOpenFrames.Bases → Ω,
    IsOpenMap π ∧ ∀ p : ThreeOpenFrames.Bases, ∀ i, p.val i ∈ Λ (π p)

/-- The right-hand side in the normalization of the joint lower tail. -/
def J (a b Z : ℝ) : ℝ := a ^ 4 * (3 * b ^ 2 - 2 * a ^ 2) / (2 * Z)

theorem J_eq (a b Z : ℝ) : J a b Z = (3*a^4*b^2/2 - a^6) / Z := by
  unfold J
  rw [div_eq_mul_inv _ (2 * Z), mul_inv_rev]
  ring

variable [(μ : Measure Ω).IsOpenPosMeasure] {ι : Type*} {l : Filter ι}

/-- For arbitrary approximating distributions only weak convergence of
the two minima is required. The equality locus includes its boundary. -/
theorem joint_law (H : Ensemble Λ μ Z) {ν : ι → ProbabilityMeasure (ℝ × ℝ)}
    (hweak : Tendsto ν l (𝓝 (law Λ μ H.measurable)))
    (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun i => cdf (ν i) a b) l
      (𝓝 ((μ : Measure Ω).real {ω | jointEvent (Λ ω) a b})) ∧
    (μ : Measure Ω).real {ω | jointEvent (Λ ω) a b} ≤ J a b Z ∧
    ((μ : Measure Ω).real {ω | jointEvent (Λ ω) a b} = J a b Z ↔ a * b^2 ≤ 1) ∧
    ((μ : Measure Ω).real {ω | jointEvent (Λ ω) a b} < J a b Z ↔ 1 < a * b^2) := by
  have hlim := tendsto_cdf_of_null_frontier hweak
    (null_frontier Λ μ H.measurable H.positive H.mean ha hab)
  rw [cdf_law] at hlim
  refine ⟨hlim, ?_⟩
  rw [J_eq]
  obtain ⟨π, ho, hm⟩ := H.projection
  apply ThreeIncidence.joint_law (μ := (μ : Measure Ω)) Λ hab H.unit
  · exact H.generic.mono fun _ h => regular_of_distinct h _ _
  · filter_upwards [inside_ae Λ H.positive H.mean ha hab] with ω hω
    exact fun p hp => (hω p hp).1.ne
  · exact H.measurable a b hab
  · exact count_integrable Λ H.positive H.mean ha hab
  · exact H.mean a b ha hab
  · exact ThreeOpenFrames.positive_of_openMap Λ hab π ho hm

variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)] (Γ : ∀ i, X i → Lattice)
    [∀ i x, DiscreteTopology (Γ i x)] [∀ i x, IsZLattice ℝ (Γ i x)]
    (ν : ∀ i, ProbabilityMeasure (X i)) (hΓ : ∀ i, PlaneMeasurable (Γ i))

/-- Actual lattice samples, with the sample space allowed to vary with
the index. Finite ensembles may have arbitrary ties or boundary mass. -/
theorem samples (H : Ensemble Λ μ Z)
    (hweak : Tendsto (fun i => law (Γ i) (ν i) (hΓ i)) l (𝓝 (law Λ μ H.measurable)))
    (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun i => (ν i : Measure (X i)).real {x | jointEvent (Γ i x) a b}) l
      (𝓝 ((μ : Measure Ω).real {ω | jointEvent (Λ ω) a b})) ∧
    (μ : Measure Ω).real {ω | jointEvent (Λ ω) a b} ≤ J a b Z ∧
    ((μ : Measure Ω).real {ω | jointEvent (Λ ω) a b} = J a b Z ↔ a * b^2 ≤ 1) ∧
    ((μ : Measure Ω).real {ω | jointEvent (Λ ω) a b} < J a b Z ↔ 1 < a * b^2) := by
  simpa only [cdf_law] using joint_law Λ μ H hweak ha hab

private theorem diagonal_event (L : Lattice) [DiscreteTopology L] [IsZLattice ℝ L] (b : ℝ) :
    jointEvent L b b ↔ (minima L).2 ≤ b := by
  rw [← minima_iff]
  exact ⟨And.right, fun h => ⟨(ordered L).trans h, h⟩⟩

/-- In particular the second minimum alone has the stated closed-ball
limit up to and including unit radius. -/
theorem second_law (H : Ensemble Λ μ Z)
    (hweak : Tendsto (fun i => law (Γ i) (ν i) (hΓ i)) l (𝓝 (law Λ μ H.measurable)))
    (hb : 0 < b) (hb1 : b ≤ 1) :
    Tendsto (fun i => (ν i : Measure (X i)).real {x | (minima (Γ i x)).2 ≤ b}) l
        (𝓝 (b ^ 6 / (2 * Z))) ∧
    (μ : Measure Ω).real {ω | (minima (Λ ω)).2 ≤ b} = b ^ 6 / (2 * Z) := by
  obtain ⟨ht, _, he, _⟩ := samples Λ μ Γ ν hΓ H hweak hb le_rfl
  have hsmall : b * b ^ 2 ≤ 1 :=
    mul_le_one₀ hb1 (sq_nonneg _) (pow_le_one₀ hb.le hb1)
  have hdiag : J b b Z = b ^ 6 / (2 * Z) := by
    unfold J
    ring
  have h := (he.mpr hsmall).trans hdiag
  rw [h] at ht
  simpa only [diagonal_event] using And.intro ht h

end Joint

end

end GrossCrossings.Directional.ThreeJointLaw
