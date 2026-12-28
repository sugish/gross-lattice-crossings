import GrossCrossings.Directional.WindowFinalThree

/-!
# Unimodular lattices as actual integral spans

Use the quotient topology from determinant-one frames. Two frames represent
the same point precisely when their integral spans agree. The projection
is open, and invariance of a probability measure under determinant-one
linear maps gives full support. No choice of a fundamental domain enters
the correction criterion.
-/

namespace GrossCrossings.Directional.WindowSpace

noncomputable section

open Module MeasureTheory Filter Topology ThreeIncidence ThreeOpenFrames ThreeZetaIntensity

/-- Real basis associated to a determinant-one frame. -/
def frame (p : Bases) : Basis (Fin 3) ℝ Space :=
  basisOfLinearIndependentOfCardEqFinrank
    (standard.is_basis_iff_det.mpr (p.property.symm ▸ isUnit_one)).1
    finrank_euclideanSpace.symm

theorem frame_eq (p : Bases) : ⇑(frame p) = p.val :=
  coe_basisOfLinearIndependentOfCardEqFinrank _ _

abbrev generated (p : Bases) : Lattice := Submodule.span ℤ (Set.range (frame p))

theorem generated_eq (p : Bases) :
    generated p = Submodule.span ℤ (Set.range p.val) := by
  rw [generated, frame_eq]

/-- Points remember the lattice but do not remember an ordered basis. -/
@[ext] structure Point where
  lattice : Lattice
  representable : ∃ p : Bases, generated p = lattice

def project (p : Bases) : Point := ⟨generated p, p, rfl⟩

theorem onto : Function.Surjective project := by
  rintro ⟨L, p, rfl⟩
  exact ⟨p, rfl⟩

theorem column (p : Bases) (i : Fin 3) : p.val i ∈ (project p).lattice := by
  change _ ∈ generated p
  rw [generated_eq]
  exact Submodule.subset_span ⟨i, rfl⟩

instance (x : Point) : DiscreteTopology x.lattice := by
  obtain ⟨p, rfl⟩ := onto x
  change DiscreteTopology (generated p)
  infer_instance

instance (x : Point) : IsZLattice ℝ x.lattice := by
  obtain ⟨p, rfl⟩ := onto x
  change IsZLattice ℝ (generated p)
  infer_instance

theorem unit (x : Point) : ZLattice.covolume x.lattice = 1 := by
  obtain ⟨p, rfl⟩ := onto x
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  change ZLattice.covolume (generated p) = 1
  rw [ZLattice.covolume_eq_det_mul_measureReal _ volume ((frame p).restrictScalars ℤ) e.toBasis,
    measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume)]
  have he : Subtype.val ∘ ⇑((frame p).restrictScalars ℤ) = p.val := by
    funext i
    rw [Function.comp_apply, Basis.restrictScalars_apply, frame_eq]
  rw [he]
  change |standard.det p.val| * (volume (parallelepiped e)).toReal = 1
  rw [e.volume_parallelepiped, ENNReal.toReal_one, p.property, abs_one, mul_one]

instance : TopologicalSpace Point := TopologicalSpace.coinduced project inferInstance

/-- The unique real linear map determined by the two ordered frames. -/
def transition (p q : Bases) : Space →ₗ[ℝ] Space := (frame p).constr ℝ q.val

theorem transition_apply (p q : Bases) : (transition p q) ∘ p.val = q.val := by
  unfold transition
  rw [← frame_eq p]
  exact funext ((frame p).constr_basis ℝ q.val)

theorem det_transition (p q : Bases) : LinearMap.det (transition p q) = 1 := by
  have h := standard.det_comp (transition p q) p.val
  rw [transition_apply, p.property, q.property, mul_one] at h
  exact h.symm

def move (g : Space →ₗ[ℝ] Space) (hg : LinearMap.det g = 1) (p : Bases) : Bases :=
  ⟨g ∘ p.val, by rw [standard.det_comp, hg, p.property, mul_one]⟩

theorem generated_move (g : Space →ₗ[ℝ] Space) (hg : LinearMap.det g = 1) (p : Bases) :
    generated (move g hg p) = (generated p).map (g.restrictScalars ℤ) := by
  rw [generated_eq, generated_eq, Submodule.map_span, ← Set.range_comp]
  rfl

def act (g : Space →ₗ[ℝ] Space) (hg : LinearMap.det g = 1) (x : Point) : Point :=
  ⟨x.lattice.map (g.restrictScalars ℤ), by
    obtain ⟨p, rfl⟩ := onto x
    exact ⟨move g hg p, generated_move g hg p⟩⟩

theorem act_project (g : Space →ₗ[ℝ] Space) (hg : LinearMap.det g = 1) (p : Bases) :
    act g hg (project p) = project (move g hg p) :=
  Point.ext (generated_move g hg p).symm

theorem move_self (p q : Bases) :
    move (transition p q) (det_transition p q) p = q :=
  Subtype.ext (transition_apply p q)

theorem move_id (p q : Bases) :
    move (transition p p) (det_transition p p) q = q := by
  have h : transition p p = LinearMap.id := by
    apply (frame p).ext
    intro i
    rw [frame_eq]
    exact congrFun (transition_apply p p) i
  apply Subtype.ext
  change transition p p ∘ q.val = q.val
  rw [h]
  rfl

theorem continuous_transition (p q : Bases) :
    Continuous (fun r : Bases => move (transition p r) (det_transition p r) q) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  change Continuous (fun r : Bases => (frame p).constr ℝ r.val (q.val i))
  simp_rw [Basis.constr_apply_fintype]
  apply continuous_finsetSum
  intro j _
  have h : Continuous (fun z : Fin 3 → Space => z j) := continuous_apply j
  have hc : Continuous (fun _ : Bases => (frame p).equivFun (q.val i) j) := continuous_const
  exact hc.smul (h.comp continuous_subtype_val)

/-- If two frames have the same integral span, moving both by the same
linear map preserves that equality. Varying the target of one frame then
supplies the whole neighborhood needed for openness. -/
theorem projection_open : IsOpenMap project := by
  intro U hU
  apply isOpen_coinduced.mpr
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨q, hq, he⟩
  have h0 : move (transition p p) (det_transition p p) q ∈ U := by
    rwa [move_id]
  filter_upwards [(continuous_transition p q).continuousAt.eventually (hU.mem_nhds h0)]
    with r hr
  refine ⟨_, hr, ?_⟩
  rw [← act_project, he, act_project, move_self]

theorem projection_quotient : IsOpenQuotientMap project :=
  ⟨onto, continuous_coinduced_rng, projection_open⟩

instance : SecondCountableTopology Point :=
  projection_quotient.isQuotientMap.secondCountableTopology projection_open

theorem continuous_action (g : Space →ₗ[ℝ] Space) (hg : LinearMap.det g = 1) :
    Continuous (act g hg) := by
  apply projection_quotient.isQuotientMap.continuous_iff.mpr
  have hf : Continuous (move g hg) := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact g.continuous_of_finiteDimensional.comp
      ((continuous_apply i).comp continuous_subtype_val)
  have he : act g hg ∘ project = project ∘ move g hg := funext (act_project g hg)
  rw [he]
  exact projection_quotient.continuous.comp hf

section Probability

variable [MeasurableSpace Point] (μ : Measure Point) [IsProbabilityMeasure μ]

/-- Invariance on open sets suffices. -/
def Invariant : Prop :=
  ∀ g : Space →ₗ[ℝ] Space, ∀ hg : LinearMap.det g = 1, ∀ U : Set Point,
    IsOpen U → μ (act g hg ⁻¹' U) = μ U

theorem full_support (hi : Invariant μ) : μ.IsOpenPosMeasure := by
  constructor
  rintro U hU ⟨y, hy⟩ hz
  obtain ⟨q, rfl⟩ := onto y
  have h : ∀ x : Point, ∃ V ∈ 𝓝 x, μ V = 0 := by
    intro x
    obtain ⟨p, rfl⟩ := onto x
    refine ⟨act (transition p q) (det_transition p q) ⁻¹' U, ?_, (hi _ _ U hU).trans hz⟩
    apply (hU.preimage (continuous_action _ _)).mem_nhds
    rw [Set.mem_preimage, act_project, move_self]
    exact hy
  choose V hv hzv using h
  obtain ⟨s, hs, hc⟩ := TopologicalSpace.countable_cover_nhds hv
  have hn : μ (⋃ x ∈ s, V x) = 0 := (measure_biUnion_null_iff hs).mpr (fun x _ => hzv x)
  rw [hc, measure_univ] at hn
  exact one_ne_zero hn

/-- The sole distributional input besides invariance is the primitive
mean identity. All geometric hypotheses of the sharp window are supplied
by the space of lattices itself. -/
theorem diagonal_iff [μ.IsComplete] (hi : Invariant μ)
    (hm : ThreeNull.FrameMean μ (ThreeFrameRealization.primitive ∘ Point.lattice) primitiveIntensity)
    {b : ℝ} (hb : 0 < b) :
    μ.real {x | jointEvent x.lattice b b} =
        b ^ 6 / (2 * zetaThree) - 2 * μ.real {x | triple x.lattice b b} ↔
      b ^ 3 ≤ 2 / Real.sqrt 3 := by
  let _ := full_support μ hi
  exact WindowFinalThree.diagonal_iff Point.lattice (Filter.Eventually.of_forall unit) hm
    project projection_open column hb

end Probability

end

end GrossCrossings.Directional.WindowSpace
