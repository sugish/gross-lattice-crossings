import GrossCrossings.Directional.WindowTransferLabels

/-! # No length atoms at any fixed radius -/

noncomputable section

namespace GrossCrossings.Directional.WindowFixed

open MeasureTheory Filter Topology Module ThreeFrameRealization
open scoped ENNReal

theorem top_pairs {L : Submodule ℤ Space} {u v a : Space}
    (H : WindowVoronoi.Shortest L u v a) :
    (u,a) ∈ primitive L ∧ (v,a) ∈ primitive L := by
  let B := basisOfLinearIndependentOfCardEqFinrank H.independent finrank_euclideanSpace.symm
  have hb : ⇑B = (Fin.cons a ![u,v] : Fin 3 → Space) :=
    coe_basisOfLinearIndependentOfCardEqFinrank H.independent _
  have h0 : B 0 = a := by rw [hb]; rfl
  have h1 : B 1 = u := by rw [hb]; rfl
  have h2 : B 2 = v := by rw [hb]; rfl
  have ha (i j : Fin 3) : B.coord i (B j) = if j = i then 1 else 0 := by
    simp [Basis.coord_apply, Finsupp.single_apply]
  have h (x : Space) (hx : x ∈ L) : ∃ k m n : ℤ, x = k • B 0 + (m • B 1 + n • B 2) := by
    rw [h0,h1,h2]
    exact H.generates x hx
  have pair (i : Fin 3) (hi : i ≠ 0) :
      LinearIndependent ℝ ![B i,B 0] := by
    apply LinearIndependent.pair_iff.mpr
    intro x y he
    have hI := congrArg (B.coord i) he
    have hZ := congrArg (B.coord 0) he
    simpa [ha,hi,Ne.symm hi] using And.intro hI hZ
  have back (x : Space) (hx : x ∈ L) :
      Submodule.span ℤ ({x,a} : Set Space) ≤ ThreeSaturation.plane L x a := by
    apply Submodule.span_le.mpr
    intro y hy
    refine ⟨?_,Submodule.subset_span hy⟩
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact hx
    rw [Set.mem_singleton_iff] at hy
    exact hy.symm ▸ H.top
  constructor
  · refine ⟨H.pair.left,H.top,by rw [← h1,← h0]; exact pair 1 (by decide),
      le_antisymm ?_ (back u H.pair.left)⟩
    intro x hx
    obtain ⟨k,m,n,hx'⟩ := h x hx.1
    obtain ⟨s,t,he⟩ := Submodule.mem_span_pair.mp
      (show x ∈ Submodule.span ℝ ({u,a} : Set Space) from hx.2)
    rw [← h1,← h0,hx'] at he
    have hn := congrArg (B.coord 2) he
    simp at hn
    have hn' : n = 0 := by exact_mod_cast hn.symm
    exact Submodule.mem_span_pair.mpr ⟨m,k,by simpa [hn',h1,h0,add_comm] using hx'.symm⟩
  refine ⟨H.pair.right,H.top,by rw [← h2,← h0]; exact pair 2 (by decide),
    le_antisymm ?_ (back v H.pair.right)⟩
  intro x hx
  obtain ⟨k,m,n,hx'⟩ := h x hx.1
  obtain ⟨s,t,he⟩ := Submodule.mem_span_pair.mp
    (show x ∈ Submodule.span ℝ ({v,a} : Set Space) from hx.2)
  rw [← h2,← h0,hx'] at he
  have hm := congrArg (B.coord 1) he
  simp at hm
  have hm' : m = 0 := by exact_mod_cast hm.symm
  exact Submodule.mem_span_pair.mpr ⟨n,k,by simpa [hm',h2,h0,add_comm] using hx'.symm⟩

variable {R X Ω ι : Type*} [TopologicalSpace R] [TopologicalSpace X]
    {π : R → X} {e : R → (Space ≃L[ℝ] Space)}
    {L : Submodule ℤ Space} {Λ : R → Submodule ℤ Space}
    {F : X → Observation} [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Ω]
    {m : Measure Ω} {μ : ProbabilityMeasure X}
    {r : Ω → R} {c : ℝ≥0∞} [∀ s, DiscreteTopology (Λ s)]

theorem Chart.transfer_ae (H : Chart π e L Λ F)
    (hp : MeasurePreserving (π ∘ r) m (μ : Measure X))
    (hm : ThreeNull.FrameMean m (primitive ∘ (Λ ∘ r)) c)
    {P : Observation → Prop} (hq : MeasurableSet {z | P z})
    (ha : ∀ᵐ ω ∂m, P (F ((π ∘ r) ω))) : ∀ᵐ x ∂(μ : Measure X), P (F x) := by
  have hf := ae_observe (H.ae_continuous hp hm)
  let g := hf.mk F
  have hh : ∀ᵐ x ∂(μ : Measure X), P (g x) := by
    rw [← hp.map_eq]
    apply (ae_map_iff hp.measurable.aemeasurable (hq.preimage hf.measurable_mk)).mpr
    have hfg : ∀ᵐ x ∂m.map (π ∘ r), F x = g x := by
      rw [hp.map_eq]
      exact hf.ae_eq_mk
    filter_upwards [ae_of_ae_map hp.measurable.aemeasurable hfg,ha] with ω hω hω'
    exact (congrArg P hω).mp hω'
  filter_upwards [hf.ae_eq_mk,hh] with x hx hx'
  exact (congrArg P hx).mpr hx'

theorem Chart.radii (H : Chart π e L Λ F)
    (hp : MeasurePreserving (π ∘ r) m (μ : Measure X))
    (hm : ThreeNull.FrameMean m (primitive ∘ (Λ ∘ r)) c)
    (b : ℝ) (j : Fin 3) : ∀ᵐ x ∂(μ : Measure X), (F x).1 j ≠ b := by
  apply H.transfer_ae hp hm (P := fun z => z.1 j ≠ b)
    ((isClosed_eq ((continuous_apply j).comp continuous_fst) continuous_const).measurableSet.compl)
  filter_upwards [hm.ae_avoid (ThreeNull.exceptional_measurable b b)
    (ThreeNull.exceptional_null b b)] with ω hω
  obtain ⟨t,ht,hF⟩ := H.realizes (r ω)
  have hu := hω _ (mem_primitive ht.pair)
  have ha := hω _ (top_pairs ht).1
  rw [Function.comp_apply, hF]
  intro he
  fin_cases j
  · exact hu (Or.inl (Or.inl (Or.inr he)))
  · exact hu (Or.inr he)
  exact ha (Or.inr he)

end GrossCrossings.Directional.WindowFixed
