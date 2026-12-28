import GrossCrossings.Directional.WindowThree

/-! # Rectangular version of the first correction

For radii a ≤ b, the extra planes occur first when one of the short
directions has length ≤ a and the ball of radius b has full rank, and
again when two independent directions have length ≤ a. The two events
need not agree. Their diagonal specialization gives the factor two.
-/

namespace GrossCrossings.Directional.WindowRect

noncomputable section

open MeasureTheory ThreeIncidence ThreeZetaIntensity
open ThreePlaneUnique (plane planes)
open WindowThree (Rigid triple_iff)
open scoped Classical

variable {L : Lattice} {a b : ℝ} {x y z : Space}

private theorem mono (L : Lattice) (hab : a ≤ b) :
    planes L a b ⊆ planes L b b := by
  rintro _ ⟨u, hu, v, hv, hi, hua, hvb, rfl⟩
  exact ⟨u, hu, v, hv, hi, hua.trans hab, hvb, rfl⟩

private theorem first_mem (x y : Space) : x ∈ plane x y := by
  rw [plane, Matrix.range_cons_cons_empty]
  exact Submodule.subset_span (by simp)

private theorem second_mem (x y : Space) : y ∈ plane x y := by
  rw [plane, Matrix.range_cons_cons_empty]
  exact Submodule.subset_span (by simp)

private theorem escape (hi : LinearIndependent ℝ (Fin.cons z ![x,y] : Fin 3 → Space)) :
    x ∉ plane y z := by
  have h := hi.notMem_span_image (s := ({2,0} : Set (Fin 3))) (x := 1) (by simp)
  rw [Set.image_insert_eq, Set.image_singleton] at h
  rw [plane, Matrix.range_cons_cons_empty]
  exact h

private theorem independent (hi : LinearIndependent ℝ ![x,y]) (hz : z ∉ plane x y) :
    LinearIndependent ℝ ![x,z] ∧ LinearIndependent ℝ ![y,z] := by
  constructor
  · apply (LinearIndependent.pair_iff' (show x ≠ 0 from hi.ne_zero 0)).mpr
    rintro r rfl
    exact hz (Submodule.smul_mem _ r (first_mem x y))
  apply (LinearIndependent.pair_iff' (show y ≠ 0 from hi.ne_zero 1)).mpr
  rintro r rfl
  exact hz (Submodule.smul_mem _ r (second_mem x y))

/-- An independent short pair can be extended while retaining both vectors. -/
private theorem extend_pair (h : triple L b b) (hi : LinearIndependent ℝ ![x,y]) :
    ∃ z ∈ L, ‖z‖ ≤ b ∧ z ∉ plane x y := by
  by_contra! hc
  obtain ⟨u, hu, v, hv, w, hw, ht, hub, hvb, hwb⟩ := h
  have hle : plane u v ≤ plane x y := by
    rw [plane, Matrix.range_cons_cons_empty, Submodule.span_le]
    exact Set.insert_subset (hc u hu hub) (Set.singleton_subset_iff.mpr (hc v hv hvb))
  obtain ⟨huv, hn⟩ := linearIndependent_finCons.mp ht
  have he := Submodule.eq_of_le_of_finrank_eq hle
    ((finrank_span_eq_card huv).trans (finrank_span_eq_card hi).symm)
  apply hn
  change w ∈ plane u v
  rw [he]
  exact hc w hw hwb

variable [DiscreteTopology L]

private theorem count_mono (L : Lattice) [DiscreteTopology L] (hab : a ≤ b) :
    (planes L a b).ncard ≤ (planes L b b).ncard :=
  Set.ncard_le_ncard (mono L hab) (finite_planes _ le_rfl)

theorem two_iff (hab : a ≤ b) :
    2 ≤ (planes L a b).ncard ↔ jointEvent L a b ∧ triple L b b := by
  constructor
  · intro h
    exact ⟨(joint_iff hab).mpr ((Set.ncard_pos (finite_planes L hab)).mp (by omega)),
      triple_iff.mpr (h.trans (count_mono _ hab))⟩
  rintro ⟨hj, ht⟩
  obtain ⟨_, x, hx, y, hy, hi, hxa, hyb, _⟩ := (joint_iff hab).mp hj
  obtain ⟨z, hz, hzb, hn⟩ := extend_pair ht hi
  exact two_planes hab hx hy hz (hi.finCons hn) hxa hyb hzb

/-- Given two independent short vectors of length ≤ a, any third direction
outside their plane and of length ≤ b supplies two more qualifying planes. -/
theorem three_le (hab : a ≤ b) (hj : jointEvent L a a) (ht : triple L b b) :
    3 ≤ (planes L a b).ncard := by
  obtain ⟨_, x, hx, y, hy, hi, hxa, hya, _⟩ := (joint_iff le_rfl).mp hj
  obtain ⟨z, hz, hzb, hn⟩ := extend_pair ht hi
  obtain ⟨hxz, hyz⟩ := independent hi hn
  let S : Set Plane := {plane x y, plane x z, plane y z}
  have hs : S ⊆ planes L a b := by
    refine Set.insert_subset ⟨x, hx, y, hy, hi, hxa, hya.trans hab, rfl⟩ ?_
    refine Set.insert_subset ⟨x, hx, z, hz, hxz, hxa, hzb, rfl⟩ ?_
    exact Set.singleton_subset_iff.mpr ⟨y, hy, z, hz, hyz, hya, hzb, rfl⟩
  have h₁ : plane x y ∉ ({plane x z, plane y z} : Set Plane) := by
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h|h) <;> apply hn <;> rw [h] <;> exact second_mem _ _
  have h₂ : plane x z ≠ plane y z := by
    intro h
    apply escape (hi.finCons hn)
    rw [← h]
    exact first_mem _ _
  have hS : S.ncard = 3 := by
    unfold S
    rw [Set.ncard_insert_of_notMem h₁, Set.ncard_pair h₂]
  exact hS.ge.trans (Set.ncard_le_ncard hs (finite_planes _ hab))

/-- When only one direction reaches a, the plane through the other two
directions cannot qualify. -/
theorem three_iff (hab : a ≤ b) (hcap : (planes L b b).ncard ≤ 3) :
    3 ≤ (planes L a b).ncard ↔ jointEvent L a a ∧ triple L b b := by
  refine ⟨fun h => ?_, fun h => three_le hab h.1 h.2⟩
  obtain ⟨hj, ht⟩ := (two_iff (L := L) hab).mp (by omega)
  obtain ⟨_, x, hx, y, hy, hi, hxa, hyb, _⟩ := (joint_iff hab).mp hj
  obtain ⟨z, hz, hzb, hn⟩ := extend_pair ht hi
  have he : planes L a b = planes L b b :=
    Set.eq_of_subset_of_ncard_le (mono L hab) (hcap.trans h) (finite_planes L le_rfl)
  have hmem : plane y z ∈ planes L a b := by
    rw [he]
    exact ⟨y, hy, z, hz, (independent hi hn).2, hyb, hzb, rfl⟩
  obtain ⟨u, hu, v, _, huv, hua, _, he'⟩ := hmem
  have hux : LinearIndependent ℝ ![u,x] := by
    apply (LinearIndependent.pair_iff' (show u ≠ 0 from huv.ne_zero 0)).mpr
    intro c hc
    apply escape (hi.finCons hn)
    rw [he', ← hc]
    exact Submodule.smul_mem _ c (first_mem u v)
  exact ⟨⟨⟨u, hu, huv.ne_zero 0, hua⟩, u, hu, x, hx, hux, hua, hxa⟩, ht⟩

theorem plane_count (hab : a ≤ b) (hcap : (planes L b b).ncard ≤ 3) :
    (planes L a b).ncard = (if jointEvent L a b then 1 else 0) +
      (if jointEvent L a b ∧ triple L b b then 1 else 0) +
      (if jointEvent L a a ∧ triple L b b then 1 else 0) := by
  have hj := (joint_iff (L := L) hab).trans (Set.ncard_pos (finite_planes L hab)).symm
  have hm := (count_mono L hab).trans hcap
  have h₂ := two_iff (L := L) hab
  have h₃ := three_iff hab hcap
  simp only [← h₂, ← h₃]
  rw [hj]
  split_ifs <;> omega

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] (Λ : Ω → Lattice)
    [∀ ω, DiscreteTopology (Λ ω)] {μ : Measure Ω} [IsFiniteMeasure μ] [μ.IsComplete]

omit [IsFiniteMeasure μ] [μ.IsComplete] in
private theorem measurable_joint (hN : ThreeJointLaw.PlaneMeasurable Λ) (hab : a ≤ b) :
    MeasurableSet {ω | jointEvent (Λ ω) a b} := by
  have he : {ω | jointEvent (Λ ω) a b} = {ω | 0 < (planes (Λ ω) a b).ncard} := by
    ext ω
    exact (joint_iff hab).trans (Set.ncard_pos (finite_planes _ hab)).symm
  rw [he]
  exact measurableSet_lt measurable_const (hN a b hab)

/-- The exact two-cutoff correction, including the upper endpoint. The
first correction event asks for lengths one and three, the second for
lengths two and three. Rank-three samples can contribute to both. -/
theorem correction_closed (ha : 0 < a) (hab : a ≤ b)
    (hm : ThreeNull.FrameMean μ (ThreeFrameRealization.primitive ∘ Λ) primitiveIntensity)
    (hr : ∀ᵐ ω ∂μ, ∀ t : ℝ, 0 < t → t < b → Rigid (Λ ω) t) :
    μ.real {ω | jointEvent (Λ ω) a b} +
      μ.real {ω | jointEvent (Λ ω) a b ∧ triple (Λ ω) b b} +
      μ.real {ω | jointEvent (Λ ω) a a ∧ triple (Λ ω) b b} =
      ThreeJointLaw.J a b zetaThree := by
  let A := {ω | jointEvent (Λ ω) a b}
  let B := {ω | jointEvent (Λ ω) a b ∧ triple (Λ ω) b b}
  let C := {ω | jointEvent (Λ ω) a a ∧ triple (Λ ω) b b}
  let N := fun ω => (planes (Λ ω) a b).ncard
  have hN := ThreePlaneMeasurable.planeMeasurable Λ hm
  have ht : MeasurableSet {ω | triple (Λ ω) b b} := by
    have he : {ω | triple (Λ ω) b b} = {ω | 2 ≤ (planes (Λ ω) b b).ncard} := by
      ext ω
      exact triple_iff
    rw [he]
    exact measurableSet_le measurable_const (hN _ _ le_rfl)
  have hA : MeasurableSet A := measurable_joint Λ hN hab
  have hB : MeasurableSet B := hA.inter ht
  have hC : MeasurableSet C := (measurable_joint Λ hN (le_refl a)).inter ht
  have he : (fun ω => (N ω : ℝ)) =ᵐ[μ]
      (fun ω => A.indicator (1 : Ω → ℝ) ω + B.indicator (1 : Ω → ℝ) ω +
        C.indicator (1 : Ω → ℝ) ω) := by
    filter_upwards [hm.ae_regular b b, hr] with ω hω h
    have hcap : (planes (Λ ω) b b).ncard ≤ 3 := by
      by_cases hh : triple (Λ ω) b b
      · exact (WindowThree.three_planes_of_below h
          (fun p hp => (hω p (ThreePrimitiveLaw.primitive_of_frame hp)).2.2.2.1) hh).le
      have hlt := mt triple_iff.mpr hh
      omega
    have coe (P : Prop) [Decidable P] :
        ((if P then 1 else 0 : ℕ) : ℝ) = if P then 1 else 0 := by
      split <;> simp
    simp only [N, plane_count hab hcap, Nat.cast_add, coe, A, B, C, Set.indicator,
      Set.mem_ofPred_eq, Pi.one_apply]
  have hmean := ThreePrimitiveLaw.reduced_mean Λ hm ThreeEvaluatedLaw.sector
  have hi := ThreeJointLaw.count_integrable Λ zetaThree_pos hmean ha hab
  have hfour : ∀ᵐ ω ∂μ, (frames (Λ ω) a b).ncard = 4 * N ω :=
    (ThreePrimitiveLaw.ae_regular Λ hm a b).mono fun _ h => count_frames hab h.1
  have hav := (ThreePlaneCount.frame_mean hi hfour).2.trans (hmean a b ha hab)
  have hi₁ : Integrable (A.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hA
  have hi₂ : Integrable (B.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hB
  have hi₃ : Integrable (C.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hC
  have hiAB : Integrable (fun ω => A.indicator (1 : Ω → ℝ) ω +
      B.indicator (1 : Ω → ℝ) ω) μ := hi₁.add hi₂
  rw [integral_congr_ae he, integral_add hiAB hi₃, integral_add hi₁ hi₂,
    integral_indicator_one hA, integral_indicator_one hB, integral_indicator_one hC,
    ThreeFrameIntegral.joint_eq] at hav
  rw [ThreeJointLaw.J_eq]
  exact hav

end Probability

end

end GrossCrossings.Directional.WindowRect
