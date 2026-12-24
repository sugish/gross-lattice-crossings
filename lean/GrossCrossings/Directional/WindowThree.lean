import GrossCrossings.Directional.ThreeEvaluatedLaw

/-!
# The first correction to the three-dimensional plane count

The pointwise arguments use closed balls and allow ties. The geometric input
`Rigid` is needed only to exclude a fourth short line when the short vectors
span the ambient space. Measurability of the third-minimum event follows
from its equivalence to having at least two planes, without rigidity.

The probability formula uses the primitive-frame mean and the previously
evaluated Euclidean sector integral.
-/

namespace GrossCrossings.Directional.WindowThree

noncomputable section

open MeasureTheory ThreeIncidence ThreeZetaIntensity
open ThreePlaneUnique (plane planes)
open scoped Classical

/-- All short vectors lie on the lines of any short independent triple.
Vacuous if no such triple exists. -/
def Rigid (L : Lattice) (b : ℝ) : Prop :=
  ∀ v : Fin 3 → Space, (∀ i, v i ∈ L) → LinearIndependent ℝ v →
    (∀ i, ‖v i‖ ≤ b) → ∀ x ∈ L, ‖x‖ ≤ b → ∃ i, ∃ c : ℝ, c • v i = x

variable {L : Lattice} {b : ℝ} {v : Fin 3 → Space}

private theorem span_eq {x y z w : Space} (hxy : LinearIndependent ℝ ![x,y])
    (hzw : LinearIndependent ℝ ![z,w]) (hx : x ∈ plane z w) (hy : y ∈ plane z w) :
    plane x y = plane z w := by
  have hle : plane x y ≤ plane z w := by
    rw [plane, Matrix.range_cons_cons_empty, Submodule.span_le]
    exact Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)
  exact Submodule.eq_of_le_of_finrank_eq hle
    ((finrank_span_eq_card hxy).trans (finrank_span_eq_card hzw).symm)

private theorem index_mem {i j k : Fin 3} (h : k ∈ ({i,j} : Set (Fin 3))) :
    v k ∈ plane (v i) (v j) := by
  rw [plane, Matrix.range_cons_cons_empty]
  apply Submodule.subset_span
  rcases Set.mem_insert_iff.mp h with rfl | h
  · exact Set.mem_insert _ _
  rw [Set.mem_singleton_iff.mp h]
  simp

private theorem index_not_mem (hi : LinearIndependent ℝ v) {i j k : Fin 3}
    (h : k ∉ ({i,j} : Set (Fin 3))) : v k ∉ plane (v i) (v j) := by
  simpa only [plane, Matrix.range_cons_cons_empty, Set.image_insert_eq, Set.image_singleton]
    using hi.notMem_span_image h

private theorem indep_pair (hi : LinearIndependent ℝ v) {i j : Fin 3} (hne : i ≠ j) :
    LinearIndependent ℝ ![v i, v j] := by
  have hinj : Function.Injective (![i,j] : Fin 2 → Fin 3) := by
    intro r s h
    fin_cases r <;> fin_cases s <;> first | rfl | exact (hne h).elim | exact (hne h.symm).elim
  have he : ![v i, v j] = v ∘ ![i,j] := by
    funext r
    fin_cases r <;> rfl
  rw [he]
  exact hi.comp _ hinj

/-- Every qualifying plane is one of the three coordinate planes
of the triple. No basis hypothesis over the integers is required. -/
theorem planes_eq (hr : Rigid L b) (hL : ∀ i, v i ∈ L)
    (hi : LinearIndependent ℝ v) (hb : ∀ i, ‖v i‖ ≤ b) :
    planes L b b = {plane (v 0) (v 1), plane (v 0) (v 2), plane (v 1) (v 2)} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, y, hy, hxy, hxb, hyb, rfl⟩
    obtain ⟨i, c, hc⟩ := hr v hL hi hb x hx hxb
    obtain ⟨j, d, hd⟩ := hr v hL hi hb y hy hyb
    have eq (m n : Fin 3) (hmn : m ≠ n) (h : i ∈ ({m,n} : Set (Fin 3)) ∧ j ∈
        ({m,n} : Set (Fin 3))) : plane x y = plane (v m) (v n) := by
      apply span_eq hxy (indep_pair hi hmn)
      · rw [← hc]
        exact Submodule.smul_mem _ c (index_mem h.1)
      · rw [← hd]
        exact Submodule.smul_mem _ d (index_mem h.2)
    have choice : ∀ i j : Fin 3,
        (i ∈ ({0,1} : Set (Fin 3)) ∧ j ∈ ({0,1} : Set (Fin 3))) ∨
        (i ∈ ({0,2} : Set (Fin 3)) ∧ j ∈ ({0,2} : Set (Fin 3))) ∨
        (i ∈ ({1,2} : Set (Fin 3)) ∧ j ∈ ({1,2} : Set (Fin 3))) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      decide
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact (choice i j).imp (eq 0 1 (by decide))
      (Or.imp (eq 0 2 (by decide)) (eq 1 2 (by decide)))
  have inc (i j : Fin 3) (h : i ≠ j) : plane (v i) (v j) ∈ planes L b b :=
    ⟨_, hL i, _, hL j, indep_pair hi h, hb i, hb j, rfl⟩
  exact Set.insert_subset (inc 0 1 (by decide)) (Set.insert_subset (inc 0 2 (by decide))
    (Set.singleton_subset_iff.mpr (inc 1 2 (by decide))))

theorem three_planes (hr : Rigid L b) (ht : triple L b b) :
    (planes L b b).ncard = 3 := by
  obtain ⟨x, hx, y, hy, z, hz, hi, hxb, hyb, hzb⟩ := ht
  let w : Fin 3 → Space := Fin.cons z ![x,y]
  change LinearIndependent ℝ w at hi
  have hw : ∀ i, w i ∈ L := by
    intro i
    fin_cases i
    · exact hz
    · exact hx
    · exact hy
  have hb : ∀ i, ‖w i‖ ≤ b := by
    intro i
    fin_cases i
    · exact hzb
    · exact hxb
    · exact hyb
  have diff {i j k l r : Fin 3} (h : r ∈ ({i,j} : Set (Fin 3)))
      (h' : r ∉ ({k,l} : Set (Fin 3))) : plane (w i) (w j) ≠ plane (w k) (w l) :=
    fun he => index_not_mem hi h' (he ▸ index_mem (v := w) h)
  have h₁ : plane (w 0) (w 1) ∉ ({plane (w 0) (w 2), plane (w 1) (w 2)} : Set Plane) := by
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact not_or.mpr ⟨diff (r := 1) (by simp) (by simp), diff (r := 0) (by simp) (by simp)⟩
  have h₂ : plane (w 0) (w 2) ≠ plane (w 1) (w 2) := diff (r := 0) (by simp) (by simp)
  rw [planes_eq hr hw hi hb, Set.ncard_insert_of_notMem h₁, Set.ncard_pair h₂]

variable [DiscreteTopology L]

/-- Two distinct short planes witness three independent short vectors.
This equivalence holds at every radius, without a no-ties condition. -/
theorem triple_iff : triple L b b ↔ 2 ≤ (planes L b b).ncard := by
  constructor
  · rintro ⟨u, hu, w, hw, x, hx, hi, hub, hwb, hxb⟩
    exact two_planes le_rfl hu hw hx hi hub hwb hxb
  intro h
  obtain ⟨_, ⟨x, hx, y, hy, hi, hxb, hyb, rfl⟩, _,
    ⟨z, hz, w, hw, hj, hzb, hwb, rfl⟩, hne⟩ :=
    (Set.one_lt_ncard (finite_planes L (le_refl b))).mp h
  by_contra hn
  have mem (u : Space) (hu : u ∈ L) (hub : ‖u‖ ≤ b) : u ∈ plane x y := by
    by_contra hu'
    exact hn ⟨x, hx, y, hy, u, hu, hi.finCons hu', hxb, hyb, hub⟩
  exact hne (span_eq hj hi (mem z hz hzb) (mem w hw hwb)).symm

/-- The count is zero, one or three. In particular each extra incidence
above the first is charged exactly twice to the third-minimum event. -/
theorem plane_count_of_three (h : triple L b b → (planes L b b).ncard = 3) :
    (planes L b b).ncard =
      (if jointEvent L b b then 1 else 0) + (if triple L b b then 2 else 0) := by
  classical
  have hj := (joint_iff (L := L) (le_refl b)).trans
    (Set.ncard_pos (finite_planes L (le_refl b))).symm
  by_cases ht : triple L b b
  · have h3 := h ht
    rw [if_pos (hj.mpr (by omega)), if_pos ht, h3]
  have hlt := mt triple_iff.mpr ht
  rw [if_neg ht]
  by_cases he : jointEvent L b b
  · rw [if_pos he, Nat.add_zero]
    exact Nat.le_antisymm (Nat.le_of_not_gt hlt) (hj.mp he)
  rw [if_neg he]
  exact Nat.eq_zero_of_not_pos (mt hj.mpr he)

theorem plane_count (hr : Rigid L b) :
    (planes L b b).ncard =
      (if jointEvent L b b then 1 else 0) + (if triple L b b then 2 else 0) :=
  plane_count_of_three (three_planes hr)

/-- A tie-free upper radius can be decreased without losing any of the
finitely many qualifying planes. This is only a statement about their
minimal frames, not about arbitrary vectors on the sphere. -/
theorem three_planes_of_below
    (hr : ∀ t : ℝ, 0 < t → t < b → Rigid L t)
    (hcut : ∀ p ∈ frames L b b, ‖p.2‖ ≠ b) (ht : triple L b b) :
    (planes L b b).ncard = 3 := by
  have hn : (frames L b b).Nonempty := by
    have h2 := triple_iff.mp ht
    obtain ⟨W, hW⟩ := (Set.ncard_pos (finite_planes L (le_refl b))).mp (by omega)
    obtain ⟨p, hp, _⟩ := exists_frame le_rfl hW
    exact ⟨p, hp⟩
  obtain ⟨p, hp, hmax⟩ := Set.exists_max_image _ (fun q => ‖q.2‖) (finite_frames L b b) hn
  let t := ‖p.2‖
  have ht0 : 0 < t := norm_pos_iff.mpr (hp.1.indep.ne_zero 1)
  have htb : t < b := lt_of_le_of_ne hp.2.2 (hcut p hp)
  have he : frames L b b = frames L t t := by
    ext q
    constructor
    · intro hq
      exact ⟨hq.1, hq.1.ordered.trans (hmax q hq), hmax q hq⟩
    intro hq
    exact ⟨hq.1, hq.2.1.trans htb.le, hq.2.2.trans htb.le⟩
  have he' : planes L b b = planes L t t := by
    rw [← planes_image L (le_refl b), ← planes_image L (le_refl t), he]
  rw [he']
  apply three_planes (hr t ht0 htb)
  rw [triple_iff, ← he']
  exact triple_iff.mp ht

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] (Λ : Ω → Lattice)
    [∀ ω, DiscreteTopology (Λ ω)] {μ : Measure Ω} [IsFiniteMeasure μ] [μ.IsComplete]

/-- In particular this needs no prior assumption on the measurability
of the third minimum, and no separate hypothesis about ties. -/
theorem correction_of_three (hb : 0 < b)
    (hm : ThreeNull.FrameMean μ (ThreeFrameRealization.primitive ∘ Λ) primitiveIntensity)
    (hr : ∀ᵐ ω ∂μ, triple (Λ ω) b b → (planes (Λ ω) b b).ncard = 3) :
    μ.real {ω | jointEvent (Λ ω) b b} = b ^ 6 / (2 * zetaThree) -
      2 * μ.real {ω | triple (Λ ω) b b} := by
  let N := fun ω => (planes (Λ ω) b b).ncard
  have hN : Measurable N := ThreePlaneMeasurable.planeMeasurable Λ hm b b le_rfl
  have h₂ : MeasurableSet {ω | jointEvent (Λ ω) b b} := by
    have he : {ω | jointEvent (Λ ω) b b} = {ω | 0 < N ω} := by
      ext ω
      exact (joint_iff le_rfl).trans (Set.ncard_pos (finite_planes _ le_rfl)).symm
    rw [he]
    exact measurableSet_lt measurable_const hN
  have h₃ : MeasurableSet {ω | triple (Λ ω) b b} := by
    have he : {ω | triple (Λ ω) b b} = {ω | 2 ≤ N ω} := by
      ext ω
      exact triple_iff
    rw [he]
    exact measurableSet_le measurable_const hN
  have he : (fun ω => (N ω : ℝ)) =ᵐ[μ]
      (fun ω => {ω | jointEvent (Λ ω) b b}.indicator (fun _ => (1 : ℝ)) ω +
        {ω | triple (Λ ω) b b}.indicator (fun _ => (2 : ℝ)) ω) := by
    filter_upwards [hr] with ω hω
    by_cases h : jointEvent (Λ ω) b b <;> by_cases h' : triple (Λ ω) b b <;>
      norm_num [N, plane_count_of_three hω, Set.indicator, h, h']
  have hmean := ThreePrimitiveLaw.reduced_mean Λ hm ThreeEvaluatedLaw.sector
  have hi := ThreeJointLaw.count_integrable Λ zetaThree_pos hmean hb le_rfl
  have hfour : ∀ᵐ ω ∂μ, (frames (Λ ω) b b).ncard = 4 * N ω :=
    (ThreePrimitiveLaw.ae_regular Λ hm b b).mono fun _ h => count_frames le_rfl h.1
  have hav : (∫ ω, (N ω : ℝ) ∂μ) = b ^ 6 / (2 * zetaThree) :=
    (ThreePlaneCount.frame_mean hi hfour).2.trans
      ((hmean b b hb le_rfl).trans (ThreeFrameIntegral.diagonal b zetaThree))
  rw [integral_congr_ae he, integral_add ((integrable_const (1 : ℝ)).indicator h₂)
    ((integrable_const (2 : ℝ)).indicator h₃), integral_indicator h₂, integral_indicator h₃,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul] at hav
  rw [← hav]
  ring

/-- The first correction, given rigidity at the specified radius. -/
theorem correction (hb : 0 < b)
    (hm : ThreeNull.FrameMean μ (ThreeFrameRealization.primitive ∘ Λ) primitiveIntensity)
    (hr : ∀ᵐ ω ∂μ, Rigid (Λ ω) b) :
    μ.real {ω | jointEvent (Λ ω) b b} = b ^ 6 / (2 * zetaThree) -
      2 * μ.real {ω | triple (Λ ω) b b} :=
  correction_of_three Λ hb hm (hr.mono fun _ h => three_planes h)

/-- For the closed upper endpoint only rigidity strictly below it is
required. The primitive-frame mean rules out ties at the given radius. -/
theorem correction_closed (hb : 0 < b)
    (hm : ThreeNull.FrameMean μ (ThreeFrameRealization.primitive ∘ Λ) primitiveIntensity)
    (hr : ∀ᵐ ω ∂μ, ∀ t : ℝ, 0 < t → t < b → Rigid (Λ ω) t) :
    μ.real {ω | jointEvent (Λ ω) b b} = b ^ 6 / (2 * zetaThree) -
      2 * μ.real {ω | triple (Λ ω) b b} := by
  apply correction_of_three Λ hb hm
  filter_upwards [hm.ae_regular b b, hr] with ω hω h
  exact three_planes_of_below h fun p hp =>
    (hω p (ThreePrimitiveLaw.primitive_of_frame hp)).2.2.2.1

end Probability

end

end GrossCrossings.Directional.WindowThree
