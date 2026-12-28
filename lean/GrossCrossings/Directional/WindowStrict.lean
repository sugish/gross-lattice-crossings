import GrossCrossings.Directional.WindowRect

/-! # Sharpness of the first correction

An independent triple together with the difference of its last two
vectors forces at least four planes. A hexagonal plane and its normal
realize this configuration. Strict cuts make it persist on an open set
of oriented frames.
-/

namespace GrossCrossings.Directional.WindowStrict

noncomputable section

open MeasureTheory ThreeIncidence ThreeZetaIntensity ThreeOpenFrames
open ThreePlaneUnique (plane planes)
open scoped RealInnerProductSpace

variable {L : Lattice} {a b t : ℝ}

private theorem left_mem (x y : Space) : x ∈ plane x y := by
  rw [plane, Matrix.range_cons_cons_empty]
  exact Submodule.subset_span (by simp)

private theorem right_mem (x y : Space) : y ∈ plane x y := by
  rw [plane, Matrix.range_cons_cons_empty]
  exact Submodule.subset_span (by simp)

/-- A short difference gives an extra plane. No tie exclusion is needed. -/
theorem four_planes [DiscreteTopology L] {x y z : Space}
    (hi : LinearIndependent ℝ (Fin.cons z ![x,y] : Fin 3 → Space))
    (hx : x ∈ L) (hy : y ∈ L) (hz : z ∈ L)
    (hxb : ‖x‖ ≤ b) (hyb : ‖y‖ ≤ b) (hzb : ‖z‖ ≤ b) (hdb : ‖y - x‖ ≤ b) :
    4 ≤ (planes L b b).ncard := by
  obtain ⟨hxy, hn⟩ := linearIndependent_finCons.mp hi
  change z ∉ plane x y at hn
  have hxz : x ∉ plane y z := by
    have h := hi.notMem_span_image (s := ({2,0} : Set (Fin 3))) (x := 1) (by simp)
    rw [Set.image_insert_eq, Set.image_singleton] at h
    rw [plane, Matrix.range_cons_cons_empty]
    exact h
  have hyz : y ∉ plane x z := by
    have h := hi.notMem_span_image (s := ({1,0} : Set (Fin 3))) (x := 2) (by simp)
    rw [Set.image_insert_eq, Set.image_singleton] at h
    rw [plane, Matrix.range_cons_cons_empty]
    exact h
  have hD : y - x ∈ plane x y := Submodule.sub_mem _ (right_mem x y) (left_mem x y)
  have hd0 : y - x ≠ 0 := sub_ne_zero.mpr (hxy.injective.ne (by decide : (1 : Fin 2) ≠ 0))
  have pair (v : Space) (hv : v ≠ 0) (hv' : v ∈ plane x y) :
      LinearIndependent ℝ ![v,z] := by
    apply (LinearIndependent.pair_iff' hv).mpr
    rintro r rfl
    exact hn (Submodule.smul_mem _ r hv')
  let S : Set Plane := {plane x y, plane x z, plane y z, plane (y-x) z}
  have hs : S ⊆ planes L b b := by
    refine Set.insert_subset ⟨x, hx, y, hy, hxy, hxb, hyb, rfl⟩ ?_
    refine Set.insert_subset ⟨x, hx, z, hz, pair x (hxy.ne_zero 0) (left_mem x y),
      hxb, hzb, rfl⟩ ?_
    refine Set.insert_subset ⟨y, hy, z, hz, pair y (hxy.ne_zero 1) (right_mem x y),
      hyb, hzb, rfl⟩ ?_
    exact Set.singleton_subset_iff.mpr ⟨y-x, L.sub_mem hy hx, z, hz, pair _ hd0 hD, hdb,
      hzb, rfl⟩
  have h₁ : plane x y ∉ ({plane x z, plane y z, plane (y-x) z} : Set Plane) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h|h|h) <;> apply hn <;> rw [h] <;> exact right_mem _ _
  have h₂ : plane x z ∉ ({plane y z, plane (y-x) z} : Set Plane) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h|h)
    · apply hxz
      rw [← h]
      exact left_mem _ _
    · apply hyz
      have hm : y-x ∈ plane x z := h.symm ▸ left_mem (y-x) z
      simpa using Submodule.add_mem _ hm (left_mem x z)
  have h₃ : plane y z ≠ plane (y-x) z := by
    intro h
    apply hxz
    have hm : y-x ∈ plane y z := h.symm ▸ left_mem (y-x) z
    simpa using Submodule.sub_mem _ (left_mem y z) hm
  have hS : S.ncard = 4 := by
    unfold S
    rw [Set.ncard_insert_of_notMem h₁, Set.ncard_insert_of_notMem h₂, Set.ncard_pair h₃]
  exact hS.ge.trans (Set.ncard_le_ncard hs (finite_planes _ le_rfl))

/-- Height factor of the equilateral triangle. -/
def k : ℝ := Real.sqrt 3 / 2

theorem k_pos : 0 < k := by unfold k; positivity
theorem k_sq : k^2 = 3/4 := by
  rw [k, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

def scale (t : ℝ) : Fin 3 → ℝ := ![(k*t^2)⁻¹, t, k*t]
def axis (t : ℝ) (i : Fin 3) : Space := scale t i • standard i

def hex (t : ℝ) : Fin 3 → Space :=
  Function.update (axis t) 2 (axis t 2 + (1/2 : ℝ) • axis t 1)

theorem det_hex (ht : 0 < t) : standard.det (hex t) = 1 := by
  have hz : standard.det (Function.update (axis t) 2 (axis t 1)) = 0 := by
    apply AlternatingMap.map_eq_zero_of_eq _ _ _ (by decide : (2 : Fin 3) ≠ 1)
    simp
  rw [hex, AlternatingMap.map_update_add, AlternatingMap.map_update_smul, hz, smul_zero,
    add_zero, Function.update_eq_self]
  unfold axis
  rw [AlternatingMap.map_smul_univ, standard.det_self, smul_eq_mul, mul_one]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  change (k*t^2)⁻¹ * (t * (k*t)) = 1
  rw [show t * (k*t) = k*t^2 by ring, inv_mul_cancel₀ (mul_pos k_pos (sq_pos_of_pos ht)).ne']

private theorem axis_norm (ht : 0 < t) (i : Fin 3) : ‖axis t i‖ = scale t i := by
  have hi : 0 ≤ scale t i := by
    fin_cases i
    · exact (inv_pos.mpr (mul_pos k_pos (sq_pos_of_pos ht))).le
    · exact ht.le
    · exact (mul_pos k_pos ht).le
  have hu : ‖standard i‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 i
  rw [axis, norm_smul, Real.norm_eq_abs, abs_of_nonneg hi, hu, mul_one]

theorem hex_norms (ht : 0 < t) :
    ‖hex t 0‖ = (k*t^2)⁻¹ ∧ ‖hex t 1‖ = t ∧ ‖hex t 2‖ = t ∧
    ‖hex t 2 - hex t 1‖ = t := by
  have h₂ : ‖axis t 2‖ = k*t := axis_norm ht 2
  have h₁ : ‖axis t 1‖ = t := axis_norm ht 1
  have ha : ⟪standard 2, standard 1⟫ = 0 :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.2 (by decide : (2 : Fin 3) ≠ 1)
  have ho : ⟪axis t 2, (1/2 : ℝ) • axis t 1⟫ = 0 := by
    unfold axis
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, ha]
    ring
  have hhalf : ‖(1/2 : ℝ) • axis t 1‖ = t / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), h₁]
    ring
  have hs : (k*t)^2 + (t/2)^2 = t^2 := by rw [mul_pow, k_sq]; ring
  simp only [hex, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
  refine ⟨axis_norm ht 0, h₁, ?_, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) ht.le).mp
    rw [norm_add_sq_real, ho, h₂, hhalf]
    linarith
  rw [show axis t 2 + (1/2 : ℝ) • axis t 1 - axis t 1 =
    axis t 2 - (1/2 : ℝ) • axis t 1 by module]
  apply (sq_eq_sq₀ (norm_nonneg _) ht.le).mp
  rw [norm_sub_sq_real, ho, h₂, hhalf]
  linarith

theorem short_hex (hb : 0 < b) (h : 2 / Real.sqrt 3 < b ^ 3) :
    ∃ p : Bases, ‖p.val 0‖ < b ∧ ‖p.val 1‖ < b ∧ ‖p.val 2‖ < b ∧
      ‖p.val 2 - p.val 1‖ < b := by
  have hk : k ≤ 1 := by nlinarith [k_sq]
  have hk' : 1 < k * b * b^2 := by
    have h' := (div_lt_iff₀ (by positivity : 0 < Real.sqrt 3)).mp h
    unfold k
    linarith
  obtain ⟨t, ht, htb, ht'⟩ := exists_parameter (mul_le_of_le_one_left hb.le hk) hk'
  have ht0 := zero_lt_one.trans ht
  have h₀ : (k*t^2)⁻¹ < b := by
    rw [← one_div, div_lt_iff₀ (mul_pos k_pos (sq_pos_of_pos ht0))]
    rw [← one_div, div_lt_iff₀ (sq_pos_of_pos ht0)] at ht'
    linarith
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hex_norms ht0
  exact ⟨⟨hex t, det_hex ht0⟩, h₁.trans_lt h₀, h₂.trans_lt htb, h₃.trans_lt htb,
    h₄.trans_lt htb⟩

variable {Ω : Type*} [MeasurableSpace Ω] (Λ : Ω → Lattice) [∀ ω, DiscreteTopology (Λ ω)]
    {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The extra multiplicity has positive mass strictly above the threshold. -/
theorem positive_four [TopologicalSpace Ω] [μ.IsOpenPosMeasure] (π : Bases → Ω)
    (ho : IsOpenMap π) (hp : ∀ p : Bases, ∀ i, p.val i ∈ Λ (π p))
    (hb : 0 < b) (h : 2 / Real.sqrt 3 < b ^ 3) :
    0 < μ.real {ω | 4 ≤ (planes (Λ ω) b b).ncard} := by
  let U := {p : Bases | ‖p.val 0‖ < b ∧ ‖p.val 1‖ < b ∧ ‖p.val 2‖ < b ∧
      ‖p.val 2 - p.val 1‖ < b}
  have hc (i : Fin 3) : Continuous (fun p : Bases => p.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hU : IsOpen U :=
    (isOpen_lt (hc 0).norm continuous_const).inter
      ((isOpen_lt (hc 1).norm continuous_const).inter
        ((isOpen_lt (hc 2).norm continuous_const).inter
          (isOpen_lt ((hc 2).sub (hc 1)).norm continuous_const)))
  have hn : U.Nonempty := short_hex hb h
  have hsub : π '' U ⊆ {ω | 4 ≤ (planes (Λ ω) b b).ncard} := by
    rintro _ ⟨p, ⟨h₀,h₁,h₂,h₃⟩, rfl⟩
    have hi : LinearIndependent ℝ p.val :=
      (standard.is_basis_iff_det.mpr (p.property.symm ▸ isUnit_one)).1
    have he : (Fin.cons (p.val 0) ![p.val 1,p.val 2] : Fin 3 → Space) = p.val := by
      funext i
      fin_cases i <;> rfl
    exact four_planes (he.symm ▸ hi) (hp p 1) (hp p 2) (hp p 0) h₁.le h₂.le h₀.le h₃.le
  exact ENNReal.toReal_pos
    (((ho _ hU).measure_pos μ (hn.image π)).trans_le (measure_mono hsub)).ne'
    (measure_ne_top μ _)

/-- At every radius the third minimum charges two extra planes,
and the fourth plane charges at least one more. -/
theorem gap [μ.IsComplete] (hb : 0 < b)
    (hm : ThreeNull.FrameMean μ (ThreeFrameRealization.primitive ∘ Λ) primitiveIntensity) :
    2 * μ.real {ω | triple (Λ ω) b b} + μ.real {ω | 4 ≤ (planes (Λ ω) b b).ncard} ≤
      b ^ 6 / (2 * zetaThree) - μ.real {ω | jointEvent (Λ ω) b b} := by
  let N := fun ω => (planes (Λ ω) b b).ncard
  have hN : Measurable N := ThreePlaneMeasurable.planeMeasurable Λ hm b b le_rfl
  have he : {ω | triple (Λ ω) b b} = {ω | 2 ≤ N ω} := by
    ext ω
    exact WindowThree.triple_iff
  have hj : {ω | jointEvent (Λ ω) b b} = {ω | 1 ≤ N ω} := by
    ext ω
    exact (joint_iff le_rfl).trans (Set.ncard_pos (finite_planes _ le_rfl)).symm
  have hmean := ThreePrimitiveLaw.reduced_mean Λ hm ThreeEvaluatedLaw.sector
  have hi := ThreeJointLaw.count_integrable Λ zetaThree_pos hmean hb le_rfl
  have hfour : ∀ᵐ ω ∂μ, (frames (Λ ω) b b).ncard = 4 * N ω :=
    (ThreePrimitiveLaw.ae_regular Λ hm b b).mono fun _ h => count_frames le_rfl h.1
  obtain ⟨hint, hval⟩ := ThreePlaneCount.frame_mean hi hfour
  have hav := hval.trans ((hmean b b hb le_rfl).trans (ThreeFrameIntegral.diagonal b zetaThree))
  obtain ⟨hexi, hexval⟩ := ThreePlaneCount.excess hN hint
  have hs : MeasurableSet {ω | 2 ≤ N ω} := measurableSet_le measurable_const hN
  have hu : MeasurableSet {ω | 4 ≤ N ω} := measurableSet_le measurable_const hN
  have hs' : Integrable ({ω | 2 ≤ N ω}.indicator (fun _ => (2 : ℝ))) μ :=
    (integrable_const (2 : ℝ)).indicator hs
  have hu' : Integrable ({ω | 4 ≤ N ω}.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hu
  have hle : (∫ ω, {ω | 2 ≤ N ω}.indicator (fun _ => (2 : ℝ)) ω +
      {ω | 4 ≤ N ω}.indicator (1 : Ω → ℝ) ω ∂μ) ≤ ∫ ω, ((N ω - 1 : ℕ) : ℝ) ∂μ := by
    apply integral_mono (hs'.add hu') hexi
    intro ω
    have h3 (h : 2 ≤ N ω) : 3 ≤ N ω := by
      have ht := WindowThree.triple_iff.mpr (show 2 ≤ (planes (Λ ω) b b).ncard from h)
      exact WindowRect.three_le le_rfl ((joint_iff le_rfl).mpr
        ((Set.ncard_pos (finite_planes _ le_rfl)).mp (Nat.lt_of_succ_lt h))) ht
    simp only [Pi.add_apply, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
    split_ifs <;> norm_num <;> exact_mod_cast (by omega)
  rw [integral_add hs' hu', integral_indicator_one hu, integral_indicator hs,
    setIntegral_const, smul_eq_mul, mul_comm _ (2 : ℝ), hexval, hav] at hle
  rw [he, hj]
  exact hle

/-- The proposed correction is a *strict upper bound* above the
hexagonal threshold, for every larger radius. -/
theorem strict_above [μ.IsComplete] [TopologicalSpace Ω] [μ.IsOpenPosMeasure]
    (π : Bases → Ω) (ho : IsOpenMap π) (hp : ∀ p : Bases, ∀ i, p.val i ∈ Λ (π p))
    (hb : 0 < b) (h : 2 / Real.sqrt 3 < b ^ 3)
    (hm : ThreeNull.FrameMean μ (ThreeFrameRealization.primitive ∘ Λ) primitiveIntensity) :
    μ.real {ω | jointEvent (Λ ω) b b} <
      b ^ 6 / (2 * zetaThree) - 2 * μ.real {ω | triple (Λ ω) b b} := by
  have h₄ := positive_four (μ := μ) Λ π ho hp hb h
  linarith only [h₄, gap Λ hb hm]

end

end GrossCrossings.Directional.WindowStrict
