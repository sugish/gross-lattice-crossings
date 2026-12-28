import GrossCrossings.Directional.ExcessCountHeight

/-!
# Saturation and comparison of reduced completions

A shortest companion need not complete the specified generator. Minimizing
the height in the open ball first supplies saturation. Any saturated pair
minimizes the height among *all* independent companions in the plane.
-/

namespace GrossCrossings.Directional.ExcessCount

open scoped RealInnerProductSpace
open Module

noncomputable section

variable {M : Submodule ℤ V} {u v x y : V}

theorem centered (hu : Generator M u) (hv : v ∈ shorter M u)
    (hh : ∀ z ∈ shorter M u, height u v ≤ height u z)
    {a b : ℝ} (ha : |a| ≤ 1/2) (hb : |b| ≤ 1/2)
    (hz : a • u + b • v ∈ M) : a • u + b • v = 0 := by
  have hu0 := norm_pos_iff.mpr hu.2.1
  have hs : ‖a • u + b • v‖ < ‖u‖ := by
    have he := norm_add_le (a • u) (b • v)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs] at he
    linarith only [he,hv.2.2,mul_le_mul_of_nonneg_right ha hu0.le,
      mul_le_mul_of_nonneg_right hb (norm_nonneg v)]
  by_cases h : b = 0
  · rw [h,zero_smul,add_zero] at hz hs ⊢
    by_contra hne
    exact hs.not_ge (hu.2.2 _ hz hne (Submodule.mem_span_singleton.mpr ⟨a,rfl⟩))
  have hi := independent_comb hv.2.1 a b h
  have he := hh _ ⟨hz,hi,hs⟩
  rw [height_comb hu.2.1] at he
  exfalso
  have hp := height_pos hv.2.1
  linarith only [he,hp,mul_le_mul_of_nonneg_right hb hp.le]

theorem generated (hu : Generator M u) (hv : v ∈ shorter M u)
    (hh : ∀ z ∈ shorter M u, height u v ≤ height u z)
    (hp : ∀ z ∈ M, z ∈ Submodule.span ℝ {u,v}) :
    M = Submodule.span ℤ {u,v} := by
  apply le_antisymm
  · intro z hz
    obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp (hp z hz)
    have he : (a - (round a : ℝ)) • u + (b - (round b : ℝ)) • v =
        (a • u + b • v) - ((round a : ℝ) • u + (round b : ℝ) • v) := by module
    have hm : (a - (round a : ℝ)) • u + (b - (round b : ℝ)) • v ∈ M := by
      rw [he,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul]
      exact M.sub_mem hz (M.add_mem (M.smul_mem _ hu.1) (M.smul_mem _ hv.1))
    have hz' := centered hu hv hh (abs_sub_round a) (abs_sub_round b) hm
    rw [he,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul] at hz'
    exact Submodule.mem_span_pair.mpr ⟨_,_,(sub_eq_zero.mp hz').symm⟩
  · apply Submodule.span_le.mpr
    exact Set.insert_subset hu.1 (Set.singleton_subset_iff.mpr hv.1)

/-- A saturated reduced pair with the longer vector marked. -/
structure Completion (M : Submodule ℤ V) (u v : V) : Prop where
  first : u ∈ M
  second : v ∈ M
  indep : LinearIndependent ℝ ![u,v]
  generates : M = Submodule.span ℤ {u,v}
  shorter : ‖v‖ < ‖u‖
  reduced : 2 * |⟪u,v⟫| ≤ ‖u‖ ^ 2

theorem completion_exists [DiscreteTopology M] (hu : Generator M u)
    (hs : (shorter M u).Nonempty)
    (hp : ∀ z ∈ shorter M u, ∀ w ∈ M, w ∈ Submodule.span ℝ {u,z}) :
    ∃ v, Completion M u v := by
  obtain ⟨v,hv,hh,hm⟩ := choose_companion hs
  exact ⟨v,hu.1,hv.1,hv.2.1,generated hu hv hh (hp _ hv),hv.2.2,reduced_of_choice hu hv hm⟩

theorem Completion.coords (H : Completion M u v) (hx : x ∈ M) :
    ∃ m n : ℤ, (m:ℝ) • u + (n:ℝ) • v = x := by
  rw [H.generates] at hx
  obtain ⟨m,n,he⟩ := Submodule.mem_span_pair.mp hx
  exact ⟨m,n,by rw [Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul,he]⟩

theorem Completion.minHeight (H : Completion M u v) (hx : x ∈ M)
    (hi : LinearIndependent ℝ ![u,x]) : height u v ≤ height u x := by
  obtain ⟨m,n,rfl⟩ := H.coords hx
  have hu : u ≠ 0 := H.indep.ne_zero 0
  have hn : n ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero,zero_smul,add_zero] at hi
    exact (LinearIndependent.pair_iff' hu).mp hi _ rfl
  rw [height_comb hu]
  exact le_mul_of_one_le_left (height_pos H.indep).le
    (by exact_mod_cast Int.one_le_abs hn)

theorem Completion.generator (H : Completion M u v) : Generator M u := by
  have hu : u ≠ 0 := H.indep.ne_zero 0
  refine ⟨H.first,hu,?_⟩
  intro z hz hz0 hs
  obtain ⟨m,n,rfl⟩ := H.coords hz
  have hn : (n:ℝ) = 0 := by
    by_contra h
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hs
    exact (LinearIndependent.pair_iff' hu).mp (independent_comb H.indep _ _ h) _ hc
  rw [hn,zero_smul,add_zero] at hz0 ⊢
  have hm : m ≠ 0 := by rintro rfl; simp at hz0
  rw [norm_smul,Real.norm_eq_abs]
  exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast Int.one_le_abs hm)

end

end GrossCrossings.Directional.ExcessCount
