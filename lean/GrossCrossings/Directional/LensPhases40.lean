import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Path
import Mathlib.Tactic.Ring

/-! # Simultaneous interpolation of nonzero complex numbers

Each pair rules out one phase on the unit circle for the first segment.
The return segment only rules out minus one. The same coefficient path
works for a countable family of pairs, in particular for any finite family.
-/

noncomputable section
namespace GrossCrossings.Directional.LensPhases40

def mix (x y : ℂ) (t : unitInterval) : ℂ :=
  ((1 - (t : ℝ) : ℝ) : ℂ) * x + ((t : ℝ) : ℂ) * y

private def forbidden (x y : ℂ) : ℂ :=
  -(x * (‖y‖ : ℂ)) / ((‖x‖ : ℂ) * y)

private theorem forced {x y γ : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hγ : ‖γ‖ = 1)
    (t : unitInterval) (h : mix x (γ * y) t = 0) : γ = forbidden x y := by
  unfold mix at h
  have ht : ((t : ℝ) : ℂ) ≠ 0 := by
    intro he
    simp [Complex.ofReal_eq_zero.mp he, hx] at h
  have hnorm := congrArg norm (eq_neg_of_add_eq_zero_left h)
  simp only [norm_mul, norm_neg, hγ, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg t.property.1, abs_of_nonneg (sub_nonneg.mpr t.property.2)] at hnorm
  have hratio : ((1 - (t : ℝ) : ℝ) : ℂ) * (‖x‖ : ℂ) =
      ((t : ℝ) : ℂ) * (‖y‖ : ℂ) := by exact_mod_cast hnorm
  apply (eq_div_iff (mul_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)) hy)).mpr
  apply mul_left_cancel₀ ht
  calc
    _ = (((t : ℝ) : ℂ) * (γ * y)) * (‖x‖ : ℂ) := by ring
    _ = -x * (((1 - (t : ℝ) : ℝ) : ℂ) * (‖x‖ : ℂ)) := by
      rw [eq_neg_of_add_eq_zero_right h]
      ring
    _ = _ := by rw [hratio]; ring

private theorem return_ne_zero {y γ : ℂ} (hy : y ≠ 0) (hγ : ‖γ‖ = 1)
    (hneg : γ ≠ -1) (t : unitInterval) : mix (γ * y) y t ≠ 0 := by
  intro h
  have he : mix y (γ * y) (unitInterval.symm t) = 0 := by
    change ((1 - (1 - (t : ℝ)) : ℝ) : ℂ) * y + ((1 - (t : ℝ) : ℝ) : ℂ) * (γ * y) = 0
    rw [sub_sub_cancel, add_comm]
    exact h
  have hden := mul_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy)) hy
  apply hneg
  rw [forced hy hy hγ _ he, forbidden, div_eq_iff hden]
  ring

variable {I : Type*} [Countable I]

/-- One intermediate phase suffices simultaneously for all indices. -/
theorem exists_phase (a b : I → ℂ) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) :
    ∃ γ : ℂ, ‖γ‖ = 1 ∧ γ ≠ -1 ∧
      (∀ i t, mix (a i) (γ * b i) t ≠ 0) ∧ (∀ i t, mix (γ * b i) (b i) t ≠ 0) := by
  let B := insert (-1 : ℂ) (Set.range (fun i => forbidden (a i) (b i)))
  have hB : B.Countable := (Set.countable_range _).insert _
  have hex : ∃ θ : ℝ, circleMap 0 1 θ ∉ B := by
    by_contra! h
    exact Set.not_countable_univ ((hB.preimage_circleMap 0 one_ne_zero).mono (fun θ _ => h θ))
  obtain ⟨θ, hθ⟩ := hex
  have hn : ‖circleMap 0 1 θ‖ = 1 := by simp [norm_circleMap_zero]
  have hneg : circleMap 0 1 θ ≠ -1 := fun h => hθ (Set.mem_insert_iff.mpr (.inl h))
  refine ⟨_, hn, hneg, ?_, fun i => return_ne_zero (hb i) hn hneg⟩
  intro i t h
  exact hθ (Set.mem_insert_iff.mpr (.inr ⟨i, (forced (ha i) (hb i) hn t h).symm⟩))

private def first (γ : ℂ) : Path ((1 : ℂ), (0 : ℂ)) (0, γ) where
  toFun t := (((1 - (t : ℝ) : ℝ) : ℂ), ((t : ℝ) : ℂ) * γ)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

private def second (γ : ℂ) : Path ((0 : ℂ), γ) (0, 1) where
  toFun t := (0, mix γ 1 t)
  continuous_toFun := by unfold mix; fun_prop
  source' := by simp [mix]
  target' := by simp [mix]

def coeffPath (γ : ℂ) : Path ((1 : ℂ), (0 : ℂ)) (0, 1) :=
  (first γ).trans (second γ)

theorem coefficients (a b : I → ℂ) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) :
    ∃ c : Path ((1 : ℂ), (0 : ℂ)) (0, 1), ∀ i t, (c t).1 * a i + (c t).2 * b i ≠ 0 := by
  obtain ⟨γ, _, _, h₁, h₂⟩ := exists_phase a b ha hb
  refine ⟨coeffPath γ, ?_⟩
  intro i t
  have hleft (s : unitInterval) :
      (first γ s).1 * a i + (first γ s).2 * b i ≠ 0 := by
    simp only [first, Path.coe_mk_mk, mul_assoc]
    exact h₁ i s
  have hright (s : unitInterval) :
      (second γ s).1 * a i + (second γ s).2 * b i ≠ 0 := by
    simp only [second, Path.coe_mk_mk, zero_mul, zero_add, mix, add_mul, mul_assoc, one_mul]
    exact h₂ i s
  rw [coeffPath, Path.trans_apply]
  split
  · exact hleft _
  · exact hright _

variable {X : Type*} [TopologicalSpace X]

/-- The same coefficients can be used over the entire base. -/
def interpolate (c : Path ((1 : ℂ), (0 : ℂ)) (0, 1)) (a b : X → ℂ)
    (z : X × unitInterval) : ℂ :=
  (c z.2).1 * a z.1 + (c z.2).2 * b z.1

theorem continuous_interpolate (c : Path ((1 : ℂ), (0 : ℂ)) (0, 1))
    {a b : X → ℂ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (interpolate c a b) :=
  ((c.continuous.fst.comp continuous_snd).mul (ha.comp continuous_fst)).add
    ((c.continuous.snd.comp continuous_snd).mul (hb.comp continuous_fst))

omit [TopologicalSpace X] in
@[simp] theorem interpolate_zero (c : Path ((1 : ℂ), (0 : ℂ)) (0, 1))
    (a b : X → ℂ) (x : X) : interpolate c a b (x,0) = a x := by simp [interpolate]

omit [TopologicalSpace X] in
@[simp] theorem interpolate_one (c : Path ((1 : ℂ), (0 : ℂ)) (0, 1))
    (a b : X → ℂ) (x : X) : interpolate c a b (x,1) = b x := by simp [interpolate]

omit [TopologicalSpace X] in
theorem interpolate_equiv (c : Path ((1 : ℂ), (0 : ℂ)) (0, 1))
    {a b : X → ℂ} {x y : X} {w : ℂ} (ha : a y = w * a x) (hb : b y = w * b x)
    (t : unitInterval) : interpolate c a b (y,t) = w * interpolate c a b (x,t) := by
  simp only [interpolate, ha, hb]
  ring

/-- Replace the last complex component while leaving all other components
unchanged. The common zero locus of the fixed components need only be finite. -/
theorem replace_component {F : Type*} [TopologicalSpace F] [Zero F]
    (u : X → F) (a b : X → ℂ) (hu : Continuous u) (ha : Continuous a) (hb : Continuous b)
    (hfin : {x | u x = 0}.Finite)
    (h₀ : ∀ x, (u x, a x) ≠ 0) (h₁ : ∀ x, (u x, b x) ≠ 0) :
    ∃ c : Path ((1 : ℂ), (0 : ℂ)) (0, 1),
      let H := fun z : X × unitInterval => (u z.1, interpolate c a b z)
      Continuous H ∧ (∀ x, H (x,0) = (u x, a x)) ∧
        (∀ x, H (x,1) = (u x, b x)) ∧ ∀ z, H z ≠ 0 := by
  let S := {x | u x = 0}
  let : Countable S := hfin.countable.to_subtype
  have han (x : S) : a x.val ≠ 0 := fun h => h₀ x.val (Prod.ext x.property h)
  have hbn (x : S) : b x.val ≠ 0 := fun h => h₁ x.val (Prod.ext x.property h)
  obtain ⟨c, hc⟩ := coefficients (fun x : S => a x.val) (fun x : S => b x.val) han hbn
  refine ⟨c, (hu.comp continuous_fst).prodMk (continuous_interpolate c ha hb),
    fun x => Prod.ext rfl (interpolate_zero c a b x),
    fun x => Prod.ext rfl (interpolate_one c a b x), ?_⟩
  intro z hz
  have he : u z.1 = 0 := congrArg Prod.fst hz
  have hv := congrArg Prod.snd hz
  exact hc ⟨z.1,he⟩ z.2 hv

/-- Coordinate form for two nowhere-zero maps which agree off one slot. -/
theorem replace_slot {J : Type*} [DecidableEq J] (i : J) (a b : X → J → ℂ)
    (ha : Continuous a) (hb : Continuous b) (h₀ : ∀ x, a x ≠ 0) (h₁ : ∀ x, b x ≠ 0)
    (hfixed : ∀ x j, j ≠ i → a x j = b x j)
    (hfin : {x | ∀ j, j ≠ i → a x j = 0}.Finite) :
    ∃ c : Path ((1 : ℂ), (0 : ℂ)) (0, 1),
      let H := fun z : X × unitInterval => Function.update (a z.1) i
        (interpolate c (fun x => a x i) (fun x => b x i) z)
      Continuous H ∧ (∀ x, H (x,0) = a x) ∧ (∀ x, H (x,1) = b x) ∧
        ∀ z, H z ≠ 0 := by
  let S := {x | ∀ j, j ≠ i → a x j = 0}
  let : Countable S := hfin.countable.to_subtype
  have han (x : S) : a x.val i ≠ 0 := by
    intro h
    apply h₀ x.val
    funext j
    by_cases hj : j = i
    · subst j; exact h
    · exact x.property j hj
  have hbn (x : S) : b x.val i ≠ 0 := by
    intro h
    apply h₁ x.val
    funext j
    by_cases hj : j = i
    · subst j; exact h
    · exact (hfixed _ _ hj).symm.trans (x.property j hj)
  obtain ⟨c, hc⟩ := coefficients (fun x : S => a x.val i) (fun x : S => b x.val i) han hbn
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · apply continuous_pi
    intro j
    by_cases hj : j = i
    · simp only [hj, Function.update_self]
      exact continuous_interpolate c ((continuous_apply i).comp ha) ((continuous_apply i).comp hb)
    · simp only [Function.update_of_ne hj]
      exact ((continuous_apply j).comp ha).comp continuous_fst
  · intro x
    simp only [interpolate_zero, Function.update_eq_self]
  · intro x
    funext j
    by_cases hj : j = i
    · simp only [hj, Function.update_self, interpolate_one]
    · simp only [Function.update_of_ne hj, hfixed x j hj]
  · intro z hz
    have hz' : z.1 ∈ S := by
      intro j hj
      have h := congrFun hz j
      simp only [Function.update_of_ne hj] at h
      exact h
    have h := congrFun hz i
    simp only [Function.update_self] at h
    exact hc ⟨z.1,hz'⟩ z.2 h

#print axioms exists_phase
#print axioms coefficients
#print axioms replace_component
#print axioms replace_slot

end GrossCrossings.Directional.LensPhases40
