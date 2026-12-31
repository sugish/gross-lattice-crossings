import GrossCrossings.Directional.LensPhases40
import GrossCrossings.Directional.LensProject41
import GrossCrossings.Directional.LensFramePaste42

/-!
# Changing one entry while fixing the lower skeleton

Use the common phase on the exceptional points of A. The same two
coefficient paths apply on the entire base, where zeros are allowed
away from A. Each coordinate may carry its own complex character.

A fixed unitary frame on the complement of A transports the result
to the scalar sphere. The radius vanishes precisely on A. Homogeneous
stereographic coordinates give continuity even when the frame has no
limit at the boundary.
-/

noncomputable section

namespace GrossCrossings.Directional.LensPrimarySwap43

open LensPhases40 LensSphere31 LensNormalize39 LensProject41

abbrev Coeff := Path ((1 : ℂ), (0 : ℂ)) (0, 1)

variable {X : Type} {n : ℕ}

/-- Only coordinate i moves, with coefficients independent of x. -/
def swap (c : Coeff) (i : Fin n) (a b : X → Fin n → ℂ) (z : X × unitInterval) :
    Fin n → ℂ :=
  Function.update (a z.1) i (interpolate c (fun x => a x i) (fun x => b x i) z)

theorem swap_other (c : Coeff) (i : Fin n) (a b : X → Fin n → ℂ) (z : X × unitInterval)
    {j : Fin n} (hj : j ≠ i) : swap c i a b z j = a z.1 j :=
  Function.update_of_ne hj _ _

theorem swap_zero (c : Coeff) (i : Fin n) (a b : X → Fin n → ℂ) (x : X) :
    swap c i a b (x,0) = a x := by
  simp [swap]

theorem swap_one (c : Coeff) {i : Fin n} {a b : X → Fin n → ℂ}
    (hfixed : ∀ x j, j ≠ i → a x j = b x j) (x : X) : swap c i a b (x,1) = b x := by
  funext j
  by_cases hj : j = i
  · simp [swap, hj]
  · exact (swap_other c i a b (x,1) hj).trans (hfixed x j hj)

/-- The slotwise transformation law covers both line characters of a mixed list. -/
theorem swap_equiv (c : Coeff) (i : Fin n) {a b : X → Fin n → ℂ} {x y : X}
    {χ : Fin n → ℂ} (ha : ∀ j, a y j = χ j * a x j) (hb : ∀ j, b y j = χ j * b x j)
    (t : unitInterval) (j : Fin n) :
    swap c i a b (y,t) j = χ j * swap c i a b (x,t) j := by
  by_cases hj : j = i
  · subst j
    simp only [swap, Function.update_self]
    exact interpolate_equiv c (ha i) (hb i) t
  · rw [swap_other c i a b _ hj, swap_other c i a b _ hj]
    exact ha j

variable [TopologicalSpace X] {i : Fin n} {a b : X → Fin n → ℂ} {A : Set X}

theorem continuous_swap (c : Coeff) (i : Fin n) (ha : Continuous a) (hb : Continuous b) :
    Continuous (swap c i a b) := by
  apply continuous_pi
  intro j
  by_cases hj : j = i
  · simp only [hj, swap, Function.update_self]
    exact continuous_interpolate c ((continuous_apply i).comp ha) ((continuous_apply i).comp hb)
  · simp only [swap_other c i a b _ hj]
    exact ((continuous_apply j).comp ha).comp continuous_fst

/-- The common zero set of the unchanged entries need only be finite on A. -/
theorem exists_swap (ha : Continuous a) (hb : Continuous b)
    (h₀ : ∀ x ∈ A, a x ≠ 0) (h₁ : ∀ x ∈ A, b x ≠ 0)
    (hfixed : ∀ x j, j ≠ i → a x j = b x j)
    (hfin : {x | x ∈ A ∧ ∀ j, j ≠ i → a x j = 0}.Finite) :
    ∃ c : Coeff, Continuous (swap c i a b) ∧
      (∀ x, swap c i a b (x,0) = a x) ∧ (∀ x, swap c i a b (x,1) = b x) ∧
      ∀ x ∈ A, ∀ t, swap c i a b (x,t) ≠ 0 := by
  have hf : {x : A | ∀ j, j ≠ i → a x.val j = 0}.Finite := by
    refine (hfin.preimage (f := (Subtype.val : A → X)) Subtype.val_injective.injOn).subset ?_
    exact fun x hx => ⟨x.property, hx⟩
  obtain ⟨c, _, _, _, h⟩ := replace_slot i (fun x : A => a x.val) (fun x : A => b x.val)
    (ha.comp continuous_subtype_val) (hb.comp continuous_subtype_val)
    (fun x => h₀ x.val x.property) (fun x => h₁ x.val x.property)
    (fun x => hfixed x.val) hf
  exact ⟨c, continuous_swap c i ha hb, swap_zero c i a b, swap_one c hfixed,
    fun x hx t => h (⟨x,hx⟩,t)⟩

/-- A frame acts on homogeneous stereographic coordinates by its horizontal action. -/
theorem project_frame (T : E n ≃ₗᵢ[ℂ] E n) (u : E n) (r : ℝ) :
    H (T u) r 1 = (T (H u r 1).1, (H u r 1).2) := by
  simp only [H, D, normSq, v, show (1 : unitInterval).val = 1 from rfl, one_smul, T.norm_map]
  exact Prod.ext ((T.restrictScalars ℝ).map_smul _ _).symm rfl

/-- A single unitary trivialization off the prescribed lower skeleton. -/
abbrev Frame (A : Set X) (n : ℕ) := ↥(Aᶜ : Set X) → E n ≃ₗᵢ[ℂ] E n

/-- Sphere coordinates for the framed vector divided by the radius.
At radius zero the value is infinity, represented by the south pole. -/
def scalar (A : Set X) (ρ : X → ℝ) (U : Frame A n) (x : X) (u : Fin n → ℂ) : E n × ℝ := by
  classical
  exact if h : x ∈ A then (0,-1) else H (U ⟨x,h⟩ (WithLp.toLp 2 u)) (ρ x) 1

variable {ρ : X → ℝ} {U : Frame A n}

section Pointwise

omit [TopologicalSpace X]

theorem scalar_mem {x : X} (hx : x ∈ A) (u : Fin n → ℂ) : scalar A ρ U x u = (0,-1) := by
  simp [scalar, hx]

theorem scalar_out {x : X} (hx : x ∉ A) (u : Fin n → ℂ) :
    scalar A ρ U x u = H (U ⟨x,hx⟩ (WithLp.toLp 2 u)) (ρ x) 1 := by
  simp [scalar, hx]

theorem scalar_unit (hp : ∀ x, 0 ≤ ρ x) (hz : ∀ x, ρ x = 0 ↔ x ∈ A)
    (x : X) (u : Fin n → ℂ) : normSq (scalar A ρ U x u) = 1 := by
  by_cases hx : x ∈ A
  · rw [scalar_mem hx]
    simp [normSq]
  · rw [scalar_out hx]
    exact normSq_H (hp x) (fun h => False.elim (hx ((hz x).mp h))) 1

theorem scalar_south_iff (hp : ∀ x, 0 ≤ ρ x) (hz : ∀ x, ρ x = 0 ↔ x ∈ A)
    (x : X) (u : Fin n → ℂ) : scalar A ρ U x u = (0,-1) ↔ x ∈ A := by
  refine ⟨fun he => ?_, fun hx => scalar_mem hx u⟩
  by_contra hx
  rw [scalar_out hx] at he
  exact hx ((hz x).mp ((H_south_iff (hp x) (fun h => False.elim (hx ((hz x).mp h))) 1).mp he).2)

/-- If the frame cancels the coordinate characters, the whole scalar path descends. -/
theorem scalar_swap_invariant (c : Coeff) (i : Fin n) {x y : X} {χ : Fin n → ℂ}
    (hA : x ∈ A ↔ y ∈ A) (hr : ρ y = ρ x)
    (ha : ∀ j, a y j = χ j * a x j) (hb : ∀ j, b y j = χ j * b x j)
    (hU : ∀ (hx : x ∉ A) (hy : y ∉ A) (u : Fin n → ℂ),
      U ⟨y,hy⟩ (WithLp.toLp 2 (fun j => χ j * u j)) = U ⟨x,hx⟩ (WithLp.toLp 2 u))
    (t : unitInterval) :
    scalar A ρ U y (swap c i a b (y,t)) = scalar A ρ U x (swap c i a b (x,t)) := by
  by_cases hx : x ∈ A
  · rw [scalar_mem (hA.mp hx), scalar_mem hx]
  have hy := mt hA.mpr hx
  rw [scalar_out hy, scalar_out hx, hr, funext (swap_equiv c i ha hb t), hU hx hy]

end Pointwise

/-- The parameter space Z may contain both the point and homotopy time.
The frame is evaluated only at the base point. -/
theorem continuous_scalar {Z : Type} [TopologicalSpace Z] {f : Z → X} {g : Z → Fin n → ℂ}
    (hr : Continuous ρ) (hp : ∀ x, 0 ≤ ρ x) (hz : ∀ x, ρ x = 0 ↔ x ∈ A)
    (hU : Continuous (fun z : ↥(Aᶜ : Set X) × E n => U z.1 z.2))
    (hf : Continuous f) (hg : Continuous g) (hn : ∀ z, f z ∈ A → g z ≠ 0) :
    Continuous (fun z => scalar A ρ U (f z) (g z)) := by
  let B : Set Z := f ⁻¹' A
  let lift : ↥(Bᶜ : Set Z) → ↥(Aᶜ : Set X) := fun z => ⟨f z.val,z.property⟩
  let T : ↥(Bᶜ : Set Z) → E n → E n := fun z v => U (lift z) v
  let P (z : Z) : E n × ℝ := H (WithLp.toLp 2 (g z)) (ρ (f z)) 1
  have hc : IsClosed A := by
    rw [show A = {x | ρ x = 0} from Set.ext fun x => (hz x).symm]
    exact isClosed_eq hr continuous_const
  have hL : Continuous lift := (hf.comp continuous_subtype_val).subtype_mk _
  have hT : Continuous (Function.uncurry T) :=
    hU.comp ((hL.comp continuous_fst).prodMk continuous_snd)
  have hne (z : Z) (he : ρ (f z) = 0) : WithLp.toLp 2 (g z) ≠ 0 := by
    intro h
    exact hn z ((hz _).mp he) (congrArg WithLp.ofLp h)
  have hP : Continuous P :=
    continuous_H ((PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ)).comp hg) (hr.comp hf)
      continuous_const (fun z => hp (f z)) hne
  have hB : ∀ z ∈ B, P z = (0,-1) := by
    intro z h
    have he := (hz (f z)).mpr h
    unfold P
    rw [he]
    exact H_one (hne z he)
  refine (LensFramePaste42.continuous_paste P T hB (fun z v => (U (lift z)).norm_map v)
    (hc.preimage hf) hP hT).congr ?_
  intro z
  by_cases h : f z ∈ A
  · rw [LensFramePaste42.paste_of_mem P T (show z ∈ B from h), scalar_mem h]
  · rw [LensFramePaste42.paste_of_notMem P T (show z ∉ B from h), scalar_out h,
      project_frame]

/-- A one-slot replacement in a fixed frame yields an explicit homotopy
through sphere maps relative to A, with the same south locus at all times. -/
theorem relative_swap (ha : Continuous a) (hb : Continuous b)
    (h₀ : ∀ x ∈ A, a x ≠ 0) (h₁ : ∀ x ∈ A, b x ≠ 0)
    (hfixed : ∀ x j, j ≠ i → a x j = b x j)
    (hfin : {x | x ∈ A ∧ ∀ j, j ≠ i → a x j = 0}.Finite)
    (hr : Continuous ρ) (hp : ∀ x, 0 ≤ ρ x) (hz : ∀ x, ρ x = 0 ↔ x ∈ A)
    (hU : Continuous (fun z : ↥(Aᶜ : Set X) × E n => U z.1 z.2)) :
    ∃ c : Coeff,
      let F := fun z : X × unitInterval => scalar A ρ U z.1 (swap c i a b z)
      Continuous F ∧ (∀ x, F (x,0) = scalar A ρ U x (a x)) ∧
      (∀ x, F (x,1) = scalar A ρ U x (b x)) ∧ (∀ z, normSq (F z) = 1) ∧
      (∀ x t, F (x,t) = (0,-1) ↔ x ∈ A) ∧
      ∀ x ∈ A, ∀ t, swap c i a b (x,t) ≠ 0 := by
  obtain ⟨c,hc,hs,he,hn⟩ := exists_swap ha hb h₀ h₁ hfixed hfin
  refine ⟨c, continuous_scalar hr hp hz hU continuous_fst hc (fun z hx => hn z.1 hx z.2),
    ?_, ?_, fun z => scalar_unit hp hz z.1 _, fun x _ => scalar_south_iff hp hz x _, hn⟩
  · intro x
    exact congrArg (scalar A ρ U x) (hs x)
  · intro x
    exact congrArg (scalar A ρ U x) (he x)

#print axioms continuous_scalar
#print axioms relative_swap
#print axioms scalar_swap_invariant

#print axioms exists_swap
#print axioms swap_equiv
#print axioms project_frame

end GrossCrossings.Directional.LensPrimarySwap43
