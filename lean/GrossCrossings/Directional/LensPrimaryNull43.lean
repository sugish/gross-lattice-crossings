import GrossCrossings.Directional.LensPrimarySwap43

/-!
# Relative contraction after replacing one slot by a unit

On the space where the chosen line is trivial, its replacement entry
can be taken nowhere zero. In the fixed frame the new scalar map then
avoids north. Normalized interpolation contracts it to south without
moving any point already there, and preserves equal values. This
construction works on an arbitrary topological space.
-/

noncomputable section

namespace GrossCrossings.Directional.LensPrimaryNull43

open LensSphere31 LensNormalize39 LensProject41 LensPrimarySwap43

variable {n : ℕ}

/-- A nonzero numerator cannot project to north, even at radius zero. -/
theorem project_ne_north {w : E n} {r : ℝ} (hw : w ≠ 0) (hr : 0 ≤ r) :
    H w r 1 ≠ (0,1) := by
  intro h
  have hheight := congrArg Prod.snd h
  change (d r 1 ^ 2 - normSq (v w 1, 0)) / D w r 1 = 1 at hheight
  rw [div_eq_iff (D_pos hr (fun _ => hw) 1).ne'] at hheight
  simp only [D, normSq, v, show (1 : unitInterval).val = 1 from rfl, one_smul] at hheight
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hw)]

theorem scalar_ne_north {X : Type} {A : Set X} {ρ : X → ℝ} {U : Frame A n}
    {x : X} {u : Fin n → ℂ} (hu : u ≠ 0) (hr : 0 ≤ ρ x) :
    scalar A ρ U x u ≠ (0,1) := by
  by_cases hx : x ∈ A
  · rw [scalar_mem hx]
    norm_num
  rw [scalar_out hx]
  apply project_ne_north _ hr
  intro h
  have he : WithLp.toLp 2 u = 0 :=
    (U ⟨x,hx⟩).injective (h.trans (map_zero (U ⟨x,hx⟩)).symm)
  exact hu (congrArg WithLp.ofLp he)

private theorem south_unit : normSq ((0,-1) : E n × ℝ) = 1 := by
  simp [normSq]

def contract (u : E n × ℝ) (t : unitInterval) : E n × ℝ :=
  LensNormalize39.normalize (interp u (0,-1) t)

theorem contract_zero {u : E n × ℝ} (hu : normSq u = 1) : contract u 0 = u := by
  rw [contract, interp_zero, normalize_of_unit hu]

theorem contract_one (u : E n × ℝ) : contract u 1 = (0,-1) := by
  rw [contract, interp_one, normalize_of_unit south_unit]

theorem contract_south (t : unitInterval) :
    contract ((0,-1) : E n × ℝ) t = (0,-1) := by
  rw [contract, interp, ← add_smul, sub_add_cancel, one_smul, normalize_of_unit south_unit]

private theorem segment_ne_zero {u : E n × ℝ} {t : unitInterval}
    (hu : normSq u = 1) (h : t = 0 ∨ u ≠ (0,1)) : interp u (0,-1) t ≠ 0 := by
  rcases h with rfl | hn
  · rw [interp_zero]
    intro he
    simp [he, normSq] at hu
  · exact interp_ne_zero hu south_unit (by simpa using hn) t

theorem continuous_contract {Z : Type*} [TopologicalSpace Z] {f : Z → E n × ℝ}
    {s : Z → unitInterval} (hf : Continuous f) (hs : Continuous s)
    (hu : ∀ z, normSq (f z) = 1) (hn : ∀ z, s z = 0 ∨ f z ≠ (0,1)) :
    Continuous (fun z => contract (f z) (s z)) := by
  have h := continuous_subtype_val.comp hs
  have hi : Continuous (fun z => interp (f z) (0,-1) (s z)) :=
    ((continuous_const.sub h).smul hf).add (h.smul continuous_const)
  exact continuous_normalize hi (fun z => segment_ne_zero (hu z) (hn z))

/-- A north-avoiding sphere map has a contraction preserving the entire
original south locus and any relation on which the map is constant. -/
theorem contract_to_south {X : Type*} [TopologicalSpace X] {f : X → E n × ℝ}
    (hf : Continuous f) (hu : ∀ x, normSq (f x) = 1) (hn : ∀ x, f x ≠ (0,1)) :
    ∃ F : X × unitInterval → E n × ℝ, Continuous F ∧
      (∀ x, F (x,0) = f x) ∧ (∀ x, F (x,1) = (0,-1)) ∧
      (∀ z, normSq (F z) = 1) ∧ (∀ x, f x = (0,-1) → ∀ t, F (x,t) = (0,-1)) ∧
      ∀ x y, f y = f x → ∀ t, F (y,t) = F (x,t) := by
  refine ⟨fun z => contract (f z.1) z.2,
    continuous_contract (hf.comp continuous_fst) continuous_snd (fun z => hu z.1)
      (fun z => .inr (hn z.1)), fun x => contract_zero (hu x), fun x => contract_one _,
    fun z => normSq_normalize (segment_ne_zero (hu z.1) (.inr (hn z.1))), ?_, ?_⟩
  · intro x hx t
    exact (congrArg (fun u => contract u t) hx).trans (contract_south _)
  · intro x y he t
    exact congrArg (fun u => contract u t) he

private def firstTime (t : unitInterval) : unitInterval :=
  ⟨min (2 * t.val) 1, le_min (by linarith [t.2.1]) zero_le_one, min_le_right _ _⟩

private def secondTime (t : unitInterval) : unitInterval :=
  ⟨max 0 (2 * t.val - 1), le_max_left _ _, max_le zero_le_one (by linarith [t.2.2])⟩

private theorem continuous_firstTime : Continuous firstTime :=
  Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).min continuous_const) _

private theorem continuous_secondTime : Continuous secondTime :=
  Continuous.subtype_mk (continuous_const.max
    ((continuous_const.mul continuous_subtype_val).sub continuous_const)) _

/-- A path of sphere maps need only avoid north at its final time.
The first half follows the given path. The second half contracts its end. -/
theorem null_after {X : Type*} [TopologicalSpace X] {F : X × unitInterval → E n × ℝ}
    (hF : Continuous F) (hu : ∀ z, normSq (F z) = 1) (hn : ∀ x, F (x,1) ≠ (0,1)) :
    ∃ G : X × unitInterval → E n × ℝ, Continuous G ∧
      (∀ x, G (x,0) = F (x,0)) ∧ (∀ x, G (x,1) = (0,-1)) ∧
      (∀ z, normSq (G z) = 1) ∧ (∀ x, (∀ t, F (x,t) = (0,-1)) → ∀ t, G (x,t) = (0,-1)) ∧
      ∀ x y, (∀ t, F (y,t) = F (x,t)) → ∀ t, G (y,t) = G (x,t) := by
  let f (z : X × unitInterval) := F (z.1, firstTime z.2)
  let s (z : X × unitInterval) := secondTime z.2
  have hf : Continuous f := hF.comp (continuous_fst.prodMk (continuous_firstTime.comp continuous_snd))
  have hs : Continuous s := continuous_secondTime.comp continuous_snd
  have hv (z : X × unitInterval) : normSq (f z) = 1 := hu _
  have hc (z : X × unitInterval) : s z = 0 ∨ f z ≠ (0,1) := by
    rcases le_total (2 * z.2.val) 1 with h | h
    · exact .inl (Subtype.ext (max_eq_left (sub_nonpos.mpr h)))
    · have ht : firstTime z.2 = 1 := Subtype.ext (min_eq_right h)
      right
      unfold f
      rw [ht]
      exact hn _
  refine ⟨fun z => contract (f z) (s z), continuous_contract hf hs hv hc, ?_, ?_,
    fun z => normSq_normalize (segment_ne_zero (hv z) (hc z)), ?_, ?_⟩
  · intro x
    have h₁ : firstTime 0 = 0 := by ext; simp [firstTime]
    have h₂ : secondTime 0 = 0 := by ext; simp [secondTime]
    change contract (F (x,firstTime 0)) (secondTime 0) = F (x,0)
    rw [h₁, h₂, contract_zero (hu _)]
  · intro x
    have h₂ : secondTime 1 = 1 := by
      ext
      simp [secondTime]
      linarith
    change contract (f (x,1)) (secondTime 1) = _
    rw [h₂, contract_one]
  · intro x hx t
    exact (congrArg (fun u => contract u (secondTime t)) (hx (firstTime t))).trans
      (contract_south _)
  · intro x y he t
    exact congrArg (fun u => contract u (secondTime t)) (he (firstTime t))

variable {X : Type} [TopologicalSpace X] {i : Fin n} {a b : X → Fin n → ℂ}
  {A : Set X} {ρ : X → ℝ} {U : Frame A n}

/-- Replace slot i by a nowhere-zero entry, then contract. A unit section of
the lifted line suffices. The final clause preserves the equivalence of lifts
whenever the chosen frame cancels the coordinate characters. -/
theorem relative_null (ha : Continuous a) (hb : Continuous b)
    (h₀ : ∀ x ∈ A, a x ≠ 0) (hi : ∀ x, b x i ≠ 0)
    (hfixed : ∀ x j, j ≠ i → a x j = b x j)
    (hfin : {x | x ∈ A ∧ ∀ j, j ≠ i → a x j = 0}.Finite)
    (hr : Continuous ρ) (hp : ∀ x, 0 ≤ ρ x) (hz : ∀ x, ρ x = 0 ↔ x ∈ A)
    (hU : Continuous (fun z : ↥(Aᶜ : Set X) × E n => U z.1 z.2)) :
    ∃ G : X × unitInterval → E n × ℝ, Continuous G ∧
      (∀ x, G (x,0) = scalar A ρ U x (a x)) ∧ (∀ x, G (x,1) = (0,-1)) ∧
      (∀ z, normSq (G z) = 1) ∧ (∀ x ∈ A, ∀ t, G (x,t) = (0,-1)) ∧
      ∀ (x y : X) (χ : Fin n → ℂ), ρ y = ρ x →
        (∀ j, a y j = χ j * a x j) → (∀ j, b y j = χ j * b x j) →
        (∀ (hx : x ∉ A) (hy : y ∉ A) (u : Fin n → ℂ),
          U ⟨y,hy⟩ (WithLp.toLp 2 (fun j => χ j * u j)) = U ⟨x,hx⟩ (WithLp.toLp 2 u)) →
        ∀ t, G (y,t) = G (x,t) := by
  have h₁ (x : X) : b x ≠ 0 := fun h => hi x (congrFun h i)
  obtain ⟨c,hF,hstart,hstop,hu,hsouth,_⟩ := relative_swap ha hb h₀ (fun x _ => h₁ x)
    hfixed hfin hr hp hz hU
  have hn (x : X) : scalar A ρ U x (swap c i a b (x,1)) ≠ (0,1) := fun he =>
    scalar_ne_north (U := U) (h₁ x) (hp x) ((hstop x).symm.trans he)
  obtain ⟨G,hG,hstart',hend,hunit,hs,he⟩ := null_after hF hu hn
  refine ⟨G,hG,fun x => (hstart' x).trans (hstart x), hend, hunit,
    fun x hx => hs x fun t => (hsouth x t).mpr hx, ?_⟩
  intro x y χ hρ hax hbx hframe
  have hA : x ∈ A ↔ y ∈ A := by rw [← hz x, ← hz y, hρ]
  exact he x y (scalar_swap_invariant c i hA hρ hax hbx hframe)

/-- On the cover trivializing the selected line, its constant unit is an
admissible replacement. The remaining deck transformations act trivially
on this one coordinate and may act differently on each of the others. -/
theorem unit_slot_null (ha : Continuous a) (h₀ : ∀ x ∈ A, a x ≠ 0)
    (hfin : {x | x ∈ A ∧ ∀ j, j ≠ i → a x j = 0}.Finite)
    (hr : Continuous ρ) (hp : ∀ x, 0 ≤ ρ x) (hz : ∀ x, ρ x = 0 ↔ x ∈ A)
    (hU : Continuous (fun z : ↥(Aᶜ : Set X) × E n => U z.1 z.2)) :
    ∃ G : X × unitInterval → E n × ℝ, Continuous G ∧
      (∀ x, G (x,0) = scalar A ρ U x (a x)) ∧ (∀ x, G (x,1) = (0,-1)) ∧
      (∀ z, normSq (G z) = 1) ∧ (∀ x ∈ A, ∀ t, G (x,t) = (0,-1)) ∧
      ∀ (x y : X) (χ : Fin n → ℂ), ρ y = ρ x → χ i = 1 →
        (∀ j, a y j = χ j * a x j) →
        (∀ (hx : x ∉ A) (hy : y ∉ A) (u : Fin n → ℂ),
          U ⟨y,hy⟩ (WithLp.toLp 2 (fun j => χ j * u j)) = U ⟨x,hx⟩ (WithLp.toLp 2 u)) →
        ∀ t, G (y,t) = G (x,t) := by
  let b (x : X) := Function.update (a x) i 1
  have hb : Continuous b := by
    apply continuous_pi
    intro j
    by_cases hj : j = i
    · simp only [b, hj, Function.update_self]
      exact continuous_const
    · simp only [b, Function.update_of_ne hj]
      exact (continuous_apply j).comp ha
  have hi (x : X) : b x i ≠ 0 := by simp [b]
  have hf (x : X) (j : Fin n) (hj : j ≠ i) : a x j = b x j :=
    (Function.update_of_ne hj _ _).symm
  obtain ⟨G,hG,hs,he,hu,hA,heq⟩ := relative_null ha hb h₀ hi hf hfin hr hp hz hU
  refine ⟨G,hG,hs,he,hu,hA,?_⟩
  intro x y χ hρ hχ hy hframe
  refine heq x y χ hρ hy ?_ hframe
  intro j
  by_cases hj : j = i
  · simp [b, hj, hχ]
  · rw [← hf y j hj, ← hf x j hj, hy]

#print axioms unit_slot_null
#print axioms null_after
#print axioms relative_null

#print axioms project_ne_north
#print axioms scalar_ne_north
#print axioms contract_to_south

end GrossCrossings.Directional.LensPrimaryNull43
