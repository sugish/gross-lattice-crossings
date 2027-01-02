import GrossCrossings.Directional.LensPrimary46Lists

/-! # Unitary coordinates on the two top layers of the product skeleton

Replace the labels of the opposite join by the total mass in each slot.
This keeps the support size and makes its action trivial. The two-rank
difference map then gives a scalar phase for the retained join. Using
this construction in both orders gives the diagonal mixed frame.
-/

noncomputable section

namespace GrossCrossings.Directional.LensPrimary46

open LensSphere31 LensProductDomain43 LensJoinDim41 LensJoinAction41
open LensPrimarySwap43 LensMixed44 LensFactor45

namespace Phase

open LensThreshold37

variable {p N n : ℕ} [Fintype (C p)]

/-- Keep all the labels on the first side and only the masses on the other. -/
abbrev Strip (p N n : ℕ) [Fintype (C p)] :=
  {z : J p N × (Fin N → ℝ) //
    2*n+1 ≤ (support (arr z.1)).card + (support z.2).card ∧
      (support (arr z.1)).card + (support z.2).card < 2*n+3}

abbrev Index (p N : ℕ) := (Fin N × C p) ⊕ Fin N

def data (z : Strip p N n) : Index p N → ℝ := Sum.elim (arr z.val.1) z.val.2

def rotate (g : C p) (z : Strip p N n) : Strip p N n :=
  ⟨(act g z.val.1, z.val.2),by
    change 2*n+1 ≤ (support (arr (act g z.val.1))).card + (support z.val.2).card ∧
      (support (arr (act g z.val.1))).card + (support z.val.2).card < 2*n+3
    rw [eqv, support_equiv, Finset.card_map]
    exact z.property⟩

def shifts (p N : ℕ) : (C p × C p) →* Equiv.Perm (Index p N) where
  toFun g := Equiv.sumCongr (perm p N (g.1⁻¹ * g.2)) (Equiv.refl (Fin N))
  map_one' := by
    ext i
    cases i <;> simp
  map_mul' := by
    intro g h
    have he : (g*h).1⁻¹ * (g*h).2 = (g.1⁻¹ * g.2) * (h.1⁻¹ * h.2) := by
      simp only [Prod.fst_mul, Prod.snd_mul, mul_inv_rev]
      ac_rfl
    rw [he, map_mul]
    ext i
    cases i <;> simp

theorem unit_norm (z : S 1) : ‖z.val 0‖ = 1 := by
  have he : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
  have hq : ‖z.val‖^2 = (1:ℝ)^2 := congrArg (fun u : ℝ => u^2) he
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one] at hq
  exact hq

/-- A unit phase on the strip which transforms by the retained character. -/
theorem exists_phase [NeZero p] :
    ∃ f : Strip p N n → ℂ, Continuous f ∧ (∀ z, ‖f z‖ = 1) ∧
      ∀ (g : C p) z, f (rotate g z) = (g.val : ℂ) * f z := by
  classical
  have hc : Continuous (data (p := p) (N := N) (n := n)) := by
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact (continuous_apply i).comp (continuous_arr.comp continuous_subtype_val.fst)
    | inr i => exact (continuous_apply i).comp continuous_subtype_val.snd
  have eq (a b : C p) (z : Strip p N n) :
      data (rotate (a⁻¹*b) z) = data z ∘ (shifts p N (a,b)).symm := by
    funext i
    cases i <;> rfl
  have hb (z : Strip p N n) : 2*n+1 ≤ (support (data z)).card ∧
      (support (data z)).card < 2*n+1+2*1 := by
    rw [data, card_support_sum]
    exact z.property
  have hfix (a b : C p) (z : Strip p N n)
      (he : (support (data z)).map (shifts p N (a,b)).toEmbedding = support (data z)) :
      a = b := by
    have hs : support (data (rotate (a⁻¹*b) z)) = support (data z) := by
      rw [eq, support_equiv, he]
    apply inv_mul_eq_one.mp
    apply LensJoinBand41.support_free _ z.val.1
    rw [← support_equiv, ← eqv]
    ext i
    have hm : Sum.inl i ∈ support (data (rotate (a⁻¹*b) z)) ↔
        Sum.inl i ∈ support (data z) := by rw [hs]
    simp only [mem_support] at hm ⊢
    exact hm
  obtain ⟨F,hF,he⟩ := LensFlag37.difference (r := 2*n+1) (m := 1)
    (fun a b => rotate (a⁻¹*b)) (shifts p N) data hc eq
    (fun z => Finset.card_pos.mp (lt_of_lt_of_le (by omega) (hb z).1)) hb hfix
  refine ⟨fun z => (F z).val 0,
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℂ) 0).comp (continuous_subtype_val.comp hF),
    fun z => unit_norm (F z), ?_⟩
  intro g z
  have ht := he 1 g z
  rw [inv_one, one_mul] at ht
  exact congrArg (fun s : S 1 => s.val 0) ht

abbrev Top (p N n : ℕ) [Fintype (C p)] :=
  ↥((lower p N (2*n) (2*n-2))ᶜ : Set (B p N (2*n)))

theorem continuous_mass : Continuous (mass (p := p) (N := N)) := by
  apply continuous_pi
  intro i
  exact continuous_finsetSum _ fun g _ =>
    (continuous_apply g).comp ((continuous_apply i).comp continuous_subtype_val)

theorem count (z : Top p N n) :
    2*n+1 ≤ (active z.val.val.1.val).card + (active z.val.val.2.val).card ∧
      (active z.val.val.1.val).card + (active z.val.val.2.val).card < 2*n+3 := by
  have hlo : ¬ (dim z.val.val.1.val + dim z.val.val.2.val ≤ 2*n-2) := z.property
  have hhi := z.val.property
  rw [← dim_add_one z.val.val.1.property, ← dim_add_one z.val.val.2.property]
  omega

def first (z : Top p N n) : Strip p N n :=
  ⟨(z.val.val.1, mass z.val.val.2),by
    change 2*n+1 ≤ (support (arr z.val.val.1)).card + (active z.val.val.2.val).card ∧
      (support (arr z.val.val.1)).card + (active z.val.val.2.val).card < 2*n+3
    rw [LensJoinBand41.card_support]
    exact count z⟩

def second (z : Top p N n) : Strip p N n :=
  ⟨(z.val.val.2, mass z.val.val.1),by
    change 2*n+1 ≤ (support (arr z.val.val.2)).card + (active z.val.val.1.val).card ∧
      (support (arr z.val.val.2)).card + (active z.val.val.1.val).card < 2*n+3
    rw [LensJoinBand41.card_support, add_comm (active z.val.val.2.val).card]
    exact count z⟩

theorem continuous_first : Continuous (first (p := p) (N := N) (n := n)) := by
  have h : Continuous (fun z : Top p N n => z.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact (h.fst.prodMk (continuous_mass.comp h.snd)).subtype_mk _

theorem continuous_second : Continuous (second (p := p) (N := N) (n := n)) := by
  have h : Continuous (fun z : Top p N n => z.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact (h.snd.prodMk (continuous_mass.comp h.fst)).subtype_mk _

theorem first_left (g : C p) (x y : Top p N n) (hy : y.val = g • x.val) :
    first y = rotate g (first x) := by
  apply Subtype.ext
  change (y.val.val.1,mass y.val.val.2) = (act g x.val.val.1,mass x.val.val.2)
  rw [hy]
  rfl

theorem first_right (g : C p) (x y : Top p N n) (hy : y.val = right g x.val) :
    first y = first x := by
  apply Subtype.ext
  change (y.val.val.1,mass y.val.val.2) = (x.val.val.1,mass x.val.val.2)
  rw [hy]
  exact Prod.ext rfl (funext (mass_act g _))

theorem second_left (g : C p) (x y : Top p N n) (hy : y.val = g • x.val) :
    second y = second x := by
  apply Subtype.ext
  change (y.val.val.2,mass y.val.val.1) = (x.val.val.2,mass x.val.val.1)
  rw [hy]
  exact Prod.ext rfl (funext (mass_act g _))

theorem second_right (g : C p) (x y : Top p N n) (hy : y.val = right g x.val) :
    second y = rotate g (second x) := by
  apply Subtype.ext
  change (y.val.val.2,mass y.val.val.1) = (act g x.val.val.2,mass x.val.val.1)
  rw [hy]
  rfl

/-- The diagonal isometry with a unit scalar in every slot. -/
def diag (u : Fin n → ℂ) (hu : ∀ i, ‖u i‖ = 1) : E n ≃ₗᵢ[ℂ] E n where
  toLinearEquiv := {
    toFun := fun v => WithLp.toLp 2 (fun i => u i * v i)
    invFun := fun v => WithLp.toLp 2 (fun i => (u i)⁻¹ * v i)
    left_inv := by
      intro v
      apply PiLp.ext
      intro i
      exact inv_mul_cancel_left₀ (norm_ne_zero_iff.mp ((hu i).trans_ne one_ne_zero)) (v i)
    right_inv := by
      intro v
      apply PiLp.ext
      intro i
      exact mul_inv_cancel_left₀ (norm_ne_zero_iff.mp ((hu i).trans_ne one_ne_zero)) (v i)
    map_add' := by
      intro v w
      apply PiLp.ext
      intro i
      exact mul_add (u i) (v i) (w i)
    map_smul' := by
      intro a v
      apply PiLp.ext
      intro i
      exact mul_left_comm (u i) a (v i) }
  norm_map' := by
    intro v
    change ‖(WithLp.toLp 2 (fun i => u i * v i) : E n)‖ = _
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp only [norm_mul, hu, one_mul]

theorem continuous_diag {X : Type} [TopologicalSpace X] (u : X → Fin n → ℂ)
    (hu : ∀ x i, ‖u x i‖ = 1) (hc : ∀ i, Continuous fun x => u x i) :
    Continuous (fun z : X × E n => diag (u z.1) (hu z.1) z.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ)).comp
  apply continuous_pi
  intro i
  exact ((hc i).comp continuous_fst).mul
    ((PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) i).comp continuous_snd)

end Phase

open Phase

/-- A single unitary frame for any ordered choice of left and right slots.
The two-rank construction actually works for any nonzero order p. -/
theorem phases (p N n : ℕ) [Fintype (C p)] [NeZero p]
    (_hp : p.Prime) (_ho : Odd p) (_hn : 0 < n) (A : Finset (Fin n)) :
    ∃ U : Frame (lower p N (2*n) (2*n-2)) n,
      Continuous (fun z : ↥((lower p N (2*n) (2*n-2))ᶜ : Set (B p N (2*n))) × E n =>
        U z.1 z.2) ∧
      (∀ g : C p, Cancels U (fun x => g • x)
        (fun i => if i ∈ A then ((χ true g).val : ℂ) else 1)) ∧
      (∀ g : C p, Cancels U (right g)
        (fun i => if i ∈ A then 1 else ((χ false g).val : ℂ))) := by
  obtain ⟨f,hf,hunit,he⟩ := Phase.exists_phase (p := p) (N := N) (n := n)
  let u (z : Phase.Top p N n) (i : Fin n) : ℂ :=
    if i ∈ A then f (Phase.first z) else (f (Phase.second z))⁻¹
  have hu (z : Phase.Top p N n) (i : Fin n) : ‖u z i‖ = 1 := by
    by_cases hi : i ∈ A <;> simp [u, hi, hunit]
  have hc (i : Fin n) : Continuous (fun z => u z i) := by
    by_cases hi : i ∈ A
    · simp only [u, if_pos hi]
      exact hf.comp continuous_first
    · simp only [u, if_neg hi]
      exact (hf.comp continuous_second).inv₀ (fun z =>
        norm_ne_zero_iff.mp ((hunit _).trans_ne one_ne_zero))
  refine ⟨(fun z => diag (u z) (hu z)), continuous_diag u hu hc, ?_, ?_⟩
  · intro g x hx hy v
    apply PiLp.ext
    intro i
    change u ⟨g • x,hy⟩ i * ((if i ∈ A then ((χ true g).val : ℂ) else 1) * v i) =
      u ⟨x,hx⟩ i * v i
    by_cases hi : i ∈ A
    · simp only [u, if_pos hi]
      rw [first_left g ⟨x,hx⟩ ⟨g • x,hy⟩ rfl, he]
      have hh : (g.val : ℂ) * ((χ true g).val : ℂ) = 1 := by
        change ((g*g⁻¹).val : ℂ) = 1
        rw [mul_inv_cancel]
        rfl
      rw [mul_mul_mul_comm, hh, one_mul]
    · simp only [u, if_neg hi, one_mul]
      rw [second_left g ⟨x,hx⟩ ⟨g • x,hy⟩ rfl]
  · intro g x hx hy v
    apply PiLp.ext
    intro i
    change u ⟨right g x,hy⟩ i * ((if i ∈ A then 1 else ((χ false g).val : ℂ)) * v i) =
      u ⟨x,hx⟩ i * v i
    by_cases hi : i ∈ A
    · simp only [u, if_pos hi, one_mul]
      rw [first_right g ⟨x,hx⟩ ⟨right g x,hy⟩ rfl]
    · simp only [u, if_neg hi]
      rw [second_right g ⟨x,hx⟩ ⟨right g x,hy⟩ rfl, he]
      change ((g.val : ℂ) * _)⁻¹ * ((g.val : ℂ) * _) = _
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ g.val.ne_zero]

#print axioms phases

end GrossCrossings.Directional.LensPrimary46
