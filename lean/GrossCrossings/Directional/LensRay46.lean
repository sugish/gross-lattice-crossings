import GrossCrossings.Directional.LensLocalCompare45

/-! # Local comparison with arbitrary positive radial factors

The time change is only used to check nonvanishing at a single point.
The globally defined homotopy always uses the original path of coefficients.
-/

noncomputable section
namespace GrossCrossings.Directional.LensRay46

open LensSphere31 LensBased44 LensProductDomain43 LensPhases40 Filter Topology

/-- Changing the magnitude of one summand does not create a new direction
of coefficients, up to multiplication by a common nonzero scalar. -/
def RayClosed (c : Path ((1 : ℂ), (0 : ℂ)) (0,1)) : Prop :=
  ∀ (t : unitInterval) (r : ℝ), 0 < r →
    ∃ (s : unitInterval) (a : ℂ), a ≠ 0 ∧
      (c t).1 * (r : ℂ) = a * (c s).1 ∧ (c t).2 = a * (c s).2

private theorem adjust (t : unitInterval) (r : ℝ) (hr : 0 < r) :
    ∃ (s : unitInterval) (a : ℂ), a ≠ 0 ∧
      (1 - (t : ℝ) : ℂ) * (r : ℂ) = a * (1 - (s : ℝ) : ℂ) ∧
      ((t : ℝ) : ℂ) = a * ((s : ℝ) : ℂ) := by
  let d := (1 - (t : ℝ)) * r + (t : ℝ)
  have hle : (t : ℝ) ≤ d :=
    le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr t.property.2) hr.le)
  have hd : 0 < d := by
    rcases t.property.1.eq_or_lt with hz | ht
    · unfold d
      simpa [← hz] using hr
    · exact lt_of_lt_of_le ht hle
  let s : unitInterval := ⟨(t : ℝ) / d, div_nonneg t.property.1 hd.le, (div_le_one hd).mpr hle⟩
  have hs : (t : ℝ) = d * (s : ℝ) := (mul_div_cancel₀ _ hd.ne').symm
  have hd' : (1 - (t : ℝ)) * r = d * (1 - (s : ℝ)) := by
    rw [mul_sub, mul_one, ← hs]
    exact (add_sub_cancel_right _ _).symm
  exact ⟨s, d, Complex.ofReal_ne_zero.mpr hd.ne', by exact_mod_cast hd', by exact_mod_cast hs⟩


private theorem first_on_path {x y z : ℂ × ℂ} (a : Path x y) (b : Path y z)
    (s : unitInterval) : ∃ t : unitInterval, (a.trans b) t = a s := by
  let t : unitInterval := ⟨(s : ℝ) / 2, by constructor <;> linarith [s.property.1, s.property.2]⟩
  have ht : (t : ℝ) ≤ 1/2 := by change (s : ℝ)/2 ≤ 1/2; linarith [s.property.2]
  refine ⟨t, ?_⟩
  rw [Path.trans_apply, dif_pos ht]
  apply congrArg a
  apply Subtype.ext
  change 2 * ((s : ℝ)/2) = (s : ℝ)
  ring

private theorem segments (γ : ℂ) (t : unitInterval) :
    (∃ s : unitInterval, coeffPath γ t =
      (((1 - (s : ℝ) : ℝ) : ℂ), ((s : ℝ) : ℂ) * γ)) ∨
    ∃ s : unitInterval, coeffPath γ t = (0,mix γ 1 s) := by
  rw [coeffPath, Path.trans_apply]
  split
  · exact Or.inl ⟨⟨2 * (t : ℝ), by constructor <;> linarith [t.property.1]⟩, rfl⟩
  · exact Or.inr ⟨⟨2 * (t : ℝ)-1, by constructor <;> linarith [t.property.2]⟩, rfl⟩

private theorem on_first (γ : ℂ) (s : unitInterval) :
    ∃ t : unitInterval, coeffPath γ t =
      (((1 - (s : ℝ) : ℝ) : ℂ), ((s : ℝ) : ℂ) * γ) := by
  unfold coeffPath
  exact first_on_path _ _ s

theorem closed_path (γ : ℂ) : RayClosed (coeffPath γ) := by
  intro t r hr
  rcases segments γ t with ⟨s, hs⟩ | ⟨s, hs⟩
  · obtain ⟨u,a,ha,h₁,h₂⟩ := adjust s r hr
    obtain ⟨v,hv⟩ := on_first γ u
    refine ⟨v, a, ha, ?_⟩
    rw [hs, hv]
    exact ⟨by simpa only [Complex.ofReal_sub,Complex.ofReal_one] using h₁,
      by simp only [h₂, mul_assoc]⟩
  · exact ⟨t, 1, one_ne_zero, by rw [hs]; simp⟩

private theorem scalar {I : Type} [Countable I] (a : I → ℂ) (ha : ∀ i, a i ≠ 0) :
    ∃ c : Path ((1 : ℂ), (0 : ℂ)) (0,1),
      RayClosed c ∧ ∀ i t, (c t).1 * a i + (c t).2 * 1 ≠ 0 := by
  obtain ⟨γ, _, _, h₁, h₂⟩ := exists_phase a (fun _ => 1) ha (fun _ => one_ne_zero)
  refine ⟨_, closed_path γ, ?_⟩
  intro i t
  rcases segments γ t with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [hs]
    simpa only [mix, mul_one] using h₁ i s
  · rw [hs]
    simpa only [zero_mul, zero_add, mul_one] using h₂ i s

theorem pencil {ι : Type} [Countable ι] {n : ℕ} (M : ι → E n ≃ₗ[ℂ] E n) :
    ∃ c : Path ((1 : ℂ), (0 : ℂ)) (0, 1), RayClosed c ∧ ∀ i t (v : E n), v ≠ 0 →
      (c t).1 • M i v + (c t).2 • v ≠ 0 := by
  let f : ι → Module.End ℂ (E n) := fun i => (M i).toLinearMap
  let S := insert (1 : ℂ) (⋃ i, {μ : ℂ | (f i).HasEigenvalue μ})
  have hS : S.Countable :=
    (Set.countable_iUnion fun i => (f i).finite_hasEigenvalue.countable).insert _
  let _ : Countable S := hS.to_subtype
  have hn (x : S) : x.val ≠ 0 := by
    intro he
    have hx : (0 : ℂ) ∈ S := he ▸ x.property
    rcases Set.mem_insert_iff.mp hx with h | h
    · exact zero_ne_one h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    change (f i).HasEigenvalue 0 at hi
    obtain ⟨v, hv⟩ := hi.exists_hasEigenvector
    apply hv.2
    apply (M i).injective
    rw [map_zero]
    exact hv.apply_eq_smul.trans (zero_smul ℂ v)
  obtain ⟨c, hray, hc⟩ := scalar (fun x : S => x.val) hn
  refine ⟨c, hray, ?_⟩
  intro i t v hv h
  by_cases h₁ : (c t).1 = 0
  · rw [h₁, zero_smul, zero_add] at h
    have h₂ := (smul_eq_zero.mp h).resolve_right hv
    apply hc ⟨1, Set.mem_insert _ _⟩ t
    simp only [h₁, h₂, zero_mul, zero_add]
  let μ := (c t).1⁻¹ * -(c t).2
  have he : M i v = μ • v := by
    unfold μ
    rw [mul_smul, neg_smul, ← eq_neg_of_add_eq_zero_left h, inv_smul_smul₀ h₁]
  have hm : (f i).HasEigenvalue μ :=
    Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      ⟨Module.End.mem_eigenspace_iff.mpr he, hv⟩
  apply hc ⟨μ, Set.mem_insert_iff.mpr (.inr (Set.mem_iUnion.mpr ⟨i, hm⟩))⟩ t
  change (c t).1 * ((c t).1⁻¹ * -(c t).2) + (c t).2 * 1 = 0
  rw [← mul_assoc, mul_inv_cancel₀ h₁, one_mul, mul_one, neg_add_cancel]

theorem scaled {n : ℕ} (c : Path ((1 : ℂ),(0 : ℂ)) (0,1))
    (hc : RayClosed c) {u v : E n}
    (h : ∀ s, (c s).1 • u + (c s).2 • v ≠ 0)
    (r : ℝ) (hr : 0 < r) (t : unitInterval) :
    (c t).1 • (r • u) + (c t).2 • v ≠ 0 := by
  obtain ⟨s,a,ha,hs,hs'⟩ := hc t r hr
  rw [← Complex.coe_smul r u, ← mul_smul, hs, hs', mul_smul, mul_smul, ← smul_add]
  exact smul_ne_zero ha (h s)

variable {p N m n s : ℕ} [Fintype (C p)]

theorem local_compare (f g : Rep p N m n s)
    (hn : ∀ x, f.val x = (0,1) ↔ g.val x = (0,1))
    (hc : {x | f.val x = (0,1)}.Countable)
    (hl : ∀ x, f.val x = (0,1) →
      ∃ M : B p N m → E n →L[ℂ] E n, ContinuousAt M x ∧
        Function.Bijective (M x) ∧
        ∀ᶠ y in 𝓝 x, f.val y ≠ (0,1) →
          (g.val y).1 ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧ (f.val y).1 = r • M y (g.val y).1) :
    Rel f g := by
  let K := {x | f.val x = (0,1)}
  let _ : Countable K := hc.to_subtype
  choose M hM hb he using (fun x : K => hl x.val x.property)
  let T (x : K) := LinearEquiv.ofBijective (M x x.val).toLinearMap (hb x)
  obtain ⟨c,hray,hc'⟩ := pencil T
  have near (x : B p N m) (hx : f.val x = (0,1)) :
      ∀ᶠ y in 𝓝 x, f.val y ≠ (0,1) → ∀ t,
        (c t).1 • (f.val y).1 + (c t).2 • (g.val y).1 ≠ 0 := by
    let i : K := ⟨x,hx⟩
    have hi := LensOpenPencil45.pencil_open c (M i) x (hM i) (hc' i)
    filter_upwards [hi, he i] with y hy hy'
    intro h t
    obtain ⟨h₁,r,hr,h₂⟩ := hy' h
    rw [h₂]
    exact scaled c hray (fun s => hy s _ h₁) r hr t
  obtain ⟨a,ha,hb',ht⟩ := LensNear45.near f g hn c near
  exact LensCompare45.compare f g hn ha hb' c ht

#print axioms closed_path
#print axioms pencil
#print axioms scaled
#print axioms local_compare

end GrossCrossings.Directional.LensRay46
