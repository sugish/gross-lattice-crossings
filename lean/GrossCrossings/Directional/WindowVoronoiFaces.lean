import GrossCrossings.Directional.WindowVoronoi

/-!
# Six half-spaces for the planar Voronoi cell

An acute reduced pair needs only the tests in the directions of the
two generators and their difference. The equivalence allows all ties.
-/

namespace GrossCrossings.Directional.WindowVoronoi

open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v z : E} {m n : ℤ}

/-- The two closed half-spaces specified by the two signs of one direction. -/
def Face (z u : E) : Prop := 2 * |⟪z,u⟫| ≤ ‖u‖ ^ 2

theorem Face.neg (h : Face z u) : Face z (-u) := by
  unfold Face at *
  rw [inner_neg_right, abs_neg, norm_neg]
  exact h

theorem Face.distance (h : Face z u) : ‖z‖ ≤ ‖z - u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real]
  unfold Face at h
  linarith only [h, le_abs_self ⟪z,u⟫]

theorem face_of_distances (hp : ‖z‖ ≤ ‖z-u‖) (hm : ‖z‖ ≤ ‖z+u‖) :
    Face z u := by
  have hp' := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hp
  have hm' := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hm
  rw [norm_sub_sq_real] at hp'
  rw [norm_add_sq_real] at hm'
  unfold Face
  rcases le_total 0 ⟪z,u⟫ with h | h
  · rw [abs_of_nonneg h]
    linarith only [hp']
  · rw [abs_of_nonpos h]
    linarith only [hm']

private theorem abs_cast_le_sq (m : ℤ) : |(m : ℝ)| ≤ (m:ℝ) ^ 2 := by
  by_cases h : m = 0
  · simp [h]
  have h₀ : (1:ℤ) ≤ |m| := by
    have h₁ := abs_pos.mpr h
    omega
  have h₁ : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast h₀
  have h₂ := mul_le_mul_of_nonneg_right h₁ (abs_nonneg (m:ℝ))
  rwa [one_mul, ← sq, sq_abs] at h₂

/-- Signed coefficients in the same quadrant preserve the two tests
whenever the pair makes a nonobtuse angle. -/
theorem Face.combine (hu : Face z u) (hv : Face z v) (h : 0 ≤ ⟪u,v⟫)
    (hmn : 0 ≤ m*n) : Face z (m • u + n • v) := by
  have hs : 0 ≤ (m:ℝ)*(n:ℝ) := by exact_mod_cast hmn
  have ha := abs_add_le ((m:ℝ)*⟪z,u⟫) ((n:ℝ)*⟪z,v⟫)
  rw [abs_mul, abs_mul] at ha
  unfold Face at *
  rw [norm_add_sq_real, norm_zsmul ℝ, norm_zsmul ℝ, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, inner_add_right,
    ← Int.cast_smul_eq_zsmul ℝ m u, ← Int.cast_smul_eq_zsmul ℝ n v,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right]
  linarith only [ha, mul_le_mul_of_nonneg_left hu (abs_nonneg (m:ℝ)),
    mul_le_mul_of_nonneg_left hv (abs_nonneg (n:ℝ)), mul_nonneg hs h,
    mul_le_mul_of_nonneg_right (abs_cast_le_sq m) (sq_nonneg ‖u‖),
    mul_le_mul_of_nonneg_right (abs_cast_le_sq n) (sq_nonneg ‖v‖)]

private theorem sectors (m n : ℤ) :
    0 ≤ m*n ∨ 0 ≤ (m+n)*(-n) ∨ 0 ≤ (m+n)*(-m) := by
  rcases le_total 0 m with hm | hm <;> rcases le_total 0 n with hn | hn
  · exact Or.inl (mul_nonneg hm hn)
  · right
    rcases le_total 0 (m+n) with h | h
    · exact Or.inl (mul_nonneg h (neg_nonneg.mpr hn))
    exact Or.inr (mul_nonneg_of_nonpos_of_nonpos h (neg_nonpos.mpr hm))
  · right
    rcases le_total 0 (m+n) with h | h
    · exact Or.inr (mul_nonneg h (neg_nonneg.mpr hm))
    exact Or.inl (mul_nonneg_of_nonpos_of_nonpos h (neg_nonpos.mpr hn))
  exact Or.inl (mul_nonneg_of_nonpos_of_nonpos hm hn)

/-- A reduced pair with nonnegative inner product gives a finite description.
Only the nonobtuse angles used in the three sectors are needed. -/
theorem inCell_iff (hz : z ∈ Submodule.span ℝ ({u,v} : Set E))
    (hp : 0 ≤ ⟪u,v⟫) (hu : ⟪u,v⟫ ≤ ‖u‖ ^ 2) (hv : ⟪u,v⟫ ≤ ‖v‖ ^ 2) :
    InCell u v z ↔ Face z u ∧ Face z v ∧ Face z (v-u) := by
  constructor
  · intro h
    have hd (m n : ℤ) : Face z (m • u + n • v) := by
      refine face_of_distances (h.2 m n) ?_
      have e := h.2 (-m) (-n)
      rwa [neg_smul, neg_smul, ← neg_add, sub_neg_eq_add] at e
    refine ⟨by simpa using hd 1 0, by simpa using hd 0 1, ?_⟩
    simpa only [neg_one_smul, one_smul, neg_add_eq_sub] using hd (-1) 1
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨hz, ?_⟩
    intro a b
    apply Face.distance
    rcases sectors a b with hab | hab | hab
    · exact h₁.combine h₂ hp hab
    · have hq : 0 ≤ ⟪u,-(v-u)⟫ := by
        rw [inner_neg_right, inner_sub_right, real_inner_self_eq_norm_sq]
        linarith only [hu]
      have he : a • u + b • v = (a+b) • u + (-b) • (-(v-u)) := by module
      rw [he]
      exact h₁.combine h₃.neg hq hab
    · have hq : 0 ≤ ⟪v,v-u⟫ := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm u v]
        linarith only [hv]
      have he : a • u + b • v = (a+b) • v + (-a) • (v-u) := by module
      rw [he]
      exact h₂.combine h₃ hq hab

end

end GrossCrossings.Directional.WindowVoronoi
