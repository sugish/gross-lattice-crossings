import GrossCrossings.Directional.RatioExcess

/-!
# The pair of ratio 175 in characteristic 281

The one-based IDs 14 and 17 are from the witness matrices in
paper/recognition/independent-audit/results/type-signatures.csv.gz.
The norm lists are proved here from the matrices alone.
-/

namespace GrossCrossings.Directional.Ratio175

open WitnessBridge RatioExcess

def type14 : Mat := polar 9 2 (-1) 6 (-1) (-8)
def type17 : Mat := polar 5 4 (-2) 5 (-3) (-3)

theorem models : Nat.Prime 281 ∧ Admissible 281 type14 ∧ Admissible 281 type17 := by
  refine ⟨by decide +kernel,
    ⟨?_,⟨9,2,-1,6,-1,-8,rfl⟩,Or.inl ⟨?_,?_⟩⟩,
    ⟨?_,⟨5,4,-2,5,-3,-3,rfl⟩,Or.inl ⟨?_,?_⟩⟩⟩ <;>
    simp only [type14,type17,polar,Matrix.det_fin_three,Matrix.adjugate_fin_three,
      Matrix.cons_val,Matrix.of_apply] <;> norm_num

private theorem norm14 (x y z : ℤ) :
    norm type14 (x,y,z) = 152*x^2+71*y^2+47*z^2+52*x*y+40*x*z+66*y*z := by
  simp only [type14,WitnessBridge.norm,Glue.value,polar,Matrix.adjugate_fin_three,
    Matrix.cons_val,Matrix.of_apply]
  ring

private theorem norm17 (x y z : ℤ) :
    norm type17 (x,y,z) = 91*x^2+71*y^2+76*z^2+58*x*y+72*x*z+60*y*z := by
  simp only [type17,WitnessBridge.norm,Glue.value,polar,Matrix.adjugate_fin_three,
    Matrix.cons_val,Matrix.of_apply]
  ring

private theorem box {x : ℤ} (hx : x^2 < 4) : -1 ≤ x ∧ x ≤ 1 := by
  constructor <;> by_contra! h <;> nlinarith only [hx,h]

variable {m : ℤ}

/- For column i of M, use nonnegativity on Mᵢᵢ w - wᵢ M eᵢ.
It gives 562 wᵢ² ≤ Mᵢᵢ norm(w). All three coordinates are integral. -/
private theorem classify14 (hpos : 0 < m) (hs : m ≤ 76) (ho : occurs type14 m) :
    m = 47 ∨ m = 52 ∨ m = 71 := by
  obtain ⟨⟨x,y,z⟩,_,he⟩ := ho
  have H := (right_of_admissible models.1.pos models.2.1).nonneg
  have hx := H (0,4*y+x,4*z+x)
  have hy := H (12*x+y,0,12*z+8*y)
  have hz := H (18*x+z,18*y+8*z,0)
  rw [norm14] at hx hy hz he
  have hx' : x = 0 := by
    by_contra h
    have h₁ : 1 ≤ x^2 := by have := sq_pos_of_ne_zero h; omega
    linarith only [hx,he,hs,h₁]
  obtain ⟨yl,yr⟩ := box (x := y) (by linarith only [hy,he,hs])
  obtain ⟨zl,zr⟩ := box (x := z) (by linarith only [hz,he,hs])
  subst x m
  revert hpos hs
  interval_cases y <;> interval_cases z <;> decide

private theorem classify17 (hpos : 0 < m) (hs : m ≤ 76) (ho : occurs type17 m) :
    m = 71 ∨ m = 76 := by
  obtain ⟨⟨x,y,z⟩,_,he⟩ := ho
  have H := (right_of_admissible models.1.pos models.2.2).nonneg
  have hx := H (0,8*y+2*x,8*z+3*x)
  have hy := H (10*x+2*y,0,10*z+3*y)
  have hz := H (10*x+3*z,10*y+3*z,0)
  rw [norm17] at hx hy hz he
  obtain ⟨xl,xr⟩ := box (x := x) (by linarith only [hx,he,hs])
  obtain ⟨yl,yr⟩ := box (x := y) (by linarith only [hy,he,hs])
  obtain ⟨zl,zr⟩ := box (x := z) (by linarith only [hz,he,hs])
  subst m
  revert hpos hs
  interval_cases x <;> interval_cases y <;> interval_cases z <;> decide

private theorem no_count {M : Mat} (h : ¬ occurs M m) : count M m = 0 := by
  have he : shell M m = ∅ := Set.not_nonempty_iff_eq_empty.mp h
  change (shell M m).ncard = 0
  rw [he,Set.ncard_empty]

/-- Complete signed primitive counts through the later first excess. -/
theorem counts_through (hpos : 0 < m) (hs : m ≤ 76) :
    count type14 m = (if m = 47 ∨ m = 52 ∨ m = 71 then 2 else 0) ∧
    count type17 m = (if m = 71 ∨ m = 76 then 2 else 0) := by
  constructor
  · split
    next he =>
      apply LongAxis.two_signs models.1 models.2.1 hpos (by omega)
      rcases he with rfl|rfl|rfl
      · exact ⟨(0,0,1),by simp [sixPrimitive],by rw [norm14]; norm_num⟩
      · exact ⟨(0,1,-1),by simp [sixPrimitive],by rw [norm14]; norm_num⟩
      · exact ⟨(0,1,0),by simp [sixPrimitive],by rw [norm14]; norm_num⟩
    next he => exact no_count (fun ho => he (classify14 hpos hs ho))
  · split
    next he =>
      apply LongAxis.two_signs models.1 models.2.2 hpos (by omega)
      rcases he with rfl|rfl
      · exact ⟨(0,1,0),by simp [sixPrimitive],by rw [norm17]; norm_num⟩
      · exact ⟨(0,0,1),by simp [sixPrimitive],by rw [norm17]; norm_num⟩
    next he => exact no_count (fun ho => he (classify17 hpos hs ho))

theorem first_excesses : First type14 type17 47 ∧ First type17 type14 76 := by
  have h₁ := counts_through (m := 47) (by decide) (by decide)
  have h₂ := counts_through (m := 76) (by decide) (by decide)
  norm_num at h₁ h₂
  refine ⟨⟨⟨⟨by decide,by omega⟩,?_⟩,h₁.1,h₁.2⟩,
    ⟨⟨⟨by decide,by omega⟩,?_⟩,h₂.2,h₂.1⟩⟩
  · rintro n ⟨hn,hlt⟩
    by_contra! hs
    obtain ⟨e,f⟩ := counts_through hn (by omega)
    rw [e,f] at hlt
    split_ifs at hlt <;> omega
  · rintro n ⟨hn,hlt⟩
    by_contra! hs
    obtain ⟨e,f⟩ := counts_through hn (by omega)
    rw [e,f] at hlt
    split_ifs at hlt <;> omega

/-- A witness only. No maximality among other pairs is assumed or asserted. -/
theorem ratio :
    ∃ a b : ℤ, First type14 type17 a ∧ First type17 type14 b ∧
      6*a-281 = 1 ∧ 6*b-281 = 175 ∧ 6*b-281 = 175*(6*a-281) :=
  ⟨47,76,first_excesses.1,first_excesses.2,by decide,by decide,by decide⟩

end GrossCrossings.Directional.Ratio175
