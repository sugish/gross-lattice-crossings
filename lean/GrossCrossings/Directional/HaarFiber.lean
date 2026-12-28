import GrossCrossings.Directional.HaarGroupCone

/-! # A measurable unit square of completions in dimension three

Use the first nonzero two-row minor of the first two columns. Cramer's
rule gives two row coordinates of the last column. This works on every
nonsingular frame, including the exceptional charts for integration.
-/
namespace GrossCrossings.Directional.HaarFiber

open MeasureTheory Set HaarCone HaarGroup WindowBasis
noncomputable section

def minor (i j : Fin 3) (x y : E 3) : ℝ :=
  x i * y j - x j * y i

private def ratio (x y p q : E 3) : ℝ :=
  if minor 0 1 x y ≠ 0 then minor 0 1 p q / minor 0 1 x y
  else if minor 0 2 x y ≠ 0 then minor 0 2 p q / minor 0 2 x y
  else minor 1 2 p q / minor 1 2 x y

def u (A : Frame 3) : ℝ := ratio (A 0) (A 1) (A 2) (A 1)
def v (A : Frame 3) : ℝ := ratio (A 0) (A 1) (A 0) (A 2)
def box : Set (Frame 3) := {A | u A ∈ Ico 0 1 ∧ v A ∈ Ico 0 1}
def slice (s : Set (E 3 × E 3)) : Set (Frame 3) :=
  box ∩ {A | (A 0, A 1) ∈ s}

theorem mem_box (A : Frame 3) : A ∈ box ↔ u A ∈ Ico 0 1 ∧ v A ∈ Ico 0 1 := Iff.rfl

private theorem measurable_ratio {x y p q : Frame 3 → E 3}
    (hx : Measurable x) (hy : Measurable y) (hp : Measurable p) (hq : Measurable q) :
    Measurable (fun A => ratio (x A) (y A) (p A) (q A)) := by
  have hm (i j : Fin 3) {r s : Frame 3 → E 3}
      (hr : Measurable r) (hs : Measurable s) :
      Measurable (fun A => minor i j (r A) (s A)) := by
    unfold minor
    fun_prop
  have hc (i j : Fin 3) : MeasurableSet {A | minor i j (x A) (y A) ≠ 0} :=
    (measurableSet_eq_fun (hm i j hx hy) measurable_const).compl
  unfold ratio
  exact Measurable.ite (hc 0 1) ((hm 0 1 hp hq).div (hm 0 1 hx hy))
    (Measurable.ite (hc 0 2) ((hm 0 2 hp hq).div (hm 0 2 hx hy))
      ((hm 1 2 hp hq).div (hm 1 2 hx hy)))

theorem measurable_u : Measurable u :=
  measurable_ratio (measurable_pi_apply 0) (measurable_pi_apply 1)
    (measurable_pi_apply 2) (measurable_pi_apply 1)

theorem measurable_v : Measurable v :=
  measurable_ratio (measurable_pi_apply 0) (measurable_pi_apply 1)
    (measurable_pi_apply 0) (measurable_pi_apply 2)

theorem measurable_box : MeasurableSet box :=
  (measurable_u measurableSet_Ico).inter (measurable_v measurableSet_Ico)

theorem measurable_slice {s : Set (E 3 × E 3)} (hs : MeasurableSet s) :
    MeasurableSet (slice s) :=
  measurable_box.inter (hs.preimage ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)))

theorem expand (A : Frame 3) :
    D (axes 3) A =
      minor 0 1 (A 0) (A 1) * A 2 2 - minor 0 2 (A 0) (A 1) * A 2 1 +
      minor 1 2 (A 0) (A 1) * A 2 0 := by
  change (matrix A).det = _
  rw [Matrix.det_fin_three]
  simp only [matrix_apply, minor]
  ring

private theorem ratio_add {A : Frame 3} {p q r s : E 3} {a : ℝ}
    (h : D (axes 3) A = 1)
    (hm : ∀ i j, minor i j p q = minor i j r s + a * minor i j (A 0) (A 1)) :
    ratio (A 0) (A 1) p q = ratio (A 0) (A 1) r s + a := by
  have ha (i j : Fin 3) (hne : minor i j (A 0) (A 1) ≠ 0) :
      minor i j p q / minor i j (A 0) (A 1) =
        minor i j r s / minor i j (A 0) (A 1) + a := by
    rw [hm, add_div, mul_div_cancel_right₀ _ hne]
  unfold ratio
  split
  · exact ha _ _ (by assumption)
  · rename_i h₁
    split
    · exact ha _ _ (by assumption)
    · rename_i h₂
      apply ha
      intro h₃
      rw [expand, not_ne_iff.mp h₁, not_ne_iff.mp h₂, h₃] at h
      norm_num at h

theorem u_add {A B : Frame 3} (h : D (axes 3) A = 1)
    (h₁ : B 0 = A 0) (h₂ : B 1 = A 1) (a b : ℝ)
    (h₃ : B 2 = A 2 + a • A 0 + b • A 1) : u B = u A + a := by
  unfold u
  rw [h₁, h₂, h₃]
  apply ratio_add h
  intro i j
  simp [minor]
  ring

theorem v_add {A B : Frame 3} (h : D (axes 3) A = 1)
    (h₁ : B 0 = A 0) (h₂ : B 1 = A 1) (a b : ℝ)
    (h₃ : B 2 = A 2 + a • A 0 + b • A 1) : v B = v A + b := by
  unfold v
  rw [h₁, h₂, h₃]
  apply ratio_add h
  intro i j
  simp [minor]
  ring

theorem box_top {A : Frame 3} (h : minor 0 1 (A 0) (A 1) ≠ 0) :
    A ∈ box ↔
      minor 0 1 (A 2) (A 1) / minor 0 1 (A 0) (A 1) ∈ Ico 0 1 ∧
      minor 0 1 (A 0) (A 2) / minor 0 1 (A 0) (A 1) ∈ Ico 0 1 := by
  simp [mem_box, u, v, ratio, h]

end
end GrossCrossings.Directional.HaarFiber
