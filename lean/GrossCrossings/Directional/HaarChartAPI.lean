import GrossCrossings.Directional.HaarChart

/-!
# A measurable chart for frames with a nonzero first entry

The coordinate maps are globally measurable, even on the exceptional
hyperplane where the two inverse identities are not asserted.
-/
namespace GrossCrossings.Directional.HaarChart
open MeasureTheory WindowBasis HaarGroup
noncomputable section

variable {n : ℕ} [NeZero n]

private theorem scale_nonzero {a : ℝ} (ha : a ≠ 0) (i : Fin n) : scale a i ≠ 0 := by
  have hp : 0 < |a| := abs_pos.mpr ha
  unfold scale
  exact mul_ne_zero (Real.rpow_pos_of_pos hp _).ne' (by
    split
    · exact div_ne_zero ha hp.ne'
    · exact one_ne_zero)

theorem fibre_zero (x : E (n+1)) (u : ℝ) (y : E n) :
    fibre x u y 0 = x 0 * u := by simp [fibre]

theorem fibre_succ (x : E (n+1)) (u : ℝ) (y : E n) (i : Fin n) :
    fibre x u y i.succ = x i.succ * u + scale (x 0) i * y i := by simp [fibre]

theorem head_join (x : E (n+1)) (u : Fin n → ℝ) (B : Frame n) :
    head (join x u B) = x := join_zero x u B

theorem row_join (x : E (n+1)) (u : Fin n → ℝ) (B : Frame n) (hx : x 0 ≠ 0) :
    row (join x u B) = u := by
  funext j
  rw [row, join_succ, fibre_zero, join_zero, mul_div_cancel_left₀ _ hx]

theorem base_join (x : E (n+1)) (u : Fin n → ℝ) (B : Frame n) (hx : x 0 ≠ 0) :
    base (join x u B) = B := by
  ext j i
  simp only [base, row_join x u B hx, join_succ, join_zero, fibre_succ,
    WithLp.ofLp_toLp, add_sub_cancel_left, mul_div_cancel_left₀ _ (scale_nonzero hx i)]

theorem join_head_row_base (A : Frame (n+1)) (hA : A 0 0 ≠ 0) :
    join (head A) (row A) (base A) = A := by
  ext j i
  cases j using Fin.cases with
  | zero => rw [join_zero]; rfl
  | succ j =>
    rw [join_succ]
    cases i using Fin.cases with
    | zero => rw [fibre_zero, head, row, mul_div_cancel₀ _ hA]
    | succ i =>
      simp only [fibre_succ, head, base, mul_div_cancel₀ _ (scale_nonzero hA i),
        add_sub_cancel]

theorem join_injective {x y : E (n+1)} {u v : Fin n → ℝ} {B C : Frame n}
    (hx : x 0 ≠ 0) (h : join x u B = join y v C) : x = y ∧ u = v ∧ B = C := by
  have he : x = y := by simpa only [head_join] using congrArg head h
  subst y
  exact ⟨rfl, (row_join x u B hx).symm.trans ((congrArg row h).trans (row_join x v C hx)),
    (base_join x u B hx).symm.trans ((congrArg base h).trans (base_join x v C hx))⟩

omit [NeZero n] in
theorem measurable_head (n : ℕ) : Measurable (head (n := n)) := measurable_pi_apply 0

omit [NeZero n] in
theorem measurable_row (n : ℕ) : Measurable (row (n := n)) := by
  refine measurable_pi_lambda _ fun j => ?_
  unfold row
  have h (i : Fin (n+1)) : Measurable (fun A : Frame (n+1) => A i 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin (n+1) => ℝ) 0).measurable.comp
      (measurable_pi_apply i)
  exact (h j.succ).div (h 0)

theorem measurable_scale (i : Fin n) : Measurable (fun a => scale a i) := by
  unfold scale
  by_cases hi : i = 0 <;> simp only [hi, if_true, if_false] <;> fun_prop

theorem measurable_base (n : ℕ) [NeZero n] : Measurable (base (n := n)) := by
  refine measurable_pi_lambda _ fun j =>
    (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).measurable.comp ?_
  refine measurable_pi_lambda _ fun i => ?_
  have h (j i : Fin (n+1)) : Measurable (fun A : Frame (n+1) => A j i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin (n+1) => ℝ) i).measurable.comp
      (measurable_pi_apply j)
  exact ((h j.succ i.succ).sub ((h 0 i.succ).mul
    ((measurable_pi_apply j).comp (measurable_row n)))).div ((measurable_scale i).comp (h 0 0))

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_fibre_of {x : Ω → E (n+1)} {u : Ω → ℝ} {y : Ω → E n}
    (hx : Measurable x) (hu : Measurable u) (hy : Measurable y) :
    Measurable (fun p => fibre (x p) (u p) (y p)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => ℝ)).measurable.comp ?_
  refine measurable_pi_lambda _ fun i => ?_
  have h (j : Fin (n+1)) : Measurable (fun p => x p j) :=
    (PiLp.continuous_apply _ _ j).measurable.comp hx
  cases i using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero]
    exact (h 0).mul hu
  | succ i =>
    simp only [Fin.cons_succ]
    exact ((h i.succ).mul hu).add (((measurable_scale i).comp (h 0)).mul
      ((PiLp.continuous_apply _ _ i).measurable.comp hy))

theorem measurable_join_of {x : Ω → E (n+1)} {u : Ω → Fin n → ℝ} {B : Ω → Frame n}
    (hx : Measurable x) (hu : Measurable u) (hB : Measurable B) :
    Measurable (fun p => join (x p) (u p) (B p)) := by
  refine measurable_pi_lambda _ fun j => ?_
  cases j using Fin.cases with
  | zero => simpa only [join_zero] using hx
  | succ j =>
    simp only [join_succ]
    exact measurable_fibre_of hx ((measurable_pi_apply j).comp hu)
      ((measurable_pi_apply j).comp hB)

theorem measurable_join (n : ℕ) [NeZero n] :
    Measurable (fun p : E (n+1) × (Fin n → ℝ) × Frame n => join p.1 p.2.1 p.2.2) :=
  measurable_join_of measurable_fst measurable_snd.fst measurable_snd.snd

end
end GrossCrossings.Directional.HaarChart
