import GrossCrossings.Directional.ReturnDomainLimits

/-! # Uniform square-root error in the scaled cofactor test

The determinant identity factors the error by √s. The remaining
functions extend continuously to s=0, so the estimate is uniform over
any compact set of rescaled coordinates.
-/

namespace GrossCrossings.Directional.ReturnDomain

open Filter Topology Set
noncomputable section

def lastError (s : ℝ) (w : Space) : ℝ :=
  Real.sqrt s * (w.2.1*(w.1 2)^2 + w.2.2*(w.1 1)^2 - w.2.1*w.2.2 -
    (w.2.1 + w.2.2 - (w.1 0)^2 + s*w.2.1*w.2.2)*correction s w) -
    2 * w.1 0 * w.1 1 * w.1 2

def diagonalError (i : Fin 3) (s : ℝ) (w : Space) : ℝ :=
  ![lastError s w + Real.sqrt s * w.2.2 * correction s w,
    lastError s w + Real.sqrt s * w.2.1 * correction s w,
    Real.sqrt s * w.2.1 * w.2.2] i

theorem last_error_eq {s : ℝ} {w : Space} (hs : 0 ≤ s) (hm : minor s w ≠ 0) :
    correction s w - correction 0 w = Real.sqrt s * lastError s w := by
  have he : minor s w * correction s w = numerator s w := by
    rw [correction, mul_div_cancel₀ _ hm]
  rw [minor, numerator] at he
  rw [correction_zero, lastError, mul_sub, ← mul_assoc, Real.mul_self_sqrt hs]
  linarith only [he]

theorem diagonal_error_eq {s : ℝ} {w : Space} (hs : 0 ≤ s) (hm : minor s w ≠ 0)
    (i : Fin 3) : coefficient i s w - limitValue i w =
      Real.sqrt s * diagonalError i s w := by
  have he := last_error_eq hs hm
  rw [← coefficient_zero]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with hi | hi | hi
  · subst i
    simp only [coefficient, diagonalError, Matrix.cons_val]
    linear_combination he - (w.2.2 * correction s w) * Real.sq_sqrt hs
  · subst i
    simp only [coefficient, diagonalError, Matrix.cons_val]
    linear_combination he - (w.2.1 * correction s w) * Real.sq_sqrt hs
  · subst i
    simp only [coefficient, diagonalError, Matrix.cons_val]
    linear_combination -(w.2.1 * w.2.2) * Real.sq_sqrt hs

theorem error_continuousAt (w : Space) :
    ContinuousAt (fun q : ℝ × Space => lastError q.1 q.2) (0,w) ∧
    ∀ i, ContinuousAt (fun q : ℝ × Space => diagonalError i q.1 q.2) (0,w) := by
  have hc := correction_continuousAt w
  have hlast : ContinuousAt (fun q : ℝ × Space => lastError q.1 q.2) (0,w) := by
    unfold lastError
    fun_prop
  refine ⟨hlast, fun i => ?_⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with hi | hi | hi <;>
    subst i <;> simp only [diagonalError, Matrix.cons_val] <;> fun_prop

private theorem bounded_near {F : ℝ × Space → ℝ} (hc : ∀ w, ContinuousAt F (0,w))
    {K : Set Space} (hK : IsCompact K) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝 (0:ℝ), ∀ w ∈ K, |F (s,w)| ≤ C := by
  refine hK.induction_on (p := fun S => ∃ C : ℝ, ∀ᶠ s in 𝓝 (0:ℝ),
    ∀ w ∈ S, |F (s,w)| ≤ C) ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro S T hST ⟨C,hC⟩
    exact ⟨C, hC.mono fun _ h w hw => h w (hST hw)⟩
  · rintro S T ⟨C,hC⟩ ⟨D,hD⟩
    refine ⟨max C D, ?_⟩
    filter_upwards [hC,hD] with s hcs hds w hw
    exact hw.elim (fun h => (hcs w h).trans (le_max_left _ _))
      (fun h => (hds w h).trans (le_max_right _ _))
  · intro w _
    have he : {q | |F q| < |F (0,w)| + 1} ∈ 𝓝 ((0:ℝ), w) :=
      (hc w).abs.tendsto.eventually (gt_mem_nhds (by linarith))
    obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp he
    refine ⟨V, mem_nhdsWithin_of_mem_nhds hV, |F (0,w)| + 1, ?_⟩
    filter_upwards [hU] with s hs y hy
    exact le_of_lt (h (show (s,y) ∈ U ×ˢ V from ⟨hs,hy⟩))

/-- Uniform error in the last diagonal coordinate and the three
normalized diagonal cofactors, each after subtracting one and dividing
by the window width s. -/
theorem uniform_rate {K : Set Space} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ w ∈ K, ∀ (r l : ℝ), r ≠ 0 →
      (frame s r l w).det = r^3 →
      |(l/r - 1)/s - correction 0 w| ≤ C * Real.sqrt s ∧
      ∀ i, |(diagonal i s r l w - 1)/s - limitValue i w| ≤ C * Real.sqrt s := by
  obtain ⟨B,hB⟩ := bounded_near (fun w => (error_continuousAt w).1) hK
  have hf (i : Fin 3) := bounded_near (fun w => (error_continuousAt w).2 i) hK
  choose D hD using hf
  let C := max 1 (max B (max (D 0) (max (D 1) (D 2))))
  have hCB : B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCD (i : Fin 3) : D i ≤ C := by
    refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with hi | hi | hi <;> subst i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hM : ∀ᶠ s in 𝓝 (0:ℝ), ∀ w ∈ K, minor s w ≠ 0 := by
    have hn : {(q : ℝ × Space) | minor q.1 q.2 ≠ 0} ∈ 𝓝ˢ ({0} ×ˢ K) := by
      rw [mem_nhdsSet_iff_forall]
      rintro ⟨s,w⟩ ⟨hs,_⟩
      change s = 0 at hs
      subst s
      exact (minor_continuous.tendsto (0,w)).eventually_ne
        (by simp [minor_zero] : minor 0 w ≠ 0)
    obtain ⟨U,V,ho,_,h0,hV,hUV⟩ :=
      generalized_tube_lemma isCompact_singleton hK isOpen_interior
        (subset_interior_iff_mem_nhdsSet.mpr hn)
    filter_upwards [ho.mem_nhds (h0 (mem_singleton _))] with s hs w hw
    exact interior_subset (hUV (show (s,w) ∈ U ×ˢ V from ⟨hs,hV hw⟩))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  have hb := ((hB.and (eventually_all.mpr hD)).and hM).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  filter_upwards [hb, self_mem_nhdsWithin] with s hs hpos w hw r l hr hd
  change 0 < s at hpos
  have hm := hs.2 w hw
  constructor
  · rw [(completion_iff hpos.le hr hm).mp hd, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hpos.ne', last_error_eq hpos.le hm, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_comm C]
    exact mul_le_mul_of_nonneg_left ((hs.1.1 w hw).trans hCB) (Real.sqrt_nonneg s)
  · intro i
    rw [diagonal_eq hpos.le hr hm hd, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hpos.ne', diagonal_error_eq hpos.le hm, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_comm C]
    exact mul_le_mul_of_nonneg_left ((hs.1.2 i w hw).trans (hCD i)) (Real.sqrt_nonneg s)

end
end GrossCrossings.Directional.ReturnDomain
