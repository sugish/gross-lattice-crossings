import GrossCrossings.Directional.HaarCompare

/-! # The determinant threshold for the closed column constraint -/

namespace GrossCrossings.Directional.HaarBelow

open MeasureTheory Module Set HaarCone HaarCompare
open scoped ENNReal

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (e : OrthonormalBasis (Fin n) ℝ E)

theorem hadamard (f : Fin n → E) : D e f ≤ ∏ i, ‖f i‖ := by
  let : Fact (finrank ℝ E = n) := ⟨by rw [finrank_eq_card_basis e.toBasis, Fintype.card_fin]⟩
  have h := e.toBasis.orientation.volumeForm_apply_le f
  rw [e.toBasis.orientation.volumeForm_robust e rfl] at h
  exact h

theorem det_le {b : ℝ} {f : Fin n → E} (hf : f ∈ columns n E b) : D e f ≤ b^n := by
  calc
    _ ≤ ∏ i, ‖f i‖ := hadamard e f
    _ ≤ ∏ _ : Fin n, b :=
      Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => hf i)
    _ = b^n := by simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The closed column constraint has zero surface measure strictly below
the determinant threshold, even in dimension one. -/
theorem below (hn : 0 < n) {b : ℝ} (hb : b ^ n < 1) :
    surface e (columns n E b) = 0 := by
  rw [surface_apply e (columns_measurable b)]
  have hem : sector e 0 1 (columns n E b) = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro f ⟨hd, _, hf⟩
    exact hb.not_ge ((D_normal e hn hd).symm.le.trans (det_le e hf))
  rw [hem, measure_empty, mul_zero]

/-- Equal lengths of two distinct columns define a set of zero product volume. -/
theorem equal_norm_null [Nontrivial E] {m : ℕ} (i : Fin (m+1)) (j : Fin m) :
    volume {f : Fin (m+1) → E | ‖f i‖ = ‖f (i.succAbove j)‖} = 0 := by
  let S := {p : E × (Fin m → E) | ‖p.1‖ = ‖p.2 j‖}
  have hS : MeasurableSet S :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have hz : (volume.prod volume) S = 0 := by
    rw [Measure.prod_apply_symm hS]
    have he (g : Fin m → E) : (fun x => (x, g)) ⁻¹' S = Metric.sphere 0 ‖g j‖ := by
      ext x
      simp [S]
    simp_rw [he, Measure.addHaar_sphere]
    exact lintegral_zero
  have hp := volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => E) i
  change (volume : Measure (E × (Fin m → E))) S = 0 at hz
  rw [← hp.map_eq, Measure.map_apply hp.measurable hS] at hz
  exact hz

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem unit_norm {f : Fin n → E} (hd : D e f = 1) (hf : f ∈ columns n E 1)
    (i : Fin n) : ‖f i‖ = 1 := by
  refine le_antisymm (hf i) ?_
  have h := hd.symm.le.trans (hadamard e f)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => hf j)))

/-- No atom at the unit threshold in dimension at least two.
In the cone, normalization multiplies every column by the same positive
number. Hence equality of two normalized lengths forces equality before
normalization, an ambient volume-zero condition. -/
theorem unit_threshold (hn : 2 ≤ n) : surface e (columns n E 1) = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    let i : Fin (m+1) := 0
    let j : Fin m := ⟨0, by omega⟩
    let : Nontrivial E := nontrivial_of_ne (e i) 0 (e.orthonormal.ne_zero i)
    rw [surface_apply e (columns_measurable 1)]
    have hs : sector e 0 1 (columns (m+1) E 1) ⊆
        {f | ‖f i‖ = ‖f (i.succAbove j)‖} := by
      rintro f ⟨hd, _, hf⟩
      have he := unit_norm e (D_normal e (by omega) hd) hf
      have h := (he i).trans (he (i.succAbove j)).symm
      simp only [normal, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hd _)] at h
      exact mul_left_cancel₀ (Real.rpow_pos_of_pos hd _).ne' h
    rw [measure_mono_null hs (equal_norm_null i j), mul_zero]

theorem at_or_below (hn : 2 ≤ n) {b : ℝ} (hb : b ^ n ≤ 1) :
    surface e (columns n E b) = 0 := by
  have hb' : b ≤ 1 := le_of_not_gt fun h => hb.not_gt (one_lt_pow₀ h (by omega))
  exact measure_mono_null (fun _ hf i => (hf i).trans hb' :
    columns n E b ⊆ columns n E 1) (unit_threshold e hn)

end

end GrossCrossings.Directional.HaarBelow
