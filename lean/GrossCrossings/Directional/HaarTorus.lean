import GrossCrossings.Directional.HaarChart

/-! # Unit representatives and the null complement of the first-entry chart -/

namespace GrossCrossings.Directional.HaarTorus

open MeasureTheory Set WindowBasis HaarGroup HaarCone

noncomputable section

def box (n : ℕ) : Set (Fin n → ℝ) := {u | ∀ i, u i ∈ Ico 0 1}

theorem box_eq (n : ℕ) :
    box n = Set.pi univ (fun _ : Fin n => Ico (0 : ℝ) 1) := by
  ext u
  simp [box, Set.mem_pi]

theorem box_measurable (n : ℕ) : MeasurableSet (box n) := by
  rw [box_eq]
  exact MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ico)

theorem box_volume (n : ℕ) : volume (box n) = 1 := by
  rw [box_eq, volume_pi_pi]
  simp

theorem unique_shift {n : ℕ} (u : Fin n → ℝ) :
    ∃! z : Fin n → ℤ, (fun i => (z i : ℝ) + u i) ∈ box n := by
  have h (i : Fin n) : ∃! k : ℤ, (k : ℝ) + u i ∈ Ico 0 1 := by
    simpa only [zsmul_eq_mul, mul_one, zero_add, add_comm (u i)] using
      existsUnique_add_zsmul_mem_Ico (zero_lt_one : (0 : ℝ) < 1) (u i) 0
  refine ⟨fun i => (h i).choose, fun i => (h i).choose_spec.1, ?_⟩
  intro z hz
  exact funext fun i => (h i).choose_spec.2 (z i) (hz i)

theorem ae_first (n : ℕ) [NeZero n] :
    ∀ᵐ x : E n ∂volume, x 0 ≠ 0 := by
  have hz : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    rw [ae_iff]
    simp
  have ha := (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure ℝ))
    0).ae hz
  exact (PiLp.volume_preserving_ofLp (Fin n)).quasiMeasurePreserving.ae ha

theorem ae_frame (n : ℕ) [NeZero n] :
    ∀ᵐ f : Frame n ∂volume, f 0 0 ≠ 0 :=
  (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure (E n)))
    0).ae (ae_first n)

theorem ae_corner (n : ℕ) [NeZero n] :
    ∀ᵐ f ∂surface (axes n), f 0 0 ≠ 0 := by
  have hm : MeasurableSet {f : Frame n | ¬ f 0 0 ≠ 0} :=
    (measurableSet_eq_fun (by fun_prop) measurable_const).compl.compl
  rw [ae_iff, surface_apply (axes n) hm]
  have hs : sector (axes n) 0 1 {f : Frame n | ¬ f 0 0 ≠ 0} ⊆
      {f : Frame n | ¬ f 0 0 ≠ 0} := by
    rintro f ⟨hd, _, hf⟩
    intro h
    apply hf
    change ((D (axes n) f) ^ (-(n : ℝ)⁻¹) * f 0 0) ≠ 0
    exact mul_ne_zero (Real.rpow_pos_of_pos hd _).ne' h
  rw [measure_mono_null hs (ae_iff.mp (ae_frame n)), mul_zero]

end

end GrossCrossings.Directional.HaarTorus
