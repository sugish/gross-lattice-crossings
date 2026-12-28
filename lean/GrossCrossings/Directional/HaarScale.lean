import GrossCrossings.Directional.WindowProjection
import GrossCrossings.Directional.WindowDensityConstant
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Instances.Matrix

/-!
# From Lebesgue volume in a column box to the uniform-ball determinant law

Scaling every column by a positive radius multiplies the determinant by its
nth power and the ambient volume by its n-squared power. The unit-ball
factor is evaluated using the Euclidean volume formula. Replacing open
balls by closed balls leaves the same measure for every measurable test.
-/

namespace GrossCrossings.Directional.HaarScale

open MeasureTheory Metric Set Module WindowProjection
open scoped Pointwise ENNReal Real

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual Euclidean volume of one open unit ball. -/
theorem ball_factor (hn : 0 < n) (hd : finrank ℝ E = n) :
    (unitVolume E).real univ = WindowDensity.ballFactor n := by
  have : Nontrivial E := nontrivial_of_finrank_pos (hd.symm ▸ hn)
  have hp : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [measureReal_def, unitVolume, Measure.restrict_apply_univ, InnerProductSpace.volume_ball,
    hd, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity),
    WindowDensity.ballFactor, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast Real.pi_pos.le,
    show (1 / 2 : ℝ) * n = (n : ℝ) / 2 by ring, add_comm ((n : ℝ) / 2)]

/-- The volume restricted to the unit box is the independent law times
the product of the individual ball masses. -/
theorem restrict_unit :
    (volume : Measure (Fin n → E)).restrict (ball 0 1) =
      (unitVolume E univ) ^ n • Measure.pi (fun _ : Fin n => uniformBall E) := by
  rw [volume_pi, ball_pi _ zero_lt_one, Measure.restrict_pi_pi]
  change Measure.pi (fun _ : Fin n => unitVolume E) = _
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
  have h (i : Fin n) : unitVolume E (s i) = unitVolume E univ * uniformBall E (s i) := by
    rw [uniformBall, Measure.smul_apply, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel total_pos.ne' (measure_ne_top _ _), one_mul]
  rw [Finset.prod_congr rfl (fun i _ => h i), Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem open_box {a : ℝ} (ha : 0 < a) :
    {f : Fin n → E | ∀ i, ‖f i‖ < a} = ball 0 a := by
  ext f
  simp [ball_pi _ ha, Set.mem_pi, mem_ball]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem closed_box {a : ℝ} (ha : 0 < a) :
    {f : Fin n → E | ∀ i, ‖f i‖ ≤ a} = closedBall 0 a := by
  ext f
  simp [closedBall_pi _ ha.le, Set.mem_pi, mem_closedBall]

/-- Any measurable test on a scaled column box. -/
theorem scale (hn : 0 < n) (hd : finrank ℝ E = n) {a : ℝ} (ha : 0 < a)
    (S : Set (Fin n → E)) (hS : MeasurableSet S) :
    volume.real (ball 0 a ∩ S) =
      WindowDensity.ballFactor n ^ n * a ^ (n * n) *
        (Measure.pi (fun _ : Fin n => uniformBall E)).real ((a • ·) ⁻¹' S) := by
  have hdim : finrank ℝ (Fin n → E) = n * n := by
    rw [finrank_pi_fintype]
    simp [hd]
  have hpre : (a • ·) ⁻¹' (ball 0 a ∩ S) = (a • ·) ⁻¹' S ∩ ball 0 1 := by
    ext f
    simp only [mem_preimage, mem_inter_iff, mem_ball, dist_zero_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos ha]
    rw [show a * ‖f‖ < a ↔ ‖f‖ < 1 by simpa using
      (mul_lt_mul_iff_right₀ ha : a * ‖f‖ < a * 1 ↔ ‖f‖ < 1)]
    exact and_comm
  have him : a • ((a • ·) ⁻¹' S ∩ ball 0 1) = ball 0 a ∩ S := by
    rw [← hpre]
    exact Set.image_preimage_eq _ (f := (a • ·)) (fun f => ⟨a⁻¹ • f, smul_inv_smul₀ ha.ne' f⟩)
  have hsm := hS.preimage (measurable_const_smul a)
  rw [← him, measureReal_def, Measure.addHaar_smul_of_nonneg _ ha.le, hdim,
    ← Measure.restrict_apply hsm, restrict_unit, Measure.smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), ← measureReal_def, ball_factor hn hd,
    ← measureReal_def]
  ring

/-- The boundary of the column box has zero ambient volume. -/
theorem closed_eq_open {a : ℝ} (ha : 0 < a) (S : Set (Fin n → E)) :
    volume.real (closedBall 0 a ∩ S) = volume.real (ball 0 a ∩ S) := by
  have he : ball (0 : Fin n → E) a =ᵐ[volume] closedBall 0 a := by
    have hs := volume.addHaar_sphere_of_ne_zero (0 : Fin n → E) ha.ne'
    have hat : ∀ᵐ x ∂volume, x ∉ sphere (0 : Fin n → E) a := by
      rw [ae_iff]
      simpa [Metric.sphere] using hs
    filter_upwards [hat] with x hx
    have hx' : dist x 0 ≠ a := hx
    apply propext
    change x ∈ ball (0 : Fin n → E) a ↔ x ∈ closedBall 0 a
    rw [mem_ball, mem_closedBall, lt_iff_le_and_ne, and_iff_left hx']
  exact congrArg ENNReal.toReal (measure_congr (he.symm.inter Filter.EventuallyEq.rfl))

variable (e : OrthonormalBasis (Fin n) ℝ E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_det : Continuous (fun f => e.toBasis.det f) := by
  simp_rw [Basis.det_apply]
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp_rw [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
  fun_prop

theorem measurable_band (c d : ℝ) :
    MeasurableSet {f | c < e.toBasis.det f ∧ e.toBasis.det f ≤ d} :=
  (continuous_det e).measurable measurableSet_Ioc

theorem measurable_open (a c d : ℝ) :
    MeasurableSet {f | (∀ i, ‖f i‖ < a) ∧ c < e.toBasis.det f ∧ e.toBasis.det f ≤ d} := by
  have h : MeasurableSet {f : Fin n → E | ∀ i, ‖f i‖ < a} := by
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (isOpen_lt (continuous_apply i).norm
      continuous_const).measurableSet
  exact h.inter (measurable_band e c d)

theorem measurable_closed (a c d : ℝ) :
    MeasurableSet {f | (∀ i, ‖f i‖ ≤ a) ∧ c < e.toBasis.det f ∧ e.toBasis.det f ≤ d} := by
  have h : MeasurableSet {f : Fin n → E | ∀ i, ‖f i‖ ≤ a} := by
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (isClosed_le (continuous_apply i).norm
      continuous_const).measurableSet
  exact h.inter (measurable_band e c d)

theorem finite_closed {a : ℝ} (ha : 0 < a) (c d : ℝ) :
    volume {f | (∀ i, ‖f i‖ ≤ a) ∧ c < e.toBasis.det f ∧ e.toBasis.det f ≤ d} < ∞ := by
  apply lt_of_le_of_lt (measure_mono (t := closedBall (0 : Fin n → E) a) ?_) measure_closedBall_lt_top
  rw [← closed_box ha]
  exact fun _ hf => hf.1

theorem finite_open {a : ℝ} (ha : 0 < a) (c d : ℝ) :
    volume {f | (∀ i, ‖f i‖ < a) ∧ c < e.toBasis.det f ∧ e.toBasis.det f ≤ d} < ∞ := by
  refine lt_of_le_of_lt (measure_mono ?_) (finite_closed e ha c d)
  exact fun _ hf => ⟨fun i => (hf.1 i).le, hf.2⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem det_scale (a : ℝ) (f : Fin n → E) :
    e.toBasis.det (a • f) = a ^ n * e.toBasis.det f := by
  change e.toBasis.det (fun i => a • f i) = _
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
    e.toBasis.det.map_smul_univ (fun _ => a) f

/-- Signed determinant in an open column box. The interval can be empty. -/
theorem open_band (hn : 0 < n) {a : ℝ} (ha : 0 < a) (c d : ℝ) :
    volume.real {f | (∀ i, ‖f i‖ < a) ∧ c < e.toBasis.det f ∧ e.toBasis.det f ≤ d} =
      WindowDensity.ballFactor n ^ n * a ^ (n * n) *
        (Measure.pi (fun _ : Fin n => uniformBall E)).real
          {f | c / a ^ n < e.toBasis.det f ∧ e.toBasis.det f ≤ d / a ^ n} := by
  have hd := (finrank_eq_card_basis e.toBasis).trans (Fintype.card_fin n)
  have hp : 0 < a ^ n := pow_pos ha n
  rw [Set.ofPred_and, open_box ha, scale hn hd ha _ (measurable_band e c d)]
  congr 2
  ext f
  simp only [mem_preimage, mem_ofPred, det_scale, div_lt_iff₀ hp, le_div_iff₀ hp,
    mul_comm (a ^ n)]

/-- Closed column box, with no change to the signed determinant cutoffs. -/
theorem closed_band (hn : 0 < n) {a : ℝ} (ha : 0 < a) (c d : ℝ) :
    volume.real {f | (∀ i, ‖f i‖ ≤ a) ∧ c < e.toBasis.det f ∧ e.toBasis.det f ≤ d} =
      WindowDensity.ballFactor n ^ n * a ^ (n * n) *
        (Measure.pi (fun _ : Fin n => uniformBall E)).real
          {f | c / a ^ n < e.toBasis.det f ∧ e.toBasis.det f ≤ d / a ^ n} := by
  rw [Set.ofPred_and, closed_box ha, closed_eq_open ha, ← open_box ha, ← Set.ofPred_and]
  exact open_band e hn ha c d

end
end GrossCrossings.Directional.HaarScale
