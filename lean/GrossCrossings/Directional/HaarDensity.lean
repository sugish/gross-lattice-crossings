import GrossCrossings.Directional.HaarSum
import GrossCrossings.Directional.HaarBand
import GrossCrossings.Directional.HaarScale
import GrossCrossings.Directional.HaarInterval
import GrossCrossings.Directional.HaarLogProduct
import GrossCrossings.Directional.HaarCompare
import GrossCrossings.Directional.HaarTouch

/-! # Determinant density on an exact level
The law of the log determinant on the positive axis determines the cone
measure of a set of bounded frames at determinant one.  The two inclusions
on either side of one give a local maximum for the signed difference.
-/
namespace GrossCrossings.Directional.HaarDensity
open MeasureTheory Set WindowProjection WindowDensity HaarCompare HaarTouch HaarRegular
open scoped Topology
noncomputable section
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : OrthonormalBasis (Fin n) ℝ E)

theorem law (hn : 0 < n) :
    (Measure.pi (fun _ : Fin n => uniformBall E)).map
        (fun v => -Real.log ((e.toBasis.det v)^2)) =
      (volume.restrict (Ioi (0:ℝ))).withDensity
        (fun t => ENNReal.ofReal (sliceDensity (flat n) t)) :=
  (HaarLogProduct.determinant e).trans (HaarSum.law hn)

theorem band_volume (hn : 0 < n) {b c d : ℝ} (hb : 0 < b) (ha : 1 < b^n)
    (hc : 0 < c) (hcd : c < d) (hd : d < b^n) :
    volume.real (band e b c d) =
      ballFactor n ^ n * b ^ (n*n) *
        ((∫ t in lower (b^n) d..lower (b^n) c, sliceDensity (flat n) t) / 2) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hm : Measurable (fun f => -Real.log ((e.toBasis.det f)^2)) :=
    (Real.measurable_log.comp ((HaarScale.continuous_det e).measurable.pow_const 2)).neg
  have hi := HaarInterval.transformed (law e hn) (sliceDensity_continuousOn n)
    (fun _ ht => (sliceDensity_pos hn ht).le) ha hc hcd hd
  rw [Measure.real, Measure.map_apply hm measurableSet_Ico] at hi
  refine (HaarScale.closed_band e hn hb c d).trans
    (congrArg (ballFactor n ^ n * b ^ (n*n) * ·) ?_)
  exact (HaarBand.ioc e (div_pos hc (pow_pos hb _))
    ((div_lt_div_iff_of_pos_right (pow_pos hb _)).mpr hcd)).trans (congrArg (· / 2) hi)

theorem section_mass (hn : 0 < n) {b : ℝ} (hb : 0 < b) (ha : 1 < b^n) :
    (HaarCone.surface e).real (columns n E b) =
      ballFactor n ^ n * (b^n)^n * sliceDensity (flat n) (2 * Real.log (b^n)) := by
  rw [← pow_mul]
  apply identify hn (sliceDensity_continuousOn n) ha
  filter_upwards [Ioo_mem_nhds zero_lt_one ha] with y hy
  unfold cumulative
  rcases lt_trichotomy y 1 with h|rfl|h
  · have hl := volume_lower e hn b hy.1 h.le
    rw [band_volume e hn hb ha hy.1 h ha] at hl
    rw [intervalIntegral.integral_symm, neg_div, mul_neg, ← neg_sub, neg_div, neg_mul]
    exact neg_le_neg hl
  · simp
  · have hu := volume_upper e hn b h.le
    rw [band_volume e hn hb ha zero_lt_one h hy.2] at hu
    exact hu

end
end GrossCrossings.Directional.HaarDensity
