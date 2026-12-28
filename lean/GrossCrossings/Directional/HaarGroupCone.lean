import GrossCrossings.Directional.HaarGroup
import GrossCrossings.Directional.HaarInvariant

/-!
# The normalized cone measure is Haar on the real special linear group

A nonempty relatively open set of oriented frames contains a frame whose
half-scale multiple lies strictly inside the determinant cutoff. Near this
multiple normalization is continuous, so the corresponding sector has
positive ambient volume. Compact sets have bounded columns.
-/

namespace GrossCrossings.Directional.HaarGroup

open MeasureTheory Set HaarCone
open scoped ENNReal Topology

noncomputable section

variable {n : ℕ}

theorem det_columns (g : G n) : D (axes n) (columns g) = 1 := by
  change (matrix (columns g)).det = 1
  rw [matrix_columns]
  exact g.prop

theorem inducing_columns : Topology.IsInducing (columns (n := n)) :=
  Topology.IsInducing.subtypeVal.comp (homeo n).symm.isInducing

private theorem sector_pos (hn : 0 < n) {U : Set (Frame n)} (hU : IsOpen U)
    {g : G n} (hg : columns g ∈ U) :
    0 < volume (sector (axes n) 0 1 U) := by
  let f := (1 / 2 : ℝ) • columns g
  have hd : D (axes n) f = (1 / 2 : ℝ) ^ n := by
    unfold f
    rw [D_smul, det_columns, mul_one]
  have hp : 0 < D (axes n) f := hd.symm ▸ pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n
  have hu : D (axes n) f < 1 := by
    rw [hd]
    exact pow_lt_one₀ (by norm_num) (by norm_num) hn.ne'
  have hf : normal (axes n) f ∈ U := by
    unfold f
    rw [normal_smul (axes n) hn (by norm_num) (by rw [det_columns]; norm_num),
      normal_one (axes n) (det_columns g)]
    exact hg
  have hc : ContinuousAt (normal (axes n)) f :=
    ((continuous_D (axes n)).continuousAt.rpow_const (.inl hp.ne')).smul continuousAt_id
  refine Measure.measure_pos_of_mem_nhds volume (x := f) ?_
  have hD := (continuous_D (axes n)).continuousAt (x := f)
  filter_upwards [hD.preimage_mem_nhds (Ioo_mem_nhds hp hu),
    hc.preimage_mem_nhds (hU.mem_nhds hf)] with y hy hy'
  exact ⟨hy.1, hy.2.le, hy'⟩

variable [MeasurableSpace (G n)] [BorelSpace (G n)]

def surfaceSL (n : ℕ) [MeasurableSpace (G n)] : Measure (G n) :=
  mapSL (surface (axes n))

theorem surfaceSL_map (hn : 0 < n) : (surfaceSL n).map columns = surface (axes n) :=
  map_columns (ae_D_one (axes n) hn)

theorem surfaceSL_preimage (hn : 0 < n) (s : Set (Frame n)) :
    surfaceSL n (columns ⁻¹' s) = surface (axes n) s :=
  measure_preimage (ae_D_one (axes n) hn) s

theorem surfaceSL_finite (hn : 0 < n) : IsFiniteMeasureOnCompacts (surfaceSL n) := by
  refine ⟨fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuous_columns.continuousOn
  rw [← Set.preimage_image_eq K embedding_columns.injective, surfaceSL_preimage hn]
  exact surface_lt_top (axes n) (R := R) (by rintro _ ⟨g,hg,rfl⟩; exact hR g hg)

theorem surfaceSL_openPos (hn : 0 < n) : Measure.IsOpenPosMeasure (surfaceSL n) := by
  refine ⟨fun s hs hne => ?_⟩
  obtain ⟨U,hU,rfl⟩ := inducing_columns.isOpen_iff.mp hs
  obtain ⟨g,hg⟩ := hne
  rw [surfaceSL_preimage hn, surface_apply _ hU.measurableSet]
  exact mul_ne_zero (by exact_mod_cast hn.ne') (sector_pos hn hU (g := g) hg).ne'

theorem surfaceSL_right (hn : 0 < n) : Measure.IsMulRightInvariant (surfaceSL n) := by
  refine ⟨fun g => (preserve_mul_right (ae_D_one (axes n) hn) g
    (HaarInvariant.preserve_right (axes n) g.val g.prop) ?_).map_eq⟩
  exact HaarInvariant.matrix_right (axes n) g.val

theorem surfaceSL_left (hn : 0 < n) : Measure.IsMulLeftInvariant (surfaceSL n) := by
  refine ⟨fun g => ?_⟩
  let e := (axes n).toBasis
  let L := Matrix.toLin e e g.val
  have hL : L.det = 1 := (LinearMap.det_toLin e g.val).trans g.prop
  refine (preserve_mul_left (ae_D_one (axes n) hn) g
    (HaarInvariant.preserve_left (axes n) L hL) ?_).map_eq
  intro f
  unfold matrix
  rw [HaarInvariant.matrix_left]
  change LinearMap.toMatrix e e (Matrix.toLin e e g.val) * _ = _
  rw [LinearMap.toMatrix_toLin]

theorem surfaceSL_haar (hn : 0 < n) : Measure.IsHaarMeasure (surfaceSL n) := by
  have := surfaceSL_finite hn
  have := surfaceSL_left hn
  have := surfaceSL_openPos hn
  exact {}

end
end GrossCrossings.Directional.HaarGroup
