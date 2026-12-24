import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Measurability of squared QR residual lengths

Fixing the coefficients of a closest linear combination gives a continuous
upper bound touching the residual at the chosen family of columns. This also
works at families where the preceding columns are dependent.
-/

namespace GrossCrossings.Directional.WindowProjectionMeasurable

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

private theorem residual_le (U : Submodule ℝ E) (v x : E) (hx : x ∈ U) :
    ‖Uᗮ.orthogonalProjectionOnto v‖ ≤ ‖v - x‖ := by
  change ‖Uᗮ.starProjection v‖ ≤ _
  rw [U.starProjection_orthogonal_val, Submodule.starProjection_minimal]
  exact ciInf_le (f := fun y : U => ‖v - (y : E)‖)
    ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ ⟨x, hx⟩

theorem residual_upper (i : Fin n) :
    UpperSemicontinuous (fun f : Fin n → E =>
      ‖(Submodule.span ℝ (f '' Set.Iio i))ᗮ.orthogonalProjectionOnto (f i)‖) := by
  intro f r hr
  let U := Submodule.span ℝ (f '' Set.Iio i)
  have hx : U.starProjection (f i) ∈ Submodule.span ℝ (f '' Set.Iio i) :=
    (U.orthogonalProjectionOnto (f i)).property
  rw [Set.image_eq_range] at hx
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  let approx := fun g : Fin n → E => ∑ j : Set.Iio i, a j • g j
  have hcont : Continuous (fun g : Fin n → E => ‖g i - approx g‖) := by
    unfold approx
    fun_prop
  have hlt : ‖f i - approx f‖ < r := by
    change ‖Uᗮ.starProjection (f i)‖ < r at hr
    rw [U.starProjection_orthogonal_val] at hr
    exact (show approx f = U.starProjection (f i) from ha).symm ▸ hr
  filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hlt)] with g hg
  refine lt_of_le_of_lt (residual_le _ _ (approx g) ?_) hg
  rw [Set.image_eq_range]
  exact (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨a, rfl⟩

variable [MeasurableSpace E] [BorelSpace E]

theorem residual_sq (i : Fin n) :
    Measurable (fun f : Fin n → E =>
      ‖(Submodule.span ℝ (f '' Set.Iio i))ᗮ.orthogonalProjectionOnto (f i)‖ ^ 2) :=
  (residual_upper (E := E) i).measurable.pow_const 2

end

end GrossCrossings.Directional.WindowProjectionMeasurable
