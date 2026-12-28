import GrossCrossings.Directional.WindowProjection
import GrossCrossings.Directional.WindowProjectionMeasurable
import GrossCrossings.Directional.WindowGeneric
import GrossCrossings.Directional.WindowFubini

/-! # The determinant distribution for independent uniform columns

The conclusion is an equality of measures, including on non-rectangular
Borel sets. No projection law, density formula, independence of successive
residuals or full rank assumption is required of the input.
-/

namespace GrossCrossings.Directional.WindowBetaProduct
open MeasureTheory ProbabilityTheory Module WindowProjection WindowBetaShape WindowQR
open scoped InnerProductSpace
noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def factors (i : Fin n) (f : Fin n → E) := square (prior f i)ᗮ (f i)

theorem ac : uniformBall E ≪ volume := by
  intro s hs
  have hr : unitVolume E s = 0 :=
    le_antisymm ((Measure.restrict_le_self s).trans hs.le) bot_le
  rw [uniformBall, Measure.smul_apply, smul_eq_mul, hr, mul_zero]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem prior_eq {f g : Fin n → E} {i : Fin n} (h : ∀ j < i, f j = g j) :
    prior f i = prior g i :=
  congrArg (Submodule.span ℝ) (Set.image_congr (fun j hj => h j hj))

theorem joint (hdim : finrank ℝ E = n) :
    (Measure.pi (fun _ : Fin n => uniformBall E)).map (fun f i => factors i f) =
      Measure.pi (fun i : Fin n => betaMeasure (first n i) (second i)) := by
  apply WindowFubini.joint_of_refresh (X := factors)
  · exact fun i => WindowProjectionMeasurable.residual_sq i
  · intro i f g h
    unfold factors
    rw [prior_eq (i := i) (f := f) (g := g) (fun j hj => h j hj.le), h i le_rfl]
  intro i
  filter_upwards [WindowGeneric.iid (n := n) hdim.ge (ac (E := E))] with f hf
  refine Eq.trans ?_ (prior_law hdim f i (hf.comp _ Subtype.val_injective))
  apply congrArg (fun g : E → ℝ => (uniformBall E).map g)
  funext v
  unfold factors
  rw [Function.update_self, prior_eq (i := i) (f := Function.update f i v) (g := f)
    (fun j hj => Function.update_of_ne hj.ne _ _)]

/-- Squared determinant as a product of independent beta variables. -/
theorem determinant (e : OrthonormalBasis (Fin n) ℝ E) :
    (Measure.pi (fun _ : Fin n => uniformBall E)).map (fun f => (e.toBasis.det f)^2) =
      (Measure.pi (fun i : Fin n => betaMeasure (first n i) (second i))).map
        (fun x => ∏ i, x i) := by
  have hd : finrank ℝ E = n := by rw [finrank_eq_card_basis e.toBasis, Fintype.card_fin]
  have hm : Measurable (fun f : Fin n → E => fun i => factors i f) :=
    measurable_pi_lambda _ fun i => WindowProjectionMeasurable.residual_sq i
  have hp : Measurable (fun x : Fin n → ℝ => ∏ i, x i) := by fun_prop
  rw [← joint hd, Measure.map_map hp hm]
  apply congrArg (fun g : (Fin n → E) → ℝ => (Measure.pi (fun _ : Fin n => uniformBall E)).map g)
  funext f
  rw [← sq_abs, abs_det e f, ← Finset.prod_pow, Function.comp_apply]
  apply Finset.prod_congr rfl
  intro i _
  rw [residual_projection]
  rfl

end
end GrossCrossings.Directional.WindowBetaProduct
