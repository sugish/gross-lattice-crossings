import GrossCrossings.Directional.HaarProduct

/-! # Tonelli integration on three columns -/
namespace GrossCrossings.Directional.HaarFiber
open MeasureTheory Set
open scoped ENNReal
noncomputable section

variable {V : Type*} [MeasureSpace V] [SigmaFinite (volume : Measure V)]

private theorem split_column {n : ℕ} {f : (Fin (n+1) → V) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ A, f A) = ∫⁻ x : V, ∫⁻ B : Fin n → V, f (Fin.cons x B) := by
  have h := HaarProduct.prepend (n := n) V
  rw [← h.lintegral_comp hf]
  exact lintegral_prod _ (hf.comp h.measurable).aemeasurable

private theorem cons_meas {n : ℕ} (x : V) :
    Measurable (fun B : Fin n → V => (Fin.cons x B : Fin (n+1) → V)) :=
  (HaarProduct.prepend (n := n) V).measurable.comp (measurable_const.prodMk measurable_id)

theorem triple {f : (Fin 3 → V) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ A, f A) = ∫⁻ x : V, ∫⁻ y : V, ∫⁻ z : V, f ![x,y,z] := by
  have hempty : volume (univ : Set (Fin 0 → V)) = 1 := by
    rw [show (univ : Set (Fin 0 → V)) = Set.pi univ (fun _ => univ) by
      ext v; simp, volume_pi_pi]
    simp
  rw [split_column (n := 2) hf]
  refine lintegral_congr fun x => ?_
  have hx : Measurable (fun B : Fin 2 → V => f (Fin.cons x B)) := hf.comp (cons_meas x)
  rw [split_column (n := 1) hx]
  refine lintegral_congr fun y => ?_
  have hy : Measurable (fun B : Fin 1 → V => f (Fin.cons x (Fin.cons y B))) :=
    hx.comp (cons_meas y)
  rw [split_column (n := 0) hy]
  refine lintegral_congr fun z => ?_
  have he (B : Fin 0 → V) :
      (Fin.cons x (Fin.cons y (Fin.cons z B)) : Fin 3 → V) = ![x,y,z] := by
    funext i
    fin_cases i <;> rfl
  simp only [he, lintegral_const, hempty, mul_one]

end
end GrossCrossings.Directional.HaarFiber
