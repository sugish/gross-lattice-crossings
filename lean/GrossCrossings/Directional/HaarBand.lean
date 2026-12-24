import GrossCrossings.Directional.WindowBetaProduct

/-!
# Signed determinant bands for independent uniform ball columns

One selected column is reflected through the origin. This preserves the
product law and reverses the determinant. Positive bands therefore carry
half the corresponding unsigned mass. The possible exception at zero in
the logarithmic coordinates is removed using almost sure full rank.
-/

namespace GrossCrossings.Directional.HaarBand
open MeasureTheory Module Metric Set WindowProjection
noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


/-- Reflection of exactly one column. -/
def reflect (i : Fin n) (f : Fin n → E) : Fin n → E := Function.update f i (-f i)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem det_reflect (e : OrthonormalBasis (Fin n) ℝ E) (i : Fin n) (f : Fin n → E) :
    e.toBasis.det (reflect i f) = -e.toBasis.det f := by
  change e.toBasis.det (Function.update f i (-f i)) = _
  have he : -f i = (-1:ℝ) • f i := (neg_one_smul ℝ _).symm
  rw [he, AlternatingMap.map_update_smul, Function.update_eq_self, neg_one_smul]

theorem ball_neg : MeasurePreserving (fun x : E => -x) (uniformBall E) (uniformBall E) := by
  have he : (fun x : E => -x) ⁻¹' ball 0 1 = ball 0 1 := by
    ext x
    simp [mem_ball, dist_zero_right]
  have hv : MeasurePreserving (fun x : E => -x) volume volume :=
    ⟨measurable_neg, Measure.map_neg_eq_self volume⟩
  have hr := hv.restrict_preimage (show MeasurableSet (ball (0:E) 1) from measurableSet_ball)
  rw [he] at hr
  exact hr.smul_measure ((unitVolume E) univ)⁻¹

theorem preserving (i : Fin n) :
    MeasurePreserving (reflect i) (Measure.pi (fun _ : Fin n => uniformBall E))
      (Measure.pi (fun _ : Fin n => uniformBall E)) := by
  let F : Fin n → E → E := fun j x => if j = i then -x else x
  have hr : reflect i = (fun f : Fin n → E => fun j => F j (f j)) := by
    funext f j
    by_cases h : j = i
    · subst j
      simp [reflect,F]
    simp [reflect,F,h]
  rw [hr]
  apply measurePreserving_pi _ _ (f := F)
  intro j
  by_cases h : j = i
  · simpa only [F,if_pos h] using (ball_neg (E := E))
  simp only [F,if_neg h]
  exact MeasurePreserving.id _

/-- The upper physical endpoint becomes the lower logarithmic endpoint. -/
theorem abs_ioc_iff {a b d : ℝ} (ha : 0 < a) (hab : a < b) (hd : d ≠ 0) :
    |d| ∈ Ioc a b ↔ -Real.log (d^2) ∈ Ico (-2 * Real.log b) (-2 * Real.log a) := by
  have hp := abs_pos.mpr hd
  have hb := ha.trans hab
  rw [mem_Ioc, mem_Ico, ← Real.log_lt_log_iff ha hp, ← Real.log_le_log_iff hp hb,
    ← sq_abs d, Real.log_pow]
  norm_num
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

theorem abs_ico_iff {a b d : ℝ} (ha : 0 < a) (hab : a < b) (hd : d ≠ 0) :
    |d| ∈ Ico a b ↔ -Real.log (d^2) ∈ Ioc (-2 * Real.log b) (-2 * Real.log a) := by
  have hp := abs_pos.mpr hd
  have hb := ha.trans hab
  rw [mem_Ico, mem_Ioc, ← Real.log_le_log_iff ha hp, ← Real.log_lt_log_iff hp hb,
    ← sq_abs d, Real.log_pow]
  norm_num
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

variable [NeZero n] (e : OrthonormalBasis (Fin n) ℝ E) {S : Set ℝ}

/-- Sign symmetry on every Borel subset of the strictly positive axis. -/
theorem positive_half (hS : MeasurableSet S) (hp : S ⊆ Ioi 0) :
    (Measure.pi (fun _ : Fin n => uniformBall E)).real {f | e.toBasis.det f ∈ S} =
    (Measure.pi (fun _ : Fin n => uniformBall E)).real {f | |e.toBasis.det f| ∈ S} / 2 := by
  let μ := Measure.pi (fun _ : Fin n => uniformBall E)
  let A := {f | e.toBasis.det f ∈ S}
  let B := {f | -e.toBasis.det f ∈ S}
  have hm : Measurable (fun f => e.toBasis.det f) :=
    by
      simp_rw [Basis.det_apply, Matrix.det_apply', Basis.toMatrix_apply]
      have hx (i j : Fin n) : Measurable (fun f : Fin n → E => e.toBasis.repr (f i) j) :=
        ((e.toBasis.coord j).continuous_of_finiteDimensional.comp (continuous_apply i)).measurable
      fun_prop
  have hA : MeasurableSet A := hS.preimage hm
  have hB : MeasurableSet B := hS.preimage hm.neg
  have hab : Disjoint A B := by
    refine Set.disjoint_left.mpr ?_
    intro f hf hg
    have h₁ : 0 < e.toBasis.det f := hp hf
    have h₂ : 0 < -e.toBasis.det f := hp hg
    linarith only [h₁,h₂]
  have hu : {f | |e.toBasis.det f| ∈ S} = A ∪ B := by
    ext f
    change |e.toBasis.det f| ∈ S ↔ e.toBasis.det f ∈ S ∨ -e.toBasis.det f ∈ S
    constructor
    · intro hf
      rcases le_total 0 (e.toBasis.det f) with h|h
      · exact .inl (by rwa [abs_of_nonneg h] at hf)
      exact .inr (by rwa [abs_of_nonpos h] at hf)
    rintro (hf|hf)
    · rw [abs_of_pos (show 0 < e.toBasis.det f from hp hf)]
      exact hf
    rw [abs_of_neg (neg_pos.mp (show 0 < -e.toBasis.det f from hp hf))]
    exact hf
  have he : B = reflect 0 ⁻¹' A := by
    ext f
    change -e.toBasis.det f ∈ S ↔ e.toBasis.det (reflect 0 f) ∈ S
    rw [det_reflect]
  have hb : μ.real B = μ.real A := by
    rw [he]
    exact (preserving (E := E) (0 : Fin n)).measureReal_preimage hA.nullMeasurableSet
  rw [hu, measureReal_union hab hB]
  change μ.real A = (μ.real A + μ.real B) / 2
  rw [hb]
  ring


/-- This step is needed even if the target band includes log-coordinate zero. -/
theorem ae_det_ne_zero :
    ∀ᵐ f ∂(Measure.pi (fun _ : Fin n => uniformBall E)), e.toBasis.det f ≠ 0 := by
  have hd : finrank ℝ E = n := by rw [finrank_eq_card_basis e.toBasis, Fintype.card_fin]
  filter_upwards [WindowGeneric.iid (n := n) hd.ge (WindowBetaProduct.ac (E := E))] with f hf
  let B := basisOfLinearIndependentOfCardEqFinrank hf (by rw [Fintype.card_fin, hd])
  have hB : ⇑B = f := coe_basisOfLinearIndependentOfCardEqFinrank hf _
  exact hB ▸ (e.toBasis.isUnit_det B).ne_zero

variable {a b : ℝ}

/-- A band open on the left becomes a log band open on the right. -/
theorem ioc (ha : 0 < a) (hab : a < b) :
    (Measure.pi (fun _ : Fin n => uniformBall E)).real {f | e.toBasis.det f ∈ Ioc a b} =
    (Measure.pi (fun _ : Fin n => uniformBall E)).real
      {f | -Real.log ((e.toBasis.det f)^2) ∈ Ico (-2 * Real.log b) (-2 * Real.log a)} / 2 := by
  rw [positive_half (S := Ioc a b) e measurableSet_Ioc (fun _ hx => ha.trans hx.1)]
  congr 1
  apply measureReal_congr
  filter_upwards [ae_det_ne_zero e] with f hf
  exact propext (abs_ioc_iff ha hab hf)

/-- A band open on the right becomes a log band open on the left. -/
theorem ico (ha : 0 < a) (hab : a < b) :
    (Measure.pi (fun _ : Fin n => uniformBall E)).real {f | e.toBasis.det f ∈ Ico a b} =
    (Measure.pi (fun _ : Fin n => uniformBall E)).real
      {f | -Real.log ((e.toBasis.det f)^2) ∈ Ioc (-2 * Real.log b) (-2 * Real.log a)} / 2 := by
  rw [positive_half (S := Ico a b) e measurableSet_Ico (fun _ hx => ha.trans_le hx.1)]
  congr 1
  apply measureReal_congr
  filter_upwards [ae_det_ne_zero e] with f hf
  exact propext (abs_ico_iff ha hab hf)

end
end GrossCrossings.Directional.HaarBand
