import GrossCrossings.Directional.SignFiberDyadicThreshold

/-!
# The closed vertical arc of a horizontal threshold

Write h for us and z for s/u. For a positive threshold t, a section
passes precisely on a closed vertical arc when t*z ≤ 2. At equality
the arc consists of the origin. Above two the arc is empty, even if
the sampled vertical coordinate has an atom at zero.
-/

namespace GrossCrossings.Directional.SignFiberGateArc

open MeasureTheory Real Set SignFiberArc SignFiberClipped SignFiberDyadicThreshold
  SignFiberVerticalPartial

noncomputable section

variable {t h z : ℝ}

/-- Test the positive horizontal threshold after the vertical pass. -/
theorem pass_iff (hh : 0 < h) (hz : 0 < z) (ht : 0 < t) (ht' : t ≤ 1) (v : ℝ) :
    (|v| ≤ h ∧ t ≤ min 1 (width (v / h) / z)) ↔
      t * z ≤ 2 ∧ |v| ≤ h * √(1 - t ^ 2 * z ^ 2 / 4) := by
  have he : t ≤ min 1 (width (v / h) / z) ↔
      (v / h) ^ 2 ≤ 1 - t ^ 2 * z ^ 2 / 4 := by
    rw [le_min_iff, and_iff_right ht', le_div_iff₀ hz, width, mul_comm (2 : ℝ),
      ← div_le_iff₀ (by norm_num : (0 : ℝ) < 2), Real.le_sqrt' (by positivity)]
    constructor <;> intro hp <;> linarith
  have ha : √(1 - t ^ 2 * z ^ 2 / 4) ≤ 1 :=
    Real.sqrt_le_one.mpr (sub_le_self _ (by positivity))
  have hs (hv : 0 ≤ 1 - t ^ 2 * z ^ 2 / 4) :
      |v| ≤ h * √(1 - t ^ 2 * z ^ 2 / 4) ↔ (v / h) ^ 2 ≤ 1 - t ^ 2 * z ^ 2 / 4 := by
    rw [← div_le_iff₀' hh, Real.le_sqrt (by positivity) hv, div_pow, sq_abs, div_pow]
  rw [he]
  constructor
  · rintro ⟨_, hv⟩
    have h0 := le_trans (sq_nonneg _) hv
    exact ⟨by nlinarith [sq_nonneg (t * z - 2)], (hs h0).mpr hv⟩
  · rintro ⟨htz, hv⟩
    have h0 : 0 ≤ 1 - t ^ 2 * z ^ 2 / 4 := by
      have hsq := pow_le_pow_left₀ (mul_pos ht hz).le htz 2
      rw [mul_pow] at hsq
      linarith
    exact ⟨hv.trans (mul_le_of_le_one_right hh.le ha), (hs h0).mp hv⟩

/-- At the diameter a possible atom at the origin is included. -/
theorem pass_at_two (hh : 0 < h) (hz : 0 < z) (ht : 0 < t) (ht' : t ≤ 1)
    (he : t * z = 2) :
    {v : ℝ | |v| ≤ h ∧ t ≤ min 1 (width (v / h) / z)} = {0} := by
  ext v
  rw [mem_ofPred_eq, pass_iff hh hz ht ht', ← mul_pow, he]
  norm_num

/-- Above the diameter no vertical coordinate can pass. -/
theorem pass_above_two (hh : 0 < h) (hz : 0 < z) (ht : 0 < t) (ht' : t ≤ 1)
    (he : 2 < t * z) :
    {v : ℝ | |v| ≤ h ∧ t ≤ min 1 (width (v / h) / z)} = ∅ := by
  ext v
  simp only [mem_ofPred_eq, pass_iff hh hz ht ht', not_le.mpr he, false_and,
    notMem_empty]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {v : Ω → ℝ} {Δ : ℝ}

/-- A closed-arc discrepancy bound controls the threshold event, including
its exact endpoint. No continuity of the sampled distribution is needed. -/
theorem pass_bound (hh : 0 < h) (hz : 0 < z) (ht : 0 < t) (ht' : t ≤ 1)
    (hd : ArcBound μ v h Δ) :
    |μ.real {x | |v x| ≤ h ∧ t ≤ min 1 (width (v x / h) / z)} -
      2 * h * √(1 - t ^ 2 * z ^ 2 / 4)| ≤ Δ := by
  simp only [pass_iff hh hz ht ht']
  by_cases he : t * z ≤ 2
  · simp only [he, true_and, mul_assoc]
    exact hd _ ⟨by positivity, mul_le_of_le_one_right hh.le
      (Real.sqrt_le_one.mpr (sub_le_self _ (by positivity)))⟩
  · have h0 : 1 - t ^ 2 * z ^ 2 / 4 ≤ 0 := by
      have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (le_of_not_ge he) 2
      rw [mul_pow] at hsq
      linarith
    have hΔ := (abs_nonneg _).trans (hd 0 ⟨le_rfl, hh.le⟩)
    simpa [he, Real.sqrt_eq_zero_of_nonpos h0] using hΔ

/-- Integral form for nonnegative representatives such as the circle norm. -/
theorem integral_gate (hv : Measurable v) (hn : ∀ x, 0 ≤ v x)
    (hh : 0 < h) (hz : 0 < z) (ht : 0 < t) (ht' : t ≤ 1)
    (hd : ArcBound μ v h Δ) :
    |(∫ x, (if v x ≤ h then gate t (min 1 (width (v x / h) / z)) else 0) ∂μ) -
      2 * h * √(1 - t ^ 2 * z ^ 2 / 4)| ≤ Δ := by
  let S := {x | |v x| ≤ h ∧ t ≤ min 1 (width (v x / h) / z)}
  have hm : MeasurableSet S := by
    have hf : Measurable (fun x => min 1 (width (v x / h) / z)) := by
      unfold width
      fun_prop
    have hab : Measurable (fun x => |v x|) := by simpa only [Real.norm_eq_abs] using hv.norm
    exact (measurableSet_le hab measurable_const).inter (measurableSet_le measurable_const hf)
  have he : (fun x => if v x ≤ h then gate t (min 1 (width (v x / h) / z)) else 0) =
      S.indicator (1 : Ω → ℝ) := by
    funext x
    simp [S, Set.indicator, gate, abs_of_nonneg (hn x), ite_and]
  rw [he]
  have hi : integral μ (S.indicator (1 : Ω → ℝ)) = μ.real S := integral_indicator_one hm
  rw [hi]
  exact pass_bound hh hz ht ht' hd

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The retained external tuples give a concrete discrepancy bound for
each sign row, with arbitrary translated vertical origin. -/
theorem sample_gate (N : ι → ℕ) (hN : ∀ i, 3 ≤ N i)
    (hc : Pairwise (fun i j => (N i).Coprime (N j))) (σ : ι → Bool)
    (b : AddCircle (1 : ℝ)) (hh : 0 < h) (hh' : h ≤ 1 / 2) (hz : 0 < z)
    (ht : 0 < t) (ht' : t ≤ 1) :
    |(∫ x, (if ‖total N σ b x‖ ≤ h then
        gate t (min 1 (width (‖total N σ b x‖ / h) / z)) else 0) ∂sample N) -
        2 * h * √(1 - t ^ 2 * z ^ 2 / 4)| ≤
      4 * 3 ^ Fintype.card ι / √((∏ i, N i : ℕ) : ℝ) :=
  integral_gate (measurable_of_countable _) (fun _ => norm_nonneg _) hh hz ht ht'
    (sample_arcBound N hN hc σ b hh')

end

end GrossCrossings.Directional.SignFiberGateArc
