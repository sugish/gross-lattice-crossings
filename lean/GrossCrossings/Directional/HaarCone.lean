import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Cone measure on oriented determinant-one frames

All frame measures live on the ambient product space. A vertical sector
uses a half-open interval in the determinant, with the angular coordinate
given by normalization to determinant one.
-/

namespace GrossCrossings.Directional.HaarCone

open MeasureTheory Module Set
open scoped ENNReal Pointwise

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (e : OrthonormalBasis (Fin n) ℝ E)

/-- The signed determinant in the chosen orthonormal basis. -/
def D (f : Fin n → E) : ℝ := e.toBasis.det f

/-- The angular coordinate, used on positive-determinant frames. -/
def normal (f : Fin n → E) : Fin n → E := (D e f) ^ (-(n : ℝ)⁻¹) • f

/-- Sector in determinant coordinates. -/
def sector (a b : ℝ) (S : Set (Fin n → E)) : Set (Fin n → E) :=
  {f | a < D e f ∧ D e f ≤ b ∧ normal e f ∈ S}

theorem D_smul (r : ℝ) (f : Fin n → E) : D e (r • f) = r ^ n * D e f := by
  change e.toBasis.det (fun i => r • f i) = _
  rw [AlternatingMap.map_smul_univ, smul_eq_mul]
  simp [D]

theorem D_normal (hn : 0 < n) {f : Fin n → E} (hf : 0 < D e f) :
    D e (normal e f) = 1 := by
  rw [normal, D_smul, Real.rpow_neg hf.le, inv_pow,
    Real.rpow_inv_natCast_pow hf.le hn.ne', inv_mul_cancel₀ hf.ne']

theorem normal_one {f : Fin n → E} (hf : D e f = 1) : normal e f = f := by
  rw [normal, hf, Real.one_rpow, one_smul]

theorem normal_smul (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    {f : Fin n → E} (hf : 0 < D e f) : normal e (r • f) = normal e f := by
  rw [normal, D_smul, Real.mul_rpow (pow_nonneg hr.le _) hf.le,
    Real.rpow_neg (pow_nonneg hr.le _), Real.pow_rpow_inv_natCast hr.le hn.ne',
    smul_smul, mul_comm r⁻¹, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one, normal]

variable [FiniteDimensional ℝ E]

theorem continuous_D : Continuous (D e) := by
  change Continuous (fun f => (e.toBasis.toMatrix f).det)
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  exact (e.toBasis.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)

variable [MeasurableSpace E] [BorelSpace E]

theorem measurable_normal : Measurable (normal e) :=
  ((continuous_D e).measurable.pow_const _).smul measurable_id

theorem measurable_sector (a b : ℝ) {S : Set (Fin n → E)} (hS : MeasurableSet S) :
    MeasurableSet (sector e a b S) :=
  (measurableSet_lt measurable_const (continuous_D e).measurable).inter
    ((measurableSet_le (continuous_D e).measurable measurable_const).inter
      (hS.preimage (measurable_normal e)))

/-- Normalized cone measure on determinant-one frames, in ambient coordinates. -/
def surface : Measure (Fin n → E) :=
  (n : ℝ≥0∞) • Measure.map (normal e) (volume.restrict {f | 0 < D e f ∧ D e f ≤ 1})

theorem surface_apply {S : Set (Fin n → E)} (hS : MeasurableSet S) :
    surface e S = (n : ℝ≥0∞) * volume (sector e 0 1 S) := by
  rw [surface, Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_normal e) hS,
    Measure.restrict_apply (hS.preimage (measurable_normal e))]
  congr 2
  ext f
  simp only [Set.mem_inter_iff, Set.mem_preimage, sector, Set.mem_ofPred_eq]
  tauto

theorem ae_D_one (hn : 0 < n) : ∀ᵐ f ∂surface e, D e f = 1 := by
  have hm : MeasurableSet {f | ¬ D e f = 1} :=
    (measurableSet_eq_fun (continuous_D e).measurable (measurable_const (a := (1:ℝ)))).compl
  rw [ae_iff, surface_apply e hm]
  have hem : sector e 0 1 {f | ¬ D e f = 1} = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro f ⟨hf,_,hne⟩
    exact hne (D_normal e hn hf)
  rw [hem, measure_empty, mul_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem smul_sector (hn : 0 < n) {t : ℝ} (ht : 0 < t) (S : Set (Fin n → E)) :
    t • sector e 0 1 S = sector e 0 (t^n) S := by
  ext f
  constructor
  · rintro ⟨g,⟨hg,hg',h⟩,rfl⟩
    have hd := pow_pos ht n
    exact ⟨by rw [D_smul]; exact mul_pos hd hg,
      by rw [D_smul]; exact mul_le_of_le_one_right hd.le hg',
      by rw [normal_smul e hn ht hg]; exact h⟩
  · rintro ⟨hf,hf',h⟩
    refine ⟨t⁻¹ • f, ⟨?_,?_,?_⟩, smul_inv_smul₀ ht.ne' f⟩
    · rw [D_smul]
      exact mul_pos (pow_pos (inv_pos.mpr ht) _) hf
    · rw [D_smul, inv_pow, inv_mul_le_iff₀ (pow_pos ht n), mul_one]
      exact hf'
    · rw [normal_smul e hn (inv_pos.mpr ht) hf]
      exact h

/-- The determinant scales to degree n, the ambient volume to degree n². -/
theorem volume_cone (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) (S : Set (Fin n → E)) :
    volume (sector e 0 r S) = ENNReal.ofReal (r^n) * volume (sector e 0 1 S) := by
  rcases hr.eq_or_lt with h | h
  · subst r
    have he : sector e 0 0 S = ∅ := by
      exact Set.eq_empty_of_forall_notMem fun f hf => hf.1.not_ge hf.2.1
    rw [he, measure_empty, zero_pow hn.ne', ENNReal.ofReal_zero, zero_mul]
  let t := r ^ (n : ℝ)⁻¹
  have ht : 0 < t := Real.rpow_pos_of_pos h _
  have ht' : t^n = r := Real.rpow_inv_natCast_pow h.le hn.ne'
  have he := smul_sector e hn ht S
  rw [ht'] at he
  have hd : finrank ℝ E = n := by
    rw [finrank_eq_card_basis e.toBasis, Fintype.card_fin]
  have hd' : finrank ℝ (Fin n → E) = n * n := by
    rw [finrank_pi_fintype]
    simp [hd]
  rw [← he, Measure.addHaar_smul_of_nonneg volume ht.le, hd', pow_mul, ht']

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_le_normal {f : Fin n → E} (hf : 0 < D e f) (hu : D e f ≤ 1) :
    ‖f‖ ≤ ‖normal e f‖ := by
  have h₁ := Real.rpow_le_one hf.le hu (inv_nonneg.mpr (Nat.cast_nonneg n))
  have h₂ : 0 < D e f ^ (n : ℝ)⁻¹ := Real.rpow_pos_of_pos hf _
  rw [normal, norm_smul, Real.norm_eq_abs, Real.rpow_neg hf.le, abs_of_pos (inv_pos.mpr h₂)]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_inv₀ h₂ |>.mpr h₁)

theorem cone_lt_top {S : Set (Fin n → E)} {R : ℝ} (hS : ∀ f ∈ S, ‖f‖ ≤ R) :
    volume (sector e 0 1 S) < ∞ := by
  refine lt_of_le_of_lt ?_ (show volume (Metric.closedBall (0 : Fin n → E) R) < ∞
    from measure_closedBall_lt_top)
  apply measure_mono
  rintro f ⟨hf,hu,hs⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_normal e hf hu).trans (hS _ hs)

theorem surface_lt_top {S : Set (Fin n → E)} {R : ℝ} (hS : ∀ f ∈ S, ‖f‖ ≤ R) :
    surface e S < ∞ := by
  apply lt_of_le_of_lt (measure_mono (t := Metric.closedBall (0 : Fin n → E) R) ?_)
  · rw [surface_apply e measurableSet_closedBall]
    exact ENNReal.mul_lt_top (by simp) (cone_lt_top e (R := R)
      (fun f hf => by simpa only [Metric.mem_closedBall, dist_zero_right] using hf))
  · intro f hf
    simpa only [Metric.mem_closedBall, dist_zero_right] using hS f hf

theorem surface_columns_lt_top (b : ℝ) :
    surface e {f | ∀ i, ‖f i‖ ≤ b} < ∞ := by
  apply surface_lt_top e (R := max b 0)
  intro f hf
  exact (pi_norm_le_iff_of_nonneg (le_max_right b 0)).mpr
    fun i => (hf i).trans (le_max_left _ _)

private theorem bounded_sector (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {S : Set (Fin n → E)} (hS : MeasurableSet S) {R : ℝ} (hR : ∀ f ∈ S, ‖f‖ ≤ R) :
    volume (sector e a b S) = ENNReal.ofReal ((b^n - a^n) / n) * surface e S := by
  have hsub : sector e 0 a S ⊆ sector e 0 b S :=
    fun _ hf => ⟨hf.1,hf.2.1.trans hab,hf.2.2⟩
  have hs : sector e a b S = sector e 0 b S \ sector e 0 a S := by
    ext f
    constructor
    · rintro ⟨hf,hf',hm⟩
      exact ⟨⟨ha.trans_lt hf,hf',hm⟩,fun h => hf.not_ge h.2.1⟩
    · rintro ⟨⟨hf,hf',hm⟩,hn'⟩
      exact ⟨lt_of_not_ge fun h => hn' ⟨hf,h,hm⟩,hf',hm⟩
  have hc := cone_lt_top e hR
  have hf : volume (sector e 0 a S) ≠ ∞ := by
    rw [volume_cone e hn ha]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc).ne
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  have hne : (n:ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  rw [hs, measure_sdiff hsub (measurable_sector e 0 a hS).nullMeasurableSet hf,
    volume_cone e hn (ha.trans hab), volume_cone e hn ha, surface_apply e hS,
    ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast, ← mul_assoc,
    ENNReal.div_mul_cancel hne (by simp), ENNReal.ofReal_sub _ (pow_nonneg ha _),
    ENNReal.sub_mul (fun _ _ => hc.ne)]

/-- An arbitrary Borel angular set is allowed, even of infinite surface
measure. Truncate first, so the proof never subtracts infinite volumes. -/
theorem volume_sector (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {S : Set (Fin n → E)} (hS : MeasurableSet S) :
    volume (sector e a b S) = ENNReal.ofReal ((b^n - a^n) / n) * surface e S := by
  let T : ℕ → Set (Fin n → E) := fun m => S ∩ Metric.closedBall 0 (m : ℝ)
  have hm : Monotone T := by
    intro i j hij
    have h : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    intro f hf
    exact ⟨hf.1, (show dist f 0 ≤ (i:ℝ) from hf.2).trans h⟩
  have hu : S = ⋃ m, T m := by
    ext f
    constructor
    · intro hf
      obtain ⟨m,hm'⟩ := exists_nat_gt ‖f‖
      exact Set.mem_iUnion.mpr ⟨m,hf,by rw [Metric.mem_closedBall,dist_zero_right]; exact hm'.le⟩
    · intro hf
      obtain ⟨m,h⟩ := Set.mem_iUnion.mp hf
      exact h.1
  have hmon : Monotone (fun m => sector e a b (T m)) := by
    intro i j hij f hf
    exact ⟨hf.1,hf.2.1,hm hij hf.2.2⟩
  have hun : sector e a b S = ⋃ m, sector e a b (T m) := by
    ext f
    constructor
    · rintro ⟨hf,hf',h⟩
      rw [hu] at h
      obtain ⟨m,ht⟩ := Set.mem_iUnion.mp h
      exact Set.mem_iUnion.mpr ⟨m,hf,hf',ht⟩
    · intro hf
      obtain ⟨m,h⟩ := Set.mem_iUnion.mp hf
      exact ⟨h.1,h.2.1,h.2.2.1⟩
  rw [hun, hmon.measure_iUnion, hu, hm.measure_iUnion, ENNReal.mul_iSup]
  apply iSup_congr
  intro m
  refine bounded_sector e hn ha hab (hS.inter measurableSet_closedBall) (R := (m:ℝ)) ?_
  intro f hf
  simpa only [Metric.mem_closedBall, dist_zero_right] using hf.2

end
end GrossCrossings.Directional.HaarCone
