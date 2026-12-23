import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import GrossCrossings.Directional.SignFiberEdgeConstant

/-!
# Chord moments of a compact convex planar body

The law of two independent uniform points is implemented by the integral on
the product of the body with itself, divided by the square of its area.
Shrinking the body towards each endpoint of a diameter proves a universal
lower bound without central symmetry. For a symmetric body the matching
comparison from above is with the integral on its circumscribed disk.
-/

noncomputable section

namespace GrossCrossings.Directional.SignFiberChordBounds

open MeasureTheory Set AffineMap

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def chordMoment (K : Set Plane) (D : ℝ) (r : ℕ) : ℝ :=
  (∫ p in K ×ˢ K, (dist p.1 p.2 / D) ^ (r - 3) ∂(volume.prod volume)) /
    volume.real K ^ 2

def remainder (K : Set Plane) (D : ℝ) (r : ℕ) : ℝ :=
  ((r : ℝ) * (r - 1) / (2 * (r - 3))) * chordMoment K D r

variable {K : Set Plane}

private theorem endpoints {E : Type*} [MetricSpace E] [MeasurableSpace E]
    {μ : Measure E} [NullSingletonClass μ] {S : Set E} (hK : IsCompact S)
    (ha : 0 < μ.real S) :
    0 < Metric.diam S ∧ ∃ x ∈ S, ∃ y ∈ S, dist x y = Metric.diam S := by
  have hn : S.Nontrivial := by
    by_contra he
    have hs : S.Subsingleton := not_nontrivial_iff.mp he
    simp [Measure.real, hs.measure_zero μ] at ha
  obtain ⟨p, hp, hmax⟩ := (hK.prod hK).exists_isMaxOn (hn.nonempty.prod hn.nonempty)
    continuous_dist.continuousOn
  refine ⟨Metric.diam_pos hn hK.isBounded, p.1, hp.1, p.2, hp.2, ?_⟩
  exact le_antisymm (Metric.dist_le_diam_of_mem hK.isBounded hp.1 hp.2)
    (Metric.diam_le_of_forall_dist_le dist_nonneg
      (fun a ha b hb => hmax (show (a, b) ∈ S ×ˢ S from ⟨ha, hb⟩)))

private theorem scaled_area (K : Set Plane) (x : Plane) (t : ℝ) :
    volume.real (homothety x t '' K) = t ^ 2 * volume.real K := by
  rw [Measure.real, Measure.addHaar_image_homothety, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  simp [Plane, abs_of_nonneg (sq_nonneg t), Measure.real]

private theorem power_floor {r : ℕ} (hr : 3 < r) :
    Real.exp (-2) ≤ (1 - 2 / (r : ℝ)) ^ (r - 3) := by
  have h : (3 : ℝ) < r := by exact_mod_cast hr
  have hr₀ : 0 < (r : ℝ) := by linarith
  have hr₂ : 0 < (r : ℝ) - 2 := by linarith
  have hs : Real.exp (-(2 / ((r : ℝ) - 2))) ≤ 1 - 2 / (r : ℝ) := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have h₁ := Real.add_one_le_exp (2 / ((r : ℝ) - 2))
    have h₂ : 0 ≤ 1 - 2 / (r : ℝ) := sub_nonneg.mpr ((div_le_one hr₀).mpr (by linarith))
    calc
      1 = (2 / ((r : ℝ) - 2) + 1) * (1 - 2 / (r : ℝ)) := by field_simp; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right h₁ h₂).trans_eq (mul_comm _ _)
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hs (r - 3))
  rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_sub hr.le]
  push_cast
  field_simp
  linarith

private theorem shrunk {x : Plane} (hK : IsCompact K) (hc : Convex ℝ K)
    (hx : x ∈ K) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    homothety x t '' K ⊆ K ∧
      ∀ y ∈ homothety x t '' K, dist x y ≤ t * Metric.diam K := by
  constructor
  · rintro _ ⟨a, ha, rfl⟩
    rw [homothety_eq_lineMap]
    exact hc.lineMap_mem hx ha ht
  · rintro _ ⟨a, ha, rfl⟩
    rw [dist_center_homothety, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hK.isBounded hx ha) ht.1

private theorem rectangle {A B : Set Plane} (hK : IsCompact K)
    (hA : IsCompact A) (hB : IsCompact B) (ha : A ⊆ K) (hb : B ⊆ K)
    {f : Plane × Plane → ℝ} (hf : Continuous f) (hn : ∀ p, 0 ≤ f p)
    {c : ℝ} (hl : ∀ a ∈ A, ∀ b ∈ B, c ≤ f (a, b)) :
    volume.real A * volume.real B * c ≤ ∫ p in K ×ˢ K, f p ∂(volume.prod volume) := by
  have hi : IntegrableOn f (K ×ˢ K) (volume.prod volume) :=
    hf.continuousOn.integrableOn_compact (hK.prod hK)
  have hs := Set.prod_mono ha hb
  have hp := hA.prod hB
  have h : (∫ _p in A ×ˢ B, c ∂(volume.prod volume)) ≤
      ∫ p in A ×ˢ B, f p ∂(volume.prod volume) :=
    setIntegral_mono_on (integrableOn_const hp.measure_ne_top) (hi.mono_set hs)
      hp.measurableSet (fun p h => hl p.1 h.1 p.2 h.2)
  rw [setIntegral_const, measureReal_prod_prod, smul_eq_mul] at h
  exact le_trans h (setIntegral_mono_set hi (Filter.Eventually.of_forall hn) hs.eventuallyLE)

set_option maxHeartbeats 600000 in
/-- The copies of ratio 1/r at opposite ends jointly have probability r⁻⁴. -/
theorem chordMoment_lower {r : ℕ} (hr : 3 < r) (hK : IsCompact K)
    (hc : Convex ℝ K) (ha : 0 < volume.real K) :
    Real.exp (-2) / (r : ℝ) ^ 4 ≤ chordMoment K (Metric.diam K) r := by
  obtain ⟨hd, x, hx, y, hy, hxy⟩ := endpoints hK ha
  have h : (3 : ℝ) < r := by exact_mod_cast hr
  have hr₀ : 0 < (r : ℝ) := by linarith
  let t := 1 / (r : ℝ)
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨by unfold t; positivity, (div_le_one hr₀).mpr (by linarith)⟩
  obtain ⟨hA, hxA⟩ := shrunk hK hc hx ht
  obtain ⟨hB, hyB⟩ := shrunk hK hc hy ht
  let f := fun p : Plane × Plane => (dist p.1 p.2 / Metric.diam K) ^ (r - 3)
  have hf : Continuous f := (continuous_dist.div_const _).pow _
  have hn : ∀ p, 0 ≤ f p := fun p => pow_nonneg (div_nonneg dist_nonneg hd.le) _
  have hl : ∀ a ∈ homothety x t '' K, ∀ b ∈ homothety y t '' K,
      Real.exp (-2) ≤ f (a, b) := by
    intro a h₁ b h₂
    refine (power_floor hr).trans (pow_le_pow_left₀ ?_ ?_ (r - 3))
    · exact sub_nonneg.mpr ((div_le_one hr₀).mpr (by linarith))
    · rw [le_div_iff₀ hd]
      have htri := dist_triangle4 x a b y
      rw [hxy, dist_comm b y] at htri
      rw [show 2 / (r : ℝ) = 2 * t by unfold t; ring]
      dsimp
      linarith [hxA a h₁, hyB b h₂]
  have hh := rectangle hK (hK.image (homothety_continuous _ _))
    (hK.image (homothety_continuous _ _)) hA hB hf hn hl
  rw [scaled_area, scaled_area] at hh
  unfold chordMoment
  rw [le_div_iff₀ (by positivity : 0 < volume.real K ^ 2)]
  refine le_trans (le_of_eq ?_) hh
  unfold t
  ring

/-- A shape-independent lower bound for the scaled chord moment. -/
theorem remainder_lower {r : ℕ} (hr : 3 < r) (hK : IsCompact K)
    (hc : Convex ℝ K) (ha : 0 < volume.real K) :
    Real.exp (-2) / (2 * (r : ℝ) ^ 3) ≤ remainder K (Metric.diam K) r := by
  have h : (3 : ℝ) < r := by exact_mod_cast hr
  have hr₀ : 0 < (r : ℝ) := by linarith
  have hr₁ : 0 < (r : ℝ) - 1 := by linarith
  have hr₃ : 0 < (r : ℝ) - 3 := by linarith
  unfold remainder
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (chordMoment_lower hr hK hc ha)
    (by positivity : 0 ≤ (r : ℝ) * (r - 1) / (2 * (r - 3))))
  field_simp
  linarith [Real.exp_pos (-2)]

/-- The disk at the origin with a prescribed diameter. -/
def disk (D : ℝ) : Set Plane := Metric.closedBall 0 (D / 2)

/-- Central symmetry is used only to enclose the set in a disk of the same diameter. -/
theorem subset_disk (hK : IsCompact K) (hs : ∀ x ∈ K, -x ∈ K) :
    K ⊆ disk (Metric.diam K) := by
  intro x hx
  have h := Metric.dist_le_diam_of_mem hK.isBounded hx (hs x hx)
  rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ x, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  rw [disk, Metric.mem_closedBall, dist_zero_right]
  linarith

/-- Comparison of the two normalized chord integrals, keeping both area factors. -/
theorem remainder_le_disk {r : ℕ} (hr : 3 < r) (hK : IsCompact K)
    (hs : ∀ x ∈ K, -x ∈ K) (ha : 0 < volume.real K) :
    remainder K (Metric.diam K) r ≤
      (volume.real (disk (Metric.diam K)) / volume.real K) ^ 2 *
        remainder (disk (Metric.diam K)) (Metric.diam K) r := by
  have h : (3 : ℝ) < r := by exact_mod_cast hr
  have hr₀ : 0 < (r : ℝ) := by linarith
  have hr₁ : 0 < (r : ℝ) - 1 := by linarith
  have hr₃ : 0 < (r : ℝ) - 3 := by linarith
  let D := Metric.diam K
  have hd : 0 < D := (endpoints hK ha).1
  have hB : IsCompact (disk D) := isCompact_closedBall _ _
  have hKB : K ⊆ disk D := subset_disk hK hs
  have hb : 0 < volume.real (disk D) := ha.trans_le (measureReal_mono hKB hB.measure_ne_top)
  let f := fun p : Plane × Plane => (dist p.1 p.2 / D) ^ (r - 3)
  have hf : Continuous f := (continuous_dist.div_const _).pow _
  have hn : ∀ p, 0 ≤ f p := fun p => pow_nonneg (div_nonneg dist_nonneg hd.le) _
  have hi : IntegrableOn f (disk D ×ˢ disk D) (volume.prod volume) :=
    hf.continuousOn.integrableOn_compact (hB.prod hB)
  have hm := setIntegral_mono_set hi (Filter.Eventually.of_forall hn)
    (Set.prod_mono hKB hKB).eventuallyLE
  unfold remainder chordMoment
  refine le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hm (sq_nonneg (volume.real K)))
    (by positivity : 0 ≤ (r : ℝ) * (r - 1) / (2 * (r - 3)))) (le_of_eq ?_)
  change _ = (volume.real (disk D) / volume.real K) ^ 2 *
    ((r : ℝ) * (r - 1) / (2 * (r - 3)) *
      ((∫ p in disk D ×ˢ disk D, f p ∂(volume.prod volume)) / volume.real (disk D) ^ 2))
  field_simp

open Filter Real Topology
open scoped Real Interval

/-- The disk change-of-variables identity is the only geometric input to
the rate below. It refers to the normalized moment of two uniform points. -/
def DiskChordIdentity (D : ℝ) : Prop :=
  ∀ r : ℕ, 3 < r → chordMoment (disk D) D r =
    2 * (∫ y in (-1 : ℝ)..1, SignFiberClipped.width y ^ r) /
      (π * (r : ℝ) * (r - 1) * 2 ^ (r - 3))

/-- Identification of the disk remainder with the previously evaluated edge integral. -/
theorem disk_remainder {r : ℕ} (hr : 3 < r) {D : ℝ} (h : DiskChordIdentity D) :
    remainder (disk D) D r = (r : ℝ) / ((r : ℝ) - 3) - SignFiberClipped.K r 2 := by
  have h₀ : (3 : ℝ) < r := by exact_mod_cast hr
  have hr₀ : 0 < (r : ℝ) := by linarith
  have hr₁ : 0 < (r : ℝ) - 1 := by linarith
  have hr₃ : 0 < (r : ℝ) - 3 := by linarith
  rw [remainder, h r hr, SignFiberBeyond.K_tail_integral hr le_rfl]
  field_simp

/-- Conditional upper bound of order r^(-3/2) with the explicit squared density ratio. -/
theorem remainder_upper_of_disk_identity (hK : IsCompact K)
    (hs : ∀ x ∈ K, -x ∈ K) (ha : 0 < volume.real K)
    (h : DiskChordIdentity (Metric.diam K)) :
    ∀ᶠ r : ℕ in atTop, remainder K (Metric.diam K) r ≤
      (volume.real (disk (Metric.diam K)) / volume.real K) ^ 2 *
        ((8 * √(2 / π) + 1) / ((r : ℝ) * √(r : ℝ))) := by
  have hb := SignFiberEdgeConstant.edge_constant.eventually
    (gt_mem_nhds (show 8 * √(2 / π) < 8 * √(2 / π) + 1 by linarith))
  filter_upwards [hb, eventually_gt_atTop 3] with r hu hr
  have hr₀ : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  refine (remainder_le_disk hr hK hs ha).trans
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [disk_remainder hr h, le_div_iff₀ (by positivity : 0 < (r : ℝ) * √(r : ℝ)), mul_comm]
  exact le_of_lt hu

end GrossCrossings.Directional.SignFiberChordBounds
