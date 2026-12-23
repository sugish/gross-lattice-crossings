import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Successive minima of a reduced two-frame in three dimensions

The statements concern the integer span of the frame. Applying them to a
plane section of a larger lattice requires the frame to generate that section.
The first minimum is unique up to sign if the lengths differ. The shortest
vector off the first line is unique up to sign if the angle bound is strict.
-/

namespace GrossCrossings.Directional.ThreeReduced

open scoped RealInnerProductSpace

noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {u v : Space} {m n : ℤ}

/-- A reduced frame of positive first length spans a real plane. -/
theorem independent (hpos : 0 < ‖u‖) (hlen : ‖u‖ ≤ ‖v‖)
    (hred : 2 * |⟪u, v⟫| ≤ ‖u‖ ^ 2) :
    LinearIndependent ℝ ![u, v] := by
  rw [linearIndependent_fin2]
  change v ≠ 0 ∧ ∀ a : ℝ, a • v ≠ u
  refine ⟨norm_pos_iff.mp (hpos.trans_le hlen), ?_⟩
  intro a ha
  have hinner : |⟪u, v⟫| = ‖u‖ * ‖v‖ := by
    rw [← ha, real_inner_smul_left, real_inner_self_eq_norm_sq,
      abs_mul, abs_of_nonneg (sq_nonneg ‖v‖), norm_smul, Real.norm_eq_abs]
    ring
  rw [hinner] at hred
  linarith only [hred, mul_le_mul_of_nonneg_left hlen hpos.le, mul_pos hpos hpos]

private theorem one_le_abs_cast (hm : m ≠ 0) : 1 ≤ |(m : ℝ)| := by
  have h : (1 : ℤ) ≤ |m| := by
    have hp := abs_pos.mpr hm
    omega
  exact_mod_cast h

private theorem pure_le (hpos : 0 < ‖u‖) (hm : m ≠ 0) : ‖u‖ ≤ ‖m • u‖ := by
  rw [norm_zsmul ℝ, Real.norm_eq_abs]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_abs_cast hm) hpos.le

private theorem pure_sign (hpos : 0 < ‖u‖) (hm : m ≠ 0) (hle : ‖m • u‖ ≤ ‖u‖) :
    m = 1 ∨ m = -1 := by
  rw [norm_zsmul ℝ, Real.norm_eq_abs] at hle
  have hr : |(m : ℝ)| ≤ 1 := by
    apply (mul_le_mul_iff_left₀ hpos).mp
    simpa only [one_mul] using hle
  have hi : |m| ≤ (1 : ℤ) := by exact_mod_cast hr
  have hb := abs_le.mp hi
  omega

/-- The slack in the angle condition gives a lower bound for the gap
above the second squared length whenever both coefficients are nonzero. -/
theorem mixed_gap (hlen : ‖u‖ ≤ ‖v‖) (hm : m ≠ 0) (hn : n ≠ 0) :
    ‖v‖ ^ 2 + (‖u‖ ^ 2 - 2 * |⟪u, v⟫|) * |(m : ℝ)| * |(n : ℝ)| ≤
      ‖m • u + n • v‖ ^ 2 := by
  have hu := sq_nonneg ‖u‖
  have huv := (sq_le_sq₀ (norm_nonneg u) (norm_nonneg v)).mpr hlen
  have hnm : 0 ≤ |(m : ℝ)| ^ 2 - 1 := by
    nlinarith only [one_le_abs_cast hm]
  have hnn : 0 ≤ |(n : ℝ)| ^ 2 - 1 := by
    nlinarith only [one_le_abs_cast hn]
  have hv : 0 ≤ 2 * ‖v‖ ^ 2 - ‖u‖ ^ 2 := by linarith only [hu, huv]
  have hc := neg_abs_le ((m : ℝ) * ((n : ℝ) * ⟪u, v⟫))
  rw [abs_mul, abs_mul] at hc
  rw [norm_add_sq_real, norm_zsmul ℝ, norm_zsmul ℝ, Real.norm_eq_abs, Real.norm_eq_abs,
    ← Int.cast_smul_eq_zsmul ℝ m, ← Int.cast_smul_eq_zsmul ℝ n,
    real_inner_smul_left, real_inner_smul_right]
  linarith only [hc, mul_nonneg hu hnm, mul_nonneg hv hnn,
    mul_nonneg hu (sq_nonneg (|(m : ℝ)| - |(n : ℝ)|))]

/-- Any integer combination with nonzero second coordinate has length at least ‖v‖. -/
theorem second_le (hpos : 0 < ‖u‖) (hlen : ‖u‖ ≤ ‖v‖)
    (hred : 2 * |⟪u, v⟫| ≤ ‖u‖ ^ 2) (hn : n ≠ 0) :
    ‖v‖ ≤ ‖m • u + n • v‖ := by
  by_cases hm : m = 0
  · simpa only [hm, zero_smul, zero_add] using pure_le (hpos.trans_le hlen) hn
  apply (sq_le_sq₀ (norm_nonneg v) (norm_nonneg _)).mp
  exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (sub_nonneg.mpr hred)
    (abs_nonneg _)) (abs_nonneg _))).trans (mixed_gap hlen hm hn)

/-- The first length bounds every nontrivial integer combination from below. -/
theorem first_le (hpos : 0 < ‖u‖) (hlen : ‖u‖ ≤ ‖v‖)
    (hred : 2 * |⟪u, v⟫| ≤ ‖u‖ ^ 2) (h : m ≠ 0 ∨ n ≠ 0) :
    ‖u‖ ≤ ‖m • u + n • v‖ := by
  by_cases hn : n = 0
  · have hm : m ≠ 0 := h.resolve_right (not_not.mpr hn)
    simpa only [hn, zero_smul, add_zero] using pure_le hpos hm
  exact hlen.trans (second_le hpos hlen hred hn)

/-- A strict length gap alone singles out the first line and its two signs. -/
theorem first_unique (hpos : 0 < ‖u‖) (hlen : ‖u‖ < ‖v‖)
    (hred : 2 * |⟪u, v⟫| ≤ ‖u‖ ^ 2) (h : m ≠ 0 ∨ n ≠ 0)
    (hle : ‖m • u + n • v‖ ≤ ‖u‖) :
    (m = 1 ∨ m = -1) ∧ n = 0 := by
  have hn : n = 0 := by
    by_contra hn
    exact hlen.not_ge ((second_le hpos hlen.le hred hn).trans hle)
  refine ⟨pure_sign hpos (h.resolve_right (not_not.mpr hn)) ?_, hn⟩
  simpa only [hn, zero_smul, add_zero] using hle

/-- Strict angular reduction alone singles out the two shortest vectors
outside the first line, even if the lengths of the frame coincide. -/
theorem second_unique (hpos : 0 < ‖u‖) (hlen : ‖u‖ ≤ ‖v‖)
    (hred : 2 * |⟪u, v⟫| < ‖u‖ ^ 2) (hn : n ≠ 0)
    (hle : ‖m • u + n • v‖ ≤ ‖v‖) :
    m = 0 ∧ (n = 1 ∨ n = -1) := by
  have hm : m = 0 := by
    by_contra hm
    have hp := mul_pos (mul_pos (sub_pos.mpr hred) (lt_of_lt_of_le zero_lt_one
      (one_le_abs_cast hm))) (lt_of_lt_of_le zero_lt_one (one_le_abs_cast hn))
    have hh := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg v)).mpr hle
    exact (lt_add_of_pos_right _ hp).not_ge ((mixed_gap hlen hm hn).trans hh)
  refine ⟨hm, pure_sign (hpos.trans_le hlen) hn ?_⟩
  simpa only [hm, zero_smul, zero_add] using hle

/-- The lattice generated by the two vectors, with no saturation assumed. -/
def integerPlane (u v : Space) : Set Space := {x | ∃ m n : ℤ, x = m • u + n • v}

/-- Radii of closed balls containing a nonzero lattice vector. -/
def firstRadii (u v : Space) : Set ℝ :=
  {r | ∃ x ∈ integerPlane u v, x ≠ 0 ∧ ‖x‖ ≤ r}

/-- Radii of closed balls containing two real-linearly independent lattice vectors. -/
def secondRadii (u v : Space) : Set ℝ :=
  {r | ∃ x ∈ integerPlane u v, ∃ y ∈ integerPlane u v,
    LinearIndependent ℝ ![x, y] ∧ ‖x‖ ≤ r ∧ ‖y‖ ≤ r}

theorem left_mem (u v : Space) : u ∈ integerPlane u v :=
  ⟨1, 0, by simp⟩

theorem right_mem (u v : Space) : v ∈ integerPlane u v :=
  ⟨0, 1, by simp⟩

private theorem nonzero_coeff (h : m • u + n • v ≠ 0) : m ≠ 0 ∨ n ≠ 0 := by
  by_cases hm : m = 0
  · right
    intro hn
    exact h (by simp [hm, hn])
  exact Or.inl hm

private theorem second_coeff {k l : ℤ}
    (h : LinearIndependent ℝ ![m • u + n • v, k • u + l • v]) : n ≠ 0 ∨ l ≠ 0 := by
  by_cases hn : n = 0
  · right
    intro hl
    rw [hn, hl, zero_smul, add_zero, add_zero, linearIndependent_fin2] at h
    change k • u ≠ 0 ∧ ∀ a : ℝ, a • (k • u) ≠ m • u at h
    have hk : k ≠ 0 := by
      intro hk
      exact h.1 (by simp [hk])
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    apply h.2 ((m : ℝ) / (k : ℝ))
    rw [← Int.cast_smul_eq_zsmul ℝ k, ← Int.cast_smul_eq_zsmul ℝ m,
      smul_smul, div_mul_cancel₀ _ hk']
  exact Or.inl hn

/-- The frame realizes the first and second successive minima of its integer span. -/
theorem successive_minima (hpos : 0 < ‖u‖) (hlen : ‖u‖ ≤ ‖v‖)
    (hred : 2 * |⟪u, v⟫| ≤ ‖u‖ ^ 2) :
    IsLeast (firstRadii u v) ‖u‖ ∧ IsLeast (secondRadii u v) ‖v‖ := by
  constructor
  · refine ⟨⟨u, left_mem u v, norm_pos_iff.mp hpos, le_rfl⟩, ?_⟩
    rintro r ⟨x, ⟨m, n, rfl⟩, hx, hr⟩
    exact (first_le hpos hlen hred (nonzero_coeff hx)).trans hr
  · refine ⟨⟨u, left_mem u v, v, right_mem u v, independent hpos hlen hred,
      hlen, le_rfl⟩, ?_⟩
    rintro r ⟨x, ⟨m, n, rfl⟩, y, ⟨k, l, rfl⟩, hi, hx, hy⟩
    rcases second_coeff hi with hn | hl
    · exact (second_le hpos hlen hred hn).trans hx
    · exact (second_le hpos hlen hred hl).trans hy

/-- Under both strict inequalities the ordered minimizing pairs are exactly
the four sign choices. This direction rules out any further pair. -/
theorem minimizing_pair_signs (hpos : 0 < ‖u‖) (hlen : ‖u‖ < ‖v‖)
    (hred : 2 * |⟪u, v⟫| < ‖u‖ ^ 2)
    {x y : Space} (hx : x ∈ integerPlane u v) (hy : y ∈ integerPlane u v)
    (hi : LinearIndependent ℝ ![x, y]) (hxl : ‖x‖ ≤ ‖u‖) (hyl : ‖y‖ ≤ ‖v‖) :
    (x = u ∨ x = -u) ∧ (y = v ∨ y = -v) := by
  obtain ⟨m, n, rfl⟩ := hx
  obtain ⟨k, l, rfl⟩ := hy
  have hx0 : m • u + n • v ≠ 0 := hi.ne_zero 0
  obtain ⟨hm, hn⟩ := first_unique hpos hlen hred.le (nonzero_coeff hx0) hxl
  have hl := (second_coeff hi).resolve_left (not_not.mpr hn)
  obtain ⟨hk, hl'⟩ := second_unique hpos hlen.le hred hl hyl
  constructor
  · rcases hm with hm | hm <;> simp [hm, hn]
  · rcases hl' with hl' | hl' <;> simp [hk, hl']

/-- Ordered independent pairs within the two successive radius bounds. -/
def minimizingPairs (u v : Space) : Set (Space × Space) :=
  {p | p.1 ∈ integerPlane u v ∧ p.2 ∈ integerPlane u v ∧
    LinearIndependent ℝ ![p.1, p.2] ∧ ‖p.1‖ ≤ ‖u‖ ∧ ‖p.2‖ ≤ ‖v‖}

/-- All four sign choices occur, and there are no others. -/
theorem minimizingPairs_eq (hpos : 0 < ‖u‖) (hlen : ‖u‖ < ‖v‖)
    (hred : 2 * |⟪u, v⟫| < ‖u‖ ^ 2) :
    minimizingPairs u v = ({u, -u} : Set Space) ×ˢ ({v, -v} : Set Space) := by
  ext ⟨x, y⟩
  simp only [minimizingPairs, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hy, hi, hxl, hyl⟩
    exact minimizing_pair_signs hpos hlen hred hx hy hi hxl hyl
  rintro ⟨hx, hy⟩
  have hxn : ‖x‖ = ‖u‖ := by rcases hx with rfl | rfl <;> simp
  have hyn : ‖y‖ = ‖v‖ := by rcases hy with rfl | rfl <;> simp
  have hxy : |⟪x, y⟫| = |⟪u, v⟫| := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp [inner_neg_left, inner_neg_right]
  refine ⟨?_, ?_, independent ?_ ?_ ?_, hxn.le, hyn.le⟩
  · rcases hx with rfl | rfl
    · exact left_mem _ _
    exact ⟨-1, 0, by simp⟩
  · rcases hy with rfl | rfl
    · exact right_mem _ _
    exact ⟨0, -1, by simp⟩
  · exact hpos.trans_eq hxn.symm
  · rw [hxn, hyn]
    exact hlen.le
  · rw [hxy, hxn]
    exact hred.le

private theorem ne_opposite (hpos : 0 < ‖u‖) : u ≠ -u := by
  intro he
  have hh : ⟪u, u⟫ = ⟪-u, u⟫ := congrArg (fun x : Space => ⟪x, u⟫) he
  rw [inner_neg_left, real_inner_self_eq_norm_sq] at hh
  linarith only [hh, mul_pos hpos hpos]

/-- The exact sign multiplicity for strict reduction is four. -/
theorem minimizingPairs_ncard (hpos : 0 < ‖u‖) (hlen : ‖u‖ < ‖v‖)
    (hred : 2 * |⟪u, v⟫| < ‖u‖ ^ 2) :
    (minimizingPairs u v).ncard = 4 := by
  rw [minimizingPairs_eq hpos hlen hred, Set.ncard_prod, Set.ncard_pair (ne_opposite hpos),
    Set.ncard_pair (ne_opposite (hpos.trans hlen))]

end

end GrossCrossings.Directional.ThreeReduced
