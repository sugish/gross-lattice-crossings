import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An upper estimate for closed boxes from six lower estimates

The six disjoint open boxes lie outside the closed box. Their volumes
add to the complementary volume. Only a set inclusion is used for the
arithmetic measure, which may charge faces. Zero widths are allowed.
-/

namespace GrossCrossings.Directional.ThreeBoxComplement

open MeasureTheory Set
open scoped Function

noncomputable section

abbrev Point := ℝ × ℝ × ℝ

structure I where
  lo : ℝ
  hi : ℝ
  h0 : 0 ≤ lo
  hle : lo ≤ hi
  h1 : hi ≤ 1

namespace I

def width (s : I) := s.hi - s.lo

theorem width_nonneg (s : I) : 0 ≤ s.width := sub_nonneg.mpr s.hle

theorem width_le_one (s : I) : s.width ≤ 1 :=
  (sub_le_self _ s.h0).trans s.h1

def full : I := ⟨0, 1, le_rfl, zero_le_one, le_rfl⟩
def lower (s : I) : I := ⟨0, s.lo, le_rfl, s.h0, s.hle.trans s.h1⟩
def upper (s : I) : I := ⟨s.hi, 1, s.h0.trans s.hle, s.h1, le_rfl⟩

end I

structure Box where
  x : I
  y : I
  z : I

namespace Box

variable (B : Box)

def closed : Set Point :=
  Icc B.x.lo B.x.hi ×ˢ (Icc B.y.lo B.y.hi ×ˢ Icc B.z.lo B.z.hi)

def interior : Set Point :=
  Ioo B.x.lo B.x.hi ×ˢ (Ioo B.y.lo B.y.hi ×ˢ Ioo B.z.lo B.z.hi)

def vol : ℝ := B.x.width * B.y.width * B.z.width

theorem vol_nonneg : 0 ≤ B.vol :=
  mul_nonneg (mul_nonneg B.x.width_nonneg B.y.width_nonneg) B.z.width_nonneg

theorem vol_le_one : B.vol ≤ 1 :=
  mul_le_one₀ (mul_le_one₀ B.x.width_le_one B.y.width_nonneg B.y.width_le_one)
    B.z.width_nonneg B.z.width_le_one

theorem measurableSet_interior : MeasurableSet B.interior :=
  measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)

theorem measurableSet_closed : MeasurableSet B.closed :=
  measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

/-- The preceding coordinates are in their interiors. The later
coordinates range over the full open unit interval. -/
def side : Fin 6 → Box
  | 0 => ⟨B.x.lower, I.full, I.full⟩
  | 1 => ⟨B.x.upper, I.full, I.full⟩
  | 2 => ⟨B.x, B.y.lower, I.full⟩
  | 3 => ⟨B.x, B.y.upper, I.full⟩
  | 4 => ⟨B.x, B.y, B.z.lower⟩
  | 5 => ⟨B.x, B.y, B.z.upper⟩

theorem sum_vol : (∑ i, (B.side i).vol) = 1 - B.vol := by
  simp [Fin.sum_univ_succ, vol, side, I.lower, I.upper, I.full, I.width]
  ring

private def tag (p : Point) : Option (Fin 6) :=
  if p.1 < B.x.lo then some 0 else if B.x.hi < p.1 then some 1
  else if p.2.1 < B.y.lo then some 2 else if B.y.hi < p.2.1 then some 3
  else if p.2.2 < B.z.lo then some 4 else if B.z.hi < p.2.2 then some 5
  else none

private theorem tag_closed {p : Point} (h : p ∈ B.closed) : B.tag p = none := by
  simp only [closed, mem_prod, mem_Icc] at h
  simp [tag, not_lt.mpr h.1.1, not_lt.mpr h.1.2, not_lt.mpr h.2.1.1,
    not_lt.mpr h.2.1.2, not_lt.mpr h.2.2.1, not_lt.mpr h.2.2.2]

private theorem tag_side (i : Fin 6) {p : Point} (h : p ∈ (B.side i).interior) :
    B.tag p = some i := by
  fin_cases i <;> simp only [side, interior, I.lower, I.upper, I.full, mem_prod, mem_Ioo] at h
  · simp [tag, h.1.2]
  · simp [tag, h.1.1, (B.x.hle.trans h.1.1.le).not_gt]
  · simp [tag, h.1.1.not_gt, h.1.2.not_gt, h.2.1.2]
  · simp [tag, h.1.1.not_gt, h.1.2.not_gt, h.2.1.1, (B.y.hle.trans h.2.1.1.le).not_gt]
  · simp [tag, h.1.1.not_gt, h.1.2.not_gt, h.2.1.1.not_gt, h.2.1.2.not_gt, h.2.2.2]
  · simp [tag, h.1.1.not_gt, h.1.2.not_gt, h.2.1.1.not_gt, h.2.1.2.not_gt, h.2.2.1,
      (B.z.hle.trans h.2.2.1.le).not_gt]

theorem disjoint_closed (i : Fin 6) : Disjoint B.closed (B.side i).interior := by
  refine Set.disjoint_left.mpr ?_
  intro p hp hq
  have h := (B.tag_closed hp).symm.trans (B.tag_side i hq)
  cases h

theorem disjoint_sides : Pairwise (Disjoint on fun i => (B.side i).interior) := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro p hp hq
  exact hij (Option.some.inj ((B.tag_side i hp).symm.trans (B.tag_side j hq)))

end Box

variable (μ : Measure Point) [IsFiniteMeasure μ] (B : Box)

/-- Faces outside the seven sets may carry positive mass. -/
theorem mass_le_total :
    μ.real B.closed + (∑ i, μ.real (B.side i).interior) ≤ μ.real Set.univ := by
  have hd : Disjoint B.closed (⋃ i, (B.side i).interior) := by
    refine Set.disjoint_left.mpr ?_
    intro p hp hq
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
    exact Set.disjoint_left.mp (B.disjoint_closed i) hp hi
  have hsum := measureReal_iUnion_fintype (μ := μ) B.disjoint_sides
    (fun i => (B.side i).measurableSet_interior)
  rw [← hsum, ← measureReal_union' hd B.measurableSet_closed]
  exact measureReal_mono (Set.subset_univ _)

/-- Six lower tests give the closed-box upper estimate even for atoms. -/
theorem upper (m ε : ℝ)
    (h : ∀ i : Fin 6, m * ((B.side i).vol - ε) ≤ μ.real (B.side i).interior) :
    μ.real B.closed ≤ μ.real Set.univ - m * (1 - B.vol - 6 * ε) := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, B.sum_vol] at hsum
  have hε : (∑ _i : Fin 6, ε) = 6 * ε := by simp
  rw [hε] at hsum
  exact le_sub_iff_add_le.mpr ((add_le_add_right hsum _).trans (mass_le_total μ B))

end

end GrossCrossings.Directional.ThreeBoxComplement
