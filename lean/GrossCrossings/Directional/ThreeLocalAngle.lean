import GrossCrossings.Directional.ThreeMarkPerturb
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# The local angle coordinate and its zero extension

The candidate frames are continuously labelled on the parameter space.
Their strictly reduced regions, with the strict determinant cutoff, are
open. Agreement of the marks on overlaps is the geometric input. No
countability or local finiteness of the index type is needed.

The extension vanishes outside the union, including at points having
only tied candidates. A lattice application must identify the relevant
labels and treat the closed determinant boundary separately.
-/

namespace GrossCrossings.Directional.ThreeLocalAngle

open Set ThreeMarkPerturb
open scoped RealInnerProductSpace

noncomputable section

variable {Ω ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (v w : ι → Ω → E)

/-- The open region of a strict frame below the determinant cutoff. -/
def region (i : ι) : Set Ω :=
  {x | 0 < ‖v i x‖ ∧ ‖v i x‖ < ‖w i x‖ ∧ ‖v i x‖ * ‖w i x‖ ^ 2 < 1 ∧
    2 * |⟪v i x, w i x⟫| < ‖v i x‖ ^ 2}

/-- The only compatibility needed between the candidate frames. -/
def Agree : Prop := ∀ i j x, x ∈ region v w i → x ∈ region v w j →
  mark (v i x) (w i x) = mark (v j x) (w j x)

/-- Evaluate any qualifying candidate and return zero if none qualifies. -/
def U (x : Ω) : ℝ := by
  classical
  exact if h : ∃ i, x ∈ region v w i then mark (v h.choose x) (w h.choose x) else 0

theorem U_eq (h : Agree v w) {i : ι} {x : Ω} (hx : x ∈ region v w i) :
    U v w x = mark (v i x) (w i x) := by
  have he : ∃ j, x ∈ region v w j := ⟨i, hx⟩
  rw [U, dif_pos he]
  exact h _ _ x he.choose_spec hx

theorem U_zero {x : Ω} (hx : x ∉ ⋃ i, region v w i) : U v w x = 0 := by
  rw [U, dif_neg (fun he => hx (mem_iUnion.mpr he))]

theorem U_mem (x : Ω) : U v w x ∈ Ico (0 : ℝ) 1 := by
  unfold U
  split
  · rename_i h
    obtain ⟨hs, _, _, ha⟩ := h.choose_spec
    exact ⟨by unfold mark; positivity, (div_lt_one (pow_pos hs 2)).mpr ha⟩
  · exact ⟨le_rfl, zero_lt_one⟩

variable [TopologicalSpace Ω]

theorem isOpen_region (hv : ∀ i, Continuous (v i)) (hw : ∀ i, Continuous (w i)) (i : ι) :
    IsOpen (region v w i) := by
  have hi : Continuous (fun x => ⟪v i x, w i x⟫) := (hv i).inner (hw i)
  exact (isOpen_lt continuous_const (hv i).norm).inter
    ((isOpen_lt (hv i).norm (hw i).norm).inter
      ((isOpen_lt ((hv i).norm.mul ((hw i).norm.pow 2)) continuous_const).inter
        (isOpen_lt (continuous_const.mul hi.abs) ((hv i).norm.pow 2))))

theorem continuousAt_U (hv : ∀ i, Continuous (v i)) (hw : ∀ i, Continuous (w i))
    (h : Agree v w) {i : ι} {x : Ω} (hx : x ∈ region v w i) :
    ContinuousAt (U v w) x := by
  have hi : Continuous (fun y => ⟪v i y, w i y⟫) := (hv i).inner (hw i)
  have hc : ContinuousAt (fun y => mark (v i y) (w i y)) x :=
    (continuous_const.mul hi.abs).continuousAt.div ((hv i).norm.pow 2).continuousAt
      (pow_pos hx.1 2).ne'
  apply hc.congr_of_eventuallyEq
  filter_upwards [(isOpen_region v w hv hw i).mem_nhds hx] with y hy
  exact U_eq v w h hy

variable [MeasurableSpace Ω] [OpensMeasurableSpace Ω]

/-- Measurability holds even for an uncountable cover by candidate regions. -/
theorem measurable_U (hv : ∀ i, Continuous (v i)) (hw : ∀ i, Continuous (w i))
    (h : Agree v w) : Measurable (U v w) := by
  classical
  let S := ⋃ i, region v w i
  have hs : IsOpen S := isOpen_iUnion (isOpen_region v w hv hw)
  have hc : ContinuousOn (U v w) S := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact (continuousAt_U v w hv hw h hi).continuousWithinAt
  have he : S.piecewise (U v w) (fun _ => 0) = U v w := by
    funext x
    by_cases hx : x ∈ S
    · exact piecewise_eq_of_mem _ _ _ hx
    · rw [piecewise_eq_of_notMem _ _ _ hx, U_zero v w hx]
  exact he ▸ hc.measurable_piecewise continuousOn_const hs.measurableSet

/-- Existence with the properties used in the marked transfer. -/
theorem exists_mark (hv : ∀ i, Continuous (v i)) (hw : ∀ i, Continuous (w i))
    (h : Agree v w) :
    ∃ u : Ω → ℝ, Measurable u ∧ (∀ x, u x ∈ Ico (0 : ℝ) 1) ∧
      (∀ x, x ∉ ⋃ i, region v w i → u x = 0) ∧
      ∀ i x, x ∈ region v w i → u x = mark (v i x) (w i x) ∧ ContinuousAt u x :=
  ⟨U v w, measurable_U v w hv hw h, U_mem v w, fun _ hx => U_zero v w hx,
    fun _ _ hx => ⟨U_eq v w h hx, continuousAt_U v w hv hw h hx⟩⟩

end

end GrossCrossings.Directional.ThreeLocalAngle
