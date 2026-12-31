import GrossCrossings.Directional.LensPaste40
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Algebra.Field

/-! Push a map of a simplex, constant on its faces, into a smaller simplex.
All centers are allowed, including centers on a face. Continuity holds jointly
in the center, positive scale and evaluation point. -/

noncomputable section

namespace GrossCrossings.Directional.LensPinch40

open LensPaste40

abbrev Δ (ι : Type*) [Fintype ι] := ↥(stdSimplex ℝ ι)

abbrev Radius := ↥(Set.Ioc (0 : ℝ) 1)

def full : Radius := ⟨1, zero_lt_one, le_rfl⟩

abbrev Params (ι : Type*) [Fintype ι] := Δ ι × Radius × Δ ι

variable {ι Y : Type*} [Fintype ι]

def Boundary (x : Δ ι) : Prop := ∃ i, x.val i = 0

def shrink (c : Δ ι) (r : Radius) (x : Δ ι) : Δ ι :=
  ⟨fun i => (1 - r.val) * c.val i + r.val * x.val i,
    fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr r.property.2) (c.property.1 i))
      (mul_nonneg r.property.1.le (x.property.1 i)), by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, c.property.2,
      x.property.2, mul_one, mul_one, sub_add_cancel]⟩

def gap (z : Params ι) (i : ι) : ℝ :=
  z.2.2.val i - (1 - z.2.1.val) * z.1.val i

def inside (ι : Type*) [Fintype ι] : Set (Params ι) := {z | ∀ i, 0 ≤ gap z i}

def unshrink (z : inside ι) : Δ ι :=
  ⟨fun i => gap z.val i / z.val.2.1.val,
    fun i => div_nonneg (z.property i) z.val.2.1.property.1.le, by
    unfold gap
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, z.val.2.2.property.2,
      z.val.1.property.2, mul_one, sub_sub_cancel, mul_inv_cancel₀ z.val.2.1.property.1.ne']⟩

theorem continuous_gap (i : ι) : Continuous fun z : Params ι => gap z i := by
  unfold gap
  exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd.snd)).sub
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd.fst)).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)))

theorem isClosed_inside (ι : Type*) [Fintype ι] : IsClosed (inside ι) := by
  have h : inside ι = ⋂ i, {z : Params ι | 0 ≤ gap z i} := by
    ext z
    simp [inside]
  rw [h]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_gap i)

theorem continuous_unshrink : Continuous (unshrink (ι := ι)) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  exact ((continuous_gap i).comp continuous_subtype_val).div
    (continuous_subtype_val.comp (continuous_subtype_val.snd.fst))
    fun z => z.val.2.1.property.1.ne'

theorem boundary_of_frontier (z : inside ι) (hz : z.val ∈ frontier (inside ι)) :
    Boundary (unshrink z) := by
  by_cases h : ∃ i, gap z.val i = 0
  · obtain ⟨i, hi⟩ := h
    exact ⟨i, by simp [unshrink, hi]⟩
  have ho : IsOpen (⋂ i, {w : Params ι | 0 < gap w i}) :=
    isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_gap i)
  have hm : z.val ∈ ⋂ i, {w : Params ι | 0 < gap w i} :=
    Set.mem_iInter.mpr fun i => lt_of_le_of_ne (z.property i) fun hi => h ⟨i, hi.symm⟩
  have hs : (⋂ i, {w : Params ι | 0 < gap w i}) ⊆ inside ι :=
    fun _ hw i => le_of_lt (Set.mem_iInter.mp hw i)
  exact (hz.2 (mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (ho.mem_nhds hm) hs))).elim

def pinch (c : Δ ι) (e : Y) (f : Δ ι → Y) (r : Radius) (x : Δ ι) : Y :=
  paste (inside ι) (f ∘ unshrink) e (c, r, x)

theorem continuous_pinch [TopologicalSpace Y] (e : Y) (f : Δ ι → Y)
    (hf : Continuous f) (hb : ∀ x, Boundary x → f x = e) :
    Continuous (fun z : Params ι => pinch z.1 e f z.2.1 z.2.2) :=
  continuous_paste (isClosed_inside ι) (f ∘ unshrink) e (hf.comp continuous_unshrink)
    fun z hz => hb _ (boundary_of_frontier z hz)

theorem pinch_out (c : Δ ι) (e : Y) (f : Δ ι → Y) (r : Radius) (x : Δ ι)
    (hx : ∃ i, x.val i < (1 - r.val) * c.val i) : pinch c e f r x = e := by
  obtain ⟨i, hi⟩ := hx
  exact paste_out _ _ _ _ fun h => (not_le.mpr hi) (sub_nonneg.mp (h i))

theorem pinch_shrink (c : Δ ι) (e : Y) (f : Δ ι → Y) (r : Radius) (x : Δ ι) :
    pinch c e f r (shrink c r x) = f x := by
  have hg (i : ι) : gap (c, r, shrink c r x) i = r.val * x.val i := by
    simp [gap, shrink]
  have hi : (c, r, shrink c r x) ∈ inside ι := fun i =>
    (hg i).symm ▸ mul_nonneg r.property.1.le (x.property.1 i)
  rw [pinch, paste_in _ _ _ _ hi, Function.comp_apply]
  congr 1
  apply Subtype.ext
  funext i
  change gap (c, r, shrink c r x) i / r.val = x.val i
  rw [hg, mul_div_cancel_left₀ _ r.property.1.ne']

theorem shrink_one (c x : Δ ι) : shrink c full x = x := by
  apply Subtype.ext
  funext i
  simp [shrink, full]

theorem pinch_one (c : Δ ι) (e : Y) (f : Δ ι → Y) (x : Δ ι) :
    pinch c e f full x = f x := by
  simpa only [shrink_one] using pinch_shrink c e f full x

theorem pinch_boundary (c : Δ ι) (e : Y) (f : Δ ι → Y)
    (hb : ∀ x, Boundary x → f x = e) (r : Radius) (x : Δ ι) (hx : Boundary x) :
    pinch c e f r x = e := by
  by_cases h : (c, r, x) ∈ inside ι
  · rw [pinch, paste_in _ _ _ _ h, Function.comp_apply]
    obtain ⟨i, hi⟩ := hx
    have hg : gap (c, r, x) i = 0 := le_antisymm
      (sub_nonpos.mpr (hi.trans_le
        (mul_nonneg (sub_nonneg.mpr r.property.2) (c.property.1 i)))) (h i)
    exact hb _ ⟨i, by simp [unshrink, hg]⟩
  · exact paste_out _ _ _ _ h

theorem shrink_unshrink (z : inside ι) :
    shrink z.val.1 z.val.2.1 (unshrink z) = z.val.2.2 := by
  apply Subtype.ext
  funext i
  simp only [shrink, unshrink, mul_div_cancel₀ _ z.val.2.1.property.1.ne', gap,
    add_sub_cancel]

theorem inside_iff (c : Δ ι) (r : Radius) (x : Δ ι) :
    (c, r, x) ∈ inside ι ↔ ∃ y, shrink c r y = x := by
  constructor
  · intro h
    exact ⟨unshrink ⟨(c, r, x), h⟩, shrink_unshrink ⟨(c, r, x), h⟩⟩
  · rintro ⟨y, rfl⟩ i
    simp only [gap, shrink, add_sub_cancel_left]
    exact mul_nonneg r.property.1.le (y.property.1 i)

/-- At time zero the scale is one. At time one the scale is the requested radius. -/
def scale (r : Radius) (t : unitInterval) : Radius :=
  ⟨r.val + (1 - t.val) * (1 - r.val),
    add_pos_of_pos_of_nonneg r.property.1
      (mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr r.property.2)), by
    have h := mul_le_mul_of_nonneg_right (sub_le_self (1 : ℝ) t.property.1)
      (sub_nonneg.mpr r.property.2)
    simpa using add_le_add_right h r.val⟩

theorem continuous_scale (r : Radius) : Continuous (scale r) := by
  exact Continuous.subtype_mk (continuous_const.add
    ((continuous_const.sub continuous_subtype_val).mul continuous_const)) _

theorem scale_zero (r : Radius) : scale r 0 = full := by
  apply Subtype.ext
  simp [scale, full]

theorem scale_one (r : Radius) : scale r 1 = r := by
  apply Subtype.ext
  simp [scale]

/-- A homotopy relative to every face, with no positivity requirement on the center. -/
theorem relative_homotopy [TopologicalSpace Y] (c : Δ ι) (e : Y) (f : Δ ι → Y)
    (hf : Continuous f) (hb : ∀ x, Boundary x → f x = e) (r : Radius) :
    ∃ H : unitInterval × Δ ι → Y, Continuous H ∧
      (∀ x, H (0, x) = f x) ∧ (∀ x, H (1, x) = pinch c e f r x) ∧
      ∀ t x, Boundary x → H (t, x) = e := by
  refine ⟨fun z => pinch c e f (scale r z.1) z.2, ?_, ?_, ?_, ?_⟩
  · exact (continuous_pinch e f hf hb).comp
      (continuous_const.prodMk (((continuous_scale r).comp continuous_fst).prodMk continuous_snd))
  · intro x
    simp only [scale_zero, pinch_one]
  · intro x
    simp only [scale_one]
  · exact fun t x hx => pinch_boundary c e f hb (scale r t) x hx

end GrossCrossings.Directional.LensPinch40
