import GrossCrossings.Directional.LensPlannerRoot52
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Extending local planner labels to a nonvanishing tuple

Weight a local unit label by the distance to the closed complement of
its domain, using constant weight one for a global label. The resulting
zero extension has continuous norm, which settles continuity at all
boundary points. The weights need not be divided by their sum.
-/

noncomputable section

namespace GrossCrossings.Directional.LensPlannerWeight52

open LensSphere31
open scoped Classical

variable {p n k : ℕ} [NeZero p]

section Extension

variable {X : Type*} [MetricSpace X] {U : Set X}

/-- A continuous weight vanishing precisely outside an open domain. -/
def weight (U : Set X) (z : X) : ℝ :=
  if (Uᶜ : Set X).Nonempty then Metric.infDist z Uᶜ else 1

theorem continuous_weight (U : Set X) : Continuous (weight U) := by
  unfold weight
  by_cases h : (Uᶜ : Set X).Nonempty
  · simp only [if_pos h]
    exact Metric.continuous_infDist_pt _
  · simp only [if_neg h]
    exact continuous_const

theorem weight_pos (ho : IsOpen U) {z : X} (hz : z ∈ U) : 0 < weight U z := by
  unfold weight
  split
  · exact (ho.isClosed_compl.notMem_iff_infDist_pos ‹(Uᶜ : Set X).Nonempty›).mp
      (fun h => h hz)
  · exact zero_lt_one

theorem weight_zero {z : X} (hz : z ∉ U) : weight U z = 0 := by
  rw [weight, if_pos (show (Uᶜ : Set X).Nonempty from ⟨z,hz⟩)]
  exact Metric.infDist_zero_of_mem hz

/-- No choice of a label is needed on the boundary. -/
def extend (l : U → C p) (z : X) : ℂ :=
  if h : z ∈ U then (weight U z : ℂ) * ((l ⟨z,h⟩).val : ℂ) else 0

theorem extend_norm (ho : IsOpen U) (l : U → C p) (z : X) :
    ‖extend l z‖ = weight U z := by
  by_cases hz : z ∈ U
  · rw [extend, dif_pos hz, norm_mul, norm_scalar, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (weight_pos ho hz)]
  · rw [extend, dif_neg hz, norm_zero, weight_zero hz]

theorem continuous_extend (ho : IsOpen U) (l : U → C p)
    (hl : Continuous fun z => ((l z).val : ℂ)) : Continuous (extend l) := by
  have hc : ContinuousOn (extend l) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : U.domRestrict (extend l) =
        fun z : U => (weight U z.val : ℂ) * ((l z).val : ℂ) := by
      funext z
      exact dif_pos z.property
    rw [he]
    exact (Complex.continuous_ofReal.comp ((continuous_weight U).comp continuous_subtype_val)).mul hl
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ U
  · exact hc.continuousAt (ho.mem_nhds hz)
  · have hz0 : extend l z = 0 := dif_neg hz
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    simp only [hz0, dist_zero_right, extend_norm ho]
    have ht := (continuous_weight U).continuousAt (x := z)
    rw [ContinuousAt, weight_zero hz] at ht
    exact ht

omit [NeZero p] in
theorem ray (ho : IsOpen U) (l : U → C p) (z : X) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ g : C p, extend l z = (t : ℂ) * (g.val : ℂ) := by
  by_cases hz : z ∈ U
  · exact ⟨weight U z, (weight_pos ho hz).le, l ⟨z,hz⟩, dif_pos hz⟩
  · exact ⟨0, le_rfl, 1, by rw [extend, dif_neg hz, Complex.ofReal_zero, zero_mul]⟩

end Extension

def move (a b : C p) (z : S n × S n) : S n × S n := (a • z.1, b • z.2)

theorem move_iso (a b : C p) : Isometry (move (n := n) a b) := by
  have hdist (t : C p) (x y : S n) : dist (t • x) (t • y) = dist x y :=
    (scalarIso (n := n) t).isometry.dist_eq (x : E n) (y : E n)
  refine Isometry.of_dist_eq fun x y => ?_
  simp only [move, Prod.dist_eq, hdist]

variable {V : Set (S n × S n)}

theorem weight_move
    (hv : ∀ (a b : C p) (x y : S n), (x,y) ∈ V → (a • x,b • y) ∈ V)
    (a b : C p) (z : S n × S n) : weight V (move a b z) = weight V z := by
  have he : move a b '' Vᶜ = Vᶜ := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩ hy
      exact hx (by simpa [move] using hv a⁻¹ b⁻¹ _ _ hy)
    · intro hy
      refine ⟨move a⁻¹ b⁻¹ y, ?_, by simp [move]⟩
      intro h
      exact hy (by simpa [move] using hv a b _ _ h)
  have hD : Metric.infDist (move a b z) (move a b '' Vᶜ) = Metric.infDist z Vᶜ :=
    Metric.infDist_image (move_iso a b)
  rw [he] at hD
  simp only [weight, hD]

theorem extend_move (l : V → C p)
    (hv : ∀ (a b : C p) (x y : S n), (x,y) ∈ V → (a • x,b • y) ∈ V)
    (he : ∀ (a b : C p) (x y : S n) (h : (x,y) ∈ V) (h' : (a • x,b • y) ∈ V),
      l ⟨(a • x,b • y),h'⟩ = (a⁻¹*b) * l ⟨(x,y),h⟩)
    (a b : C p) (x y : S n) :
    extend l (a • x,b • y) = ((a⁻¹*b).val : ℂ) * extend l (x,y) := by
  by_cases h : (x,y) ∈ V
  · have h' := hv a b x y h
    have hm : weight V (a • x,b • y) = weight V (x,y) := weight_move hv a b (x,y)
    rw [extend, dif_pos h', extend, dif_pos h, he a b x y h h', hm]
    exact mul_left_comm _ _ _
  · have h' : (a • x,b • y) ∉ V := fun ht =>
      h (by simpa using hv a⁻¹ b⁻¹ _ _ ht)
    rw [extend, dif_neg h', extend, dif_neg h, mul_zero]

/-- A finite motion-planning cover supplies one continuous coordinate per
planner. At every point some coordinate is on an open positive root ray. -/
theorem weighted (hc : LensTC30.Cover (L p n) k) :
    ∃ f : S n × S n → Fin k → ℂ, Continuous f ∧
      (∀ z, f z ≠ 0) ∧
      (∀ (a b : C p) (x y : S n) j, f (a • x,b • y) j = ((a⁻¹*b).val : ℂ) * f (x,y) j) ∧
      ∀ z j, ∃ t : ℝ, 0 ≤ t ∧ ∃ g : C p, f z j = (t : ℂ) * (g.val : ℂ) := by
  obtain ⟨U,l,ho,hcover,hv,hl,he⟩ := LensPlannerRoot52.labels hc
  refine ⟨fun z i => extend (l i) z,
    continuous_pi fun i => continuous_extend (ho i) (l i)
      (LensPlannerRoot52.continuous_root (hl i)), ?_,
    fun a b x y j => extend_move (l j) (hv j) (he j) a b x y,
    fun z j => ray (ho j) (l j) z⟩
  intro z hz
  obtain ⟨i,hi⟩ := hcover z
  have h0 : extend (l i) z = 0 := congrFun hz i
  have hpos := weight_pos (ho i) hi
  rw [← extend_norm (ho i) (l i), h0, norm_zero] at hpos
  exact (lt_irrefl _ hpos)

#print axioms continuous_extend
#print axioms weighted

end GrossCrossings.Directional.LensPlannerWeight52
