import GrossCrossings.Directional.LensPrimary46Piece
import GrossCrossings.Directional.LensCriterion45

/-! # The actual product as endpoint of a pole path

The radius vanishes exactly below dimension 2n. The path is defined
on every valid pair, including pairs outside the comparison skeleton.
-/

noncomputable section

namespace GrossCrossings.Directional.LensPrimary46

open LensSphere31 LensProductDomain43 LensJoinDim41 LensJoinAction41 LensProject41
open LensJoinModel41 LensBridge45 LensNormalize39 LensMixed44

variable {p N n m : ℕ} [Fintype (C p)] (a : ListData p N n true) (b : ListData p N n false)

def vector (x : B p N m) : E n := WithLp.toLp 2 (product a b x)

theorem continuous_vector : Continuous (vector (m := m) a b) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ)).comp (continuous_product a b)

theorem vector_zero (x : B p N m) : vector a b x = 0 ↔ product a b x = 0 :=
  ⟨fun h => congrArg WithLp.ofLp h,fun h => by rw [vector,h]; rfl⟩

theorem vector_avoids (hn : 0 < n) (x : B p N m) (h : weight (2*n-1) x = 0) :
    vector a b x ≠ 0 := by
  have hl : dim x.val.1.val + dim x.val.2.val ≤ 2*n-1 := (weight_zero _ _).mp h
  exact mt (vector_zero a b x).mp (nonzero_low a b x (by omega))

def joint (z : B p N m × unitInterval) : E n × ℝ :=
  H (vector a b z.1) (weight (2*n-1) z.1) z.2

theorem continuous_joint (hn : 0 < n) : Continuous (joint (m := m) a b) :=
  continuous_path (continuous_vector a b) (continuous_weight _) (weight_nonneg _)
    (vector_avoids a b hn)

theorem joint_unit (hn : 0 < n) (x : B p N m) (t : unitInterval) :
    normSq (joint a b (x,t)) = 1 :=
  normSq_H (weight_nonneg _ _) (vector_avoids a b hn x) t

theorem joint_north (hn : 0 < n) (x : B p N m) :
    joint a b (x,1) = (0,1) ↔ product a b x = 0 :=
  (LensFactor45.north_iff (weight_nonneg _ _) (vector_avoids a b hn x)).trans (vector_zero a b x)

theorem joint_south (hn : 0 < n) (x : B p N m)
    (hx : dim x.val.1.val + dim x.val.2.val < 2*n) : joint a b (x,1) = (0,-1) := by
  have h : weight (2*n-1) x = 0 := (weight_zero _ _).mpr (show dim x.val.1.val + dim x.val.2.val ≤ 2*n-1 by omega)
  exact (H_south_iff (weight_nonneg _ _) (vector_avoids a b hn x) 1).mpr ⟨rfl,h⟩

variable [NeZero p]

theorem joint_move (u v : C p) (x y : B p N m) (h : MovesBy u v (raw x) (raw y))
    (t : unitInterval) :
    joint a b (y,t) = (((u⁻¹*v).val : ℂ) • (joint a b (x,t)).1, (joint a b (x,t)).2) := by
  rw [point_move _ _ _ _ h]
  have he : vector a b (right v (u • x)) = ((u⁻¹*v).val : ℂ) • vector a b x := by
    ext i
    change a.val (act u x.val.1) i * b.val (act v x.val.2) i =
      ((u⁻¹).val : ℂ) * (v.val : ℂ) * (a.val x.val.1 i * b.val x.val.2 i)
    rw [a.equiv,b.equiv]
    change ((u⁻¹).val : ℂ) * a.val x.val.1 i * ((v.val : ℂ) * b.val x.val.2 i) = _
    ring
  simp only [joint,he,weight_right,weight_left,H_smul (norm_scalar (u⁻¹*v))]

omit [NeZero p] in
private theorem bound_all (x : Pair p N) : ht x ≤ 2*N := by
  have h₁ := Finset.card_le_univ (active x.1)
  have h₂ := Finset.card_le_univ (active x.2)
  rw [Fintype.card_fin] at h₁ h₂
  unfold ht dim
  omega

/-- Use the same formula off the skeleton. The values on invalid rows
are irrelevant and no extension from a partial homotopy is used. -/
theorem full_path (hn : 0 < n) (m : ℕ) :
    ∃ P : Pair p N × unitInterval → E n × ℝ,
      ContinuousOn P {u | Good u.1} ∧
      (∀ u v x y t, Good x → MovesBy u v x y →
        P (y,t) = (((u⁻¹*v).val : ℂ) • (P (x,t)).1, (P (x,t)).2)) ∧
      (∀ x, Good x → ∀ t, normSq (P (x,t)) = 1) ∧
      (∀ x, Good x → P (x,0) = (0,1)) ∧
      ∀ (x : B p N m) t, P (raw x,t) = joint a b (x,t) := by
  classical
  let L (x : Pair p N) (hx : Good x) := point (m := 2*N) ⟨x,hx,bound_all x⟩
  let P (z : Pair p N × unitInterval) : E n × ℝ :=
    if h : Good z.1 then joint a b (L z.1 h,z.2) else (0,1)
  have val (x : Pair p N) (h : Good x) t : P (x,t) = joint a b (L x h,t) := dif_pos h
  refine ⟨P,?_,?_,?_,?_,?_⟩
  · let Y := {z : Pair p N × unitInterval | Good z.1}
    let q (y : Y) : ↥(lowSet p N (2*N)) := ⟨y.val.1,y.property,bound_all _⟩
    have hc : Continuous q := continuous_subtype_val.fst.subtype_mk _
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((continuous_joint a b hn).comp
      ((continuous_point.comp hc).prodMk continuous_subtype_val.snd)).congr ?_
    exact fun z => (val _ z.property _).symm
  · intro u v x y t hx h
    rw [val _ (h.good hx),val _ hx]
    exact joint_move a b u v (L x hx) (L y (h.good hx)) h t
  · intro x hx t
    rw [val _ hx]
    exact joint_unit a b hn _ _
  · intro x hx
    rw [val _ hx]
    exact H_zero _ _
  · intro x t
    exact val _ (mem x).1 _

#print axioms full_path
#print axioms joint_north
#print axioms joint_south

end GrossCrossings.Directional.LensPrimary46
