import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# A saturated companion for a marked nonshortest line

Fix a primitive generator of a line that is not shortest in its plane.
Among the shorter independent vectors minimize transverse height, then
length. A centered fundamental parallelogram cannot contain another
lattice point. This argument does not presume that the marked generator
is a member of some reduced basis.
-/

namespace GrossCrossings.Directional.ExcessCount

open scoped RealInnerProductSpace
open Module

noncomputable section

abbrev V := EuclideanSpace ℝ (Fin 3)

variable {u v z : V} {M : Submodule ℤ V}

/-- Distance from the marked line. -/
def height (u z : V) := ‖z - (⟪u,z⟫ / ‖u‖^2) • u‖

theorem height_pos (hi : LinearIndependent ℝ ![u,v]) : 0 < height u v := by
  have hu : u ≠ 0 := hi.ne_zero 0
  apply norm_pos_iff.mpr
  intro he
  exact (LinearIndependent.pair_iff' hu).mp hi _ (sub_eq_zero.mp he).symm

theorem height_comb (hu : u ≠ 0) (v : V) (a b : ℝ) :
    height u (a • u + b • v) = |b| * height u v := by
  have hd : ‖u‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have he : ⟪u,a • u + b • v⟫ / ‖u‖^2 = a + b * (⟪u,v⟫ / ‖u‖^2) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      add_div, mul_div_cancel_right₀ _ hd, mul_div_assoc]
  unfold height
  rw [he, show a • u + b • v - (a + b * (⟪u,v⟫ / ‖u‖^2)) • u =
      b • (v - (⟪u,v⟫ / ‖u‖^2) • u) by module, norm_smul, Real.norm_eq_abs]

theorem independent_comb (hi : LinearIndependent ℝ ![u,v]) (a b : ℝ) (hb : b ≠ 0) :
    LinearIndependent ℝ ![u, a • u + b • v] := by
  apply LinearIndependent.pair_iff.mpr
  intro c d h
  rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul] at h
  obtain ⟨h₁,h₂⟩ := LinearIndependent.pair_iff.mp hi _ _ h
  have hd := (mul_eq_zero.mp h₂).resolve_right hb
  exact ⟨by simpa only [hd,zero_mul,add_zero] using h₁,hd⟩

/-- A minimal generator on its own real line. -/
def Generator (M : Submodule ℤ V) (u : V) : Prop :=
  u ∈ M ∧ u ≠ 0 ∧ ∀ z ∈ M, z ≠ 0 → z ∈ Submodule.span ℝ {u} → ‖u‖ ≤ ‖z‖

def shorter (M : Submodule ℤ V) (u : V) : Set V :=
  {z | z ∈ M ∧ LinearIndependent ℝ ![u,z] ∧ ‖z‖ < ‖u‖}

theorem finite_ball (M : Submodule ℤ V) [DiscreteTopology M] (b : ℝ) :
    {x : V | x ∈ M ∧ ‖x‖ ≤ b}.Finite := by
  have hf : Set.Finite (Metric.closedBall (0 : V) b ∩ (M : Set V)) := by
    change ((_ : Set V) ∩ M.toAddSubgroup).Finite
    have : DiscreteTopology M.toAddSubgroup := (inferInstance : DiscreteTopology M)
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall inferInstance
  exact hf.subset (fun _ h => ⟨mem_closedBall_zero_iff.mpr h.2, h.1⟩)

/-- The minimum exists because the marked length already bounds the search. -/
theorem choose_companion [DiscreteTopology M] (hs : (shorter M u).Nonempty) :
    ∃ v ∈ shorter M u, (∀ z ∈ shorter M u, height u v ≤ height u z) ∧
      ∀ z ∈ shorter M u, height u z = height u v → ‖v‖ ≤ ‖z‖ := by
  have hf : (shorter M u).Finite :=
    (finite_ball M ‖u‖).subset fun _ h => ⟨h.1,h.2.2.le⟩
  obtain ⟨x,hx,hmin⟩ := Set.exists_min_image _ (height u) hf hs
  let s := {z ∈ shorter M u | height u z = height u x}
  have hs' : s.Finite := hf.subset (fun _ h => h.1)
  obtain ⟨v,hv,hm⟩ := Set.exists_min_image s norm hs' ⟨x,hx,rfl⟩
  exact ⟨v,hv.1,fun z hz => hv.2.trans_le (hmin z hz),
    fun z hz he => hm _ ⟨hz,he.trans hv.2⟩⟩

theorem reduced_of_choice (hu : Generator M u) (hv : v ∈ shorter M u)
    (hm : ∀ z ∈ shorter M u, height u z = height u v → ‖v‖ ≤ ‖z‖) :
    2 * |⟪u,v⟫| ≤ ‖u‖ ^ 2 := by
  have hs (m : ℤ) : ‖v‖ ≤ ‖m • u + v‖ := by
    by_contra! h
    have hi : LinearIndependent ℝ ![u,m • u + v] := by
      simpa only [Int.cast_smul_eq_zsmul,one_smul] using
        independent_comb hv.2.1 (m:ℝ) 1 one_ne_zero
    have ht : height u (m • u + v) = height u v := by
      simpa only [Int.cast_smul_eq_zsmul,one_smul,abs_one,one_mul] using
        height_comb hu.2.1 v (m:ℝ) 1
    exact h.not_ge (hm _ ⟨M.add_mem (M.smul_mem m hu.1) hv.1,hi,h.trans hv.2.2⟩ ht)
  have hp : ‖v‖ ≤ ‖v+u‖ := by simpa only [one_smul,add_comm] using hs 1
  have hn : ‖v‖ ≤ ‖v-u‖ := by
    simpa only [neg_one_smul,sub_eq_add_neg,add_comm] using hs (-1)
  have hp' := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hp
  have hn' := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hn
  rw [norm_add_sq_real, real_inner_comm u v] at hp'
  rw [norm_sub_sq_real, real_inner_comm u v] at hn'
  rcases le_total 0 ⟪u,v⟫ with h | h
  · rw [abs_of_nonneg h]
    linarith
  · rw [abs_of_nonpos h]
    linarith

end

end GrossCrossings.Directional.ExcessCount
