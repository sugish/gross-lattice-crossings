import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

open scoped RealInnerProductSpace
open Module

/-!
# Saturation of a shortest independent pair

Work in an arbitrary real inner product space. A shortest nonzero vector
and a shortest companion off its line form an integer basis of the full
section of the ambient lattice by their real plane. Only minimality and
closure under integer combinations are used, so no rank, determinant,
or strict angle hypothesis is needed.
-/

namespace GrossCrossings.Directional.ThreeSaturation

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L : Submodule ℤ E} {u v : E}

/-- Ordered shortest pair, allowing ties in either minimum. -/
structure Frame (L : Submodule ℤ E) (u v : E) : Prop where
  left : u ∈ L
  right : v ∈ L
  indep : LinearIndependent ℝ ![u,v]
  first : ∀ x ∈ L, x ≠ 0 → ‖u‖ ≤ ‖x‖
  second : ∀ x ∈ L, LinearIndependent ℝ ![u,x] → ‖v‖ ≤ ‖x‖

/-- All lattice points in the plane, without an index assumption. -/
def plane (L : Submodule ℤ E) (u v : E) : Submodule ℤ E :=
  L ⊓ (Submodule.span ℝ ({u,v} : Set E)).restrictScalars ℤ

namespace Frame

variable (H : Frame L u v)
include H

theorem ordered : ‖u‖ ≤ ‖v‖ := H.first v H.right (H.indep.ne_zero 1)

/-- A nonzero second real coefficient certifies independence. -/
theorem off_line (a b : ℝ) (hb : b ≠ 0) :
    LinearIndependent ℝ ![u,a • u + b • v] := by
  apply LinearIndependent.pair_iff.mpr
  intro c d h
  rw [smul_add,smul_smul,smul_smul,← add_assoc,← add_smul] at h
  obtain ⟨h₁,h₂⟩ := LinearIndependent.pair_iff.mp H.indep _ _ h
  have hd := (mul_eq_zero.mp h₂).resolve_right hb
  exact ⟨by simpa only [hd,zero_mul,add_zero] using h₁,hd⟩

/-- The reduced angle inequality follows by comparing v with v ± u. -/
theorem reduced : 2 * |⟪u,v⟫| ≤ ‖u‖^2 := by
  have hplus : LinearIndependent ℝ ![u,v+u] := by
    simpa only [one_smul,add_comm u v] using H.off_line 1 1 one_ne_zero
  have hminus : LinearIndependent ℝ ![u,v-u] := by
    simpa only [one_smul,neg_one_smul,sub_eq_add_neg,add_comm (-u) v] using
      H.off_line (-1) 1 one_ne_zero
  have hp := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (H.second (v+u) (L.add_mem H.right H.left) hplus)
  have hm := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (H.second (v-u) (L.sub_mem H.right H.left) hminus)
  rw [norm_add_sq_real, real_inner_comm u v] at hp
  rw [norm_sub_sq_real, real_inner_comm u v] at hm
  rcases le_total 0 ⟪u,v⟫ with h | h
  · rw [abs_of_nonneg h]
    linarith
  · rw [abs_of_nonpos h]
    linarith

/-- Quantitative slack for a point of the centered parallelogram.
This avoids any strict triangle inequality at the corner ties. -/
theorem centered_sq {a b : ℝ} (ha : |a| ≤ 1/2) (hb : |b| ≤ 1/2) :
    ‖a • u + b • v‖ ^ 2 ≤ 3/4 * ‖v‖ ^ 2 := by
  have hp := mul_le_mul ha hb (abs_nonneg _) (by norm_num)
  have hi := le_abs_self (a * (b * ⟪u,v⟫))
  rw [abs_mul, abs_mul, ← mul_assoc] at hi
  have ha' := mul_le_mul ha ha (abs_nonneg _) (by norm_num)
  have hb' := mul_le_mul hb hb (abs_nonneg _) (by norm_num)
  have hn := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr H.ordered
  rw [norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    real_inner_smul_left,real_inner_smul_right]
  linarith only [hi,hn,H.reduced,mul_le_mul_of_nonneg_right hp (abs_nonneg ⟪u,v⟫),
    mul_le_mul_of_nonneg_right ha' (sq_nonneg ‖u‖),
    mul_le_mul_of_nonneg_right hb' (sq_nonneg ‖v‖)]

/-- The origin is the only lattice point of the closed centered cell. -/
theorem centered_eq_zero {a b : ℝ} (ha : |a| ≤ 1/2) (hb : |b| ≤ 1/2)
    (hx : a • u + b • v ∈ L) : a • u + b • v = 0 := by
  by_cases hb0 : b = 0
  · rw [hb0,zero_smul,add_zero] at hx ⊢
    by_contra hn
    have hf := H.first _ hx hn
    have hu : 0 < ‖u‖ := norm_pos_iff.mpr (H.indep.ne_zero 0)
    rw [norm_smul,Real.norm_eq_abs] at hf
    linarith only [hf,hu,mul_le_mul_of_nonneg_right ha hu.le]
  · have hf := H.second _ hx (H.off_line a b hb0)
    have hv : 0 < ‖v‖ := norm_pos_iff.mpr (H.indep.ne_zero 1)
    have hf' := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hf
    exfalso
    linarith only [hf',H.centered_sq ha hb,pow_pos hv 2]

/-- Every real coordinate pair of a lattice point in the plane is
integral. Rounding either half-integer tie is harmless. -/
theorem integral {a b : ℝ} (hx : a • u + b • v ∈ L) :
    a = (round a : ℝ) ∧ b = (round b : ℝ) := by
  have hm : (a - (round a:ℝ)) • u + (b - (round b:ℝ)) • v ∈ L := by
    have he :
        (a - (round a:ℝ)) • u + (b - (round b:ℝ)) • v =
          (a • u + b • v) - ((round a:ℝ) • u + (round b:ℝ) • v) := by module
    rw [he,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul]
    exact L.sub_mem hx (L.add_mem (L.smul_mem _ H.left) (L.smul_mem _ H.right))
  have hz := H.centered_eq_zero (abs_sub_round a) (abs_sub_round b) hm
  obtain ⟨ha,hb⟩ := LinearIndependent.pair_iff.mp H.indep _ _ hz
  exact ⟨sub_eq_zero.mp ha,sub_eq_zero.mp hb⟩

/-- The actual section has no extra coset beyond the given frame. -/
theorem mem_plane_iff (x : E) :
    x ∈ plane L u v ↔ ∃ m n : ℤ, x = m • u + n • v := by
  change (x ∈ L ∧ x ∈ Submodule.span ℝ ({u,v} : Set E)) ↔ _
  constructor
  · rintro ⟨hx,h⟩
    obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp h
    obtain ⟨ha,hb⟩ := H.integral hx
    exact ⟨round a,round b,by
      rw [← Int.cast_smul_eq_zsmul ℝ,← Int.cast_smul_eq_zsmul ℝ,← ha,← hb]⟩
  · rintro ⟨m,n,rfl⟩
    refine ⟨L.add_mem (L.smul_mem _ H.left) (L.smul_mem _ H.right),?_⟩
    exact Submodule.mem_span_pair.mpr ⟨(m:ℝ),(n:ℝ),by
      rw [Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul]⟩

theorem saturated : plane L u v = Submodule.span ℤ ({u,v} : Set E) := by
  ext x
  rw [H.mem_plane_iff, Submodule.mem_span_pair]
  simp only [eq_comm]

theorem range_span : Submodule.span ℤ (Set.range ![u,v]) = plane L u v := by
  rw [Matrix.range_cons_cons_empty,H.saturated]

/-- An integer basis of the full plane lattice. -/
def basis (h : Frame L u v) : Basis (Fin 2) ℤ (plane L u v) :=
  (Basis.span (h.indep.restrict_scalars' (R := ℤ))).map
    (LinearEquiv.ofEq _ _ h.range_span)

theorem basis_apply (i : Fin 2) : ((H.basis i : plane L u v) : E) = ![u,v] i := by
  rw [basis, Basis.map_apply, Basis.span_apply]
  rfl

end Frame

/-- If minimality is only assumed inside the chosen plane, the very same
pair is a basis there. Nothing is required of vectors outside the plane. -/
theorem basis_of_plane (H : Frame (plane L u v) u v) :
    ∃ B : Basis (Fin 2) ℤ (plane L u v), ∀ i, ((B i : plane L u v) : E) = ![u,v] i := by
  have he : plane (plane L u v) u v = plane L u v :=
    inf_eq_left.mpr inf_le_right
  refine ⟨H.basis.map (LinearEquiv.ofEq _ _ he),?_⟩
  intro i
  rw [Basis.map_apply]
  exact H.basis_apply i

end
end GrossCrossings.Directional.ThreeSaturation
