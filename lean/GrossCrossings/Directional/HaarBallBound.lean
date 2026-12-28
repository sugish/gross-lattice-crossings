import GrossCrossings.Directional.HaarBallCount
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith

/-!
# Uniform domination of normalized ball counts

Group points by their residues in an arbitrary integral basis. Within
each nonempty class, subtract one of the points and divide by the radius.
This gives an injection into the closed ball of radius two including zero.
No covolume hypothesis enters the bound.
-/

namespace GrossCrossings.Directional.HaarBallBound

noncomputable section

open Module HaarBallCount

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L]

theorem finite_ball (r : ℝ) : Finite {x : L // x ≠ 0 ∧ ‖(x : E)‖ ≤ r} := by
  have hf : Set.Finite (Metric.closedBall (0 : E) r ∩ (L : Set E)) := by
    change ((_ : Set E) ∩ L.toAddSubgroup).Finite
    have : DiscreteTopology L.toAddSubgroup := (inferInstance : DiscreteTopology L)
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall inferInstance
  let f : {x : L // x ≠ 0 ∧ ‖(x : E)‖ ≤ r} →
      ↥(Metric.closedBall (0 : E) r ∩ (L : Set E)) :=
    fun x => ⟨x.val, mem_closedBall_zero_iff.mpr x.property.2, x.val.property⟩
  let _ := hf.to_subtype
  apply Finite.of_injective f
  intro x y h
  have heq := congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext heq)

variable [IsZLattice ℝ L]

/-- Coordinate residues, without a choice of representatives. -/
def residue (m : ℕ) (x : L) : Fin (finrank ℤ L) → ZMod m :=
  fun i => (finBasis ℤ L).equivFun x i

omit [IsZLattice ℝ L] in
theorem diff (m : ℕ) (x y : L) (h : residue L m x = residue L m y) :
    ∃ z : L, x - y = (m : ℤ) • z := by
  let B := (finBasis ℤ L).equivFun
  have hdiv : ∀ i, (m : ℤ) ∣ B (x - y) i := by
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
    rw [map_sub, Pi.sub_apply, Int.cast_sub, sub_eq_zero]
    exact congrFun h i
  choose c hc using hdiv
  refine ⟨B.symm c, B.injective ?_⟩
  rw [map_smul, B.apply_symm_apply]
  exact funext hc

omit [DiscreteTopology L] [IsZLattice ℝ L] [FiniteDimensional ℝ E] in
theorem norm_diff (m : ℕ) (hm : 1 ≤ m) (x y z : L)
    (hx : ‖(x : E)‖ ≤ (m : ℝ)) (hy : ‖(y : E)‖ ≤ (m : ℝ))
    (he : x - y = (m : ℤ) • z) : ‖(z : E)‖ ≤ 2 := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  have h : (x : E) - (y : E) = (m : ℝ) • (z : E) := by
    rw [← Int.cast_natCast (R := ℝ), Int.cast_smul_eq_zsmul]
    exact congrArg Subtype.val he
  have ht := norm_sub_le (x : E) (y : E)
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos hp] at ht
  apply le_of_mul_le_mul_left _ hp
  linarith only [ht, hx, hy]

/-- The count includes the boundary, excludes the origin, and is uniform
in the lattice after division by the power of the radius. -/
theorem bound (m : ℕ) (hm : 1 ≤ m) :
    N L m ≤ m ^ finrank ℝ E * (N L 2 + 1) := by
  classical
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let X := {x : L // x ≠ 0 ∧ ‖(x : E)‖ ≤ (m : ℝ)}
  let Y := {x : L // x ≠ 0 ∧ ‖(x : E)‖ ≤ ((2 : ℕ) : ℝ)}
  have : Finite Y := finite_ball L _
  let idx : X → (Fin (finrank ℤ L) → ZMod m) := fun x => residue L m x.val
  let rep : Set.range idx → X := fun c => c.property.choose
  let center (x : X) : X := rep ⟨idx x, x, rfl⟩
  have hcenter (x : X) : idx (center x) = idx x :=
    (show ∃ z, idx z = idx x from ⟨x, rfl⟩).choose_spec
  have hd (x : X) : ∃ z : L, x.val - (center x).val = (m : ℤ) • z :=
    diff L m _ _ (hcenter x).symm
  choose z hz using hd
  have hnorm (x : X) : ‖(z x : E)‖ ≤ ((2 : ℕ) : ℝ) := by
    simpa only [Nat.cast_ofNat] using norm_diff L m hm _ _ _ x.property.2
      (center x).property.2 (hz x)
  let code (x : X) : Option Y := if h : z x = 0 then none else some ⟨z x, h, hnorm x⟩
  let val : Option Y → L := fun t => Option.elim t 0 Subtype.val
  have hcode (x : X) : val (code x) = z x := by
    by_cases h : z x = 0
    · simp [code, val, h]
    · simp [code, val, h]
  let F (x : X) := (idx x, code x)
  have hinj : Function.Injective F := by
    intro x y he
    have hidx : idx x = idx y := congrArg Prod.fst he
    have hec : center x = center y := congrArg rep (Subtype.ext hidx)
    have hez : z x = z y := by
      rw [← hcode x, ← hcode y]
      exact congrArg val (congrArg Prod.snd he)
    have hh := hz x
    rw [hec, hez, ← hz y] at hh
    exact Subtype.ext (sub_left_inj.mp hh)
  have hc := Nat.card_le_card_of_injective F hinj
  rw [Nat.card_prod, Finite.card_option, Nat.card_fun, Nat.card_fin,
    Nat.card_eq_fintype_card (α := ZMod m), ZMod.card, ZLattice.rank ℝ] at hc
  exact hc

/-- A pointwise majorant suitable for dominated convergence. -/
theorem bound_real (m : ℕ) (hm : 1 ≤ m) :
    (N L m : ℝ) / (m : ℝ) ^ finrank ℝ E ≤ (N L 2 : ℝ) + 1 := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  rw [div_le_iff₀ (pow_pos hp _), mul_comm]
  exact_mod_cast bound L m hm

end

end GrossCrossings.Directional.HaarBallBound
