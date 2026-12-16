import GrossCrossings.GrossModel
import GrossCrossings.Directional.OrderRational
import Mathlib.RingTheory.PrincipalIdealDomain
import GrossCrossings.Directional.OrderClifford
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Tactic.Abel

/-! The two diagonal orders of the normalized product construction. -/

namespace GrossCrossings.Directional.GrossBridge

open Matrix GrossModel

noncomputable section

private abbrev GM := Matrix (Fin 2) (Fin 2) H

private def gamma (r : ℚ) (I : AddSubgroup H) : I →+ GM where
  toFun x := !![0, x.val; ((r : ℝ) : H) * star x.val, 0]
  map_zero' := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> try rfl
    change ((r : ℝ) : H) * star (0 : H) = 0
    rw [star_zero, mul_zero]
  map_add' x y := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
    exact (congrArg (fun z : H => ((r : ℝ) : H) * z) (star_add x.val y.val)).trans
      (mul_add _ _ _)

private theorem gamma_mul (r : ℚ) (I : AddSubgroup H) (x y : I) :
    gamma r I x * gamma r I y =
      diagonal ![((r : ℝ) : H) * x.val * star y.val,
        ((r : ℝ) : H) * star x.val * y.val] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [gamma, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← mul_assoc, Quaternion.coe_commutes]

private theorem gamma_sq (r : ℚ) (I : AddSubgroup H) (x : I) (a : ℤ)
    (he : (a : ℝ) = (r : ℝ) * Quaternion.normSq x.val) :
    gamma r I x * gamma r I x = algebraMap ℤ GM a := by
  rw [gamma_mul, Matrix.algebraMap_eq_diagonal]
  congr 1
  funext i
  have h : ((r : ℝ) : H) * ((Quaternion.normSq x.val : ℝ) : H) = (a : H) := by
    rw [← Quaternion.coe_mul, ← he, Quaternion.coe_intCast]
  fin_cases i <;> simp [mul_assoc, Quaternion.self_mul_star, Quaternion.star_mul_self, h]

private theorem gamma_entries {A : Subalgebra ℚ H} {s : Set GM}
    (hs : ∀ X ∈ s, ∀ i j, X i j ∈ A) :
    ∀ X ∈ Algebra.adjoin ℤ s, ∀ i j, X i j ∈ A := by
  intro X h
  induction h using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap a =>
    intro i j
    rw [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
    split
    · change (a : H) ∈ A.toSubring
      simpa only [zsmul_eq_mul, mul_one] using A.toSubring.zsmul_mem A.one_mem a
    · exact A.zero_mem
  | add x y _ _ hx hy => exact fun i j => A.add_mem (hx i j) (hy i j)
  | mul x y _ _ hx hy =>
    intro i j
    rw [Matrix.mul_apply]
    exact A.sum_mem fun k _ => A.mul_mem (hx i k) (hy k j)

/-- Use the preimage under the diagonal embedding, so evaluation at either
coordinate is a ring homomorphism on its entire domain. -/
private theorem diagonal_orders {A : Subalgebra ℚ H} (Γ : Subalgebra ℤ GM)
    [Module.Finite ℤ Γ] (hΓ : ∀ X ∈ Γ, ∀ i j, X i j ∈ A) :
    ∃ U V : Subring H, Module.Finite ℤ U ∧ Module.Finite ℤ V ∧
      U ≤ A.toSubring ∧ V ≤ A.toSubring ∧
      ∀ a b : H, diagonal ![a, b] ∈ Γ → a ∈ U ∧ b ∈ V := by
  let D := Γ.comap (Matrix.diagonalAlgHom ℤ)
  let f : D →ₐ[ℤ] Γ := ((Matrix.diagonalAlgHom ℤ).comp D.val).codRestrict Γ
    (fun x => x.property)
  let : IsNoetherian ℤ Γ := isNoetherian_of_isNoetherianRing_of_finite ℤ Γ
  let _ : Module.Finite ℤ D := Module.Finite.of_injective f.toLinearMap (by
    intro x y h
    apply Subtype.ext
    funext i
    have he := congrArg (fun g : Γ => g.val i i) h
    change diagonal x.val i i = diagonal y.val i i at he
    simpa using he)
  let e (i : Fin 2) : D →ₐ[ℤ] H := (Pi.evalAlgHom ℤ (fun _ : Fin 2 => H) i).comp D.val
  let U (i : Fin 2) := (e i).range.toSubring
  have hU (i) : Module.Finite ℤ (U i) :=
    Module.Finite.of_surjective (e i).rangeRestrict.toLinearMap (e i).rangeRestrict_surjective
  have hA (i) : U i ≤ A.toSubring := by
    rintro _ ⟨x,rfl⟩
    have h := hΓ (diagonal x.val) x.property i i
    change x.val i ∈ A
    simpa using h
  refine ⟨U 0, U 1, hU _, hU _, hA _, hA _, ?_⟩
  intro a b hab
  exact ⟨⟨⟨![a,b], hab⟩, rfl⟩, ⟨⟨![a,b], hab⟩, rfl⟩⟩

/-- Integral normalized norms give simultaneous finite subrings for the
left and right normalized products. No basis or gcd condition is needed. -/
theorem gamma_orders {A : Subalgebra ℚ H} (I : AddSubgroup H) [Module.Finite ℤ I]
    (r : ℚ) (m : I → ℤ)
    (hm : ∀ x : I, (m x : ℝ) = (r : ℝ) * Quaternion.normSq x.val)
    (hx : ∀ x : I, x.val ∈ A) (hs : ∀ x : I, star x.val ∈ A) :
    ∃ U V : Subring H, Module.Finite ℤ U ∧ Module.Finite ℤ V ∧
      U ≤ A.toSubring ∧ V ≤ A.toSubring ∧
      (∀ x y : I, ((r : ℝ) : H) * x.val * star y.val ∈ U) ∧
      (∀ x y : I, ((r : ℝ) : H) * star x.val * y.val ∈ V) := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := ℤ) (M := I)
  let s : Set GM := Set.range fun i => gamma r I (g i)
  let Γ := Algebra.adjoin ℤ s
  have hsq (x : I) := gamma_sq r I x (m x) (hm x)
  let _ : Module.Finite ℤ Γ := by
    apply finite_clifford (Set.finite_range _)
    · rintro _ ⟨i,rfl⟩
      exact ⟨_, hsq (g i)⟩
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      refine ⟨m (g i + g j) - m (g i) - m (g j), ?_⟩
      rw [map_sub, map_sub]
      erw [← hsq (g i + g j), ← hsq (g i), ← hsq (g j), map_add, add_mul, mul_add, mul_add]
      abel
  have hΓ : ∀ X ∈ Γ, ∀ i j, X i j ∈ A := by
    apply gamma_entries
    rintro _ ⟨k,rfl⟩ i j
    have hr : ((r : ℝ) : H) ∈ A := A.algebraMap_mem r
    fin_cases i <;> fin_cases j
    · exact A.zero_mem
    · exact hx (g k)
    · exact A.mul_mem hr (hs (g k))
    · exact A.zero_mem
  have hγ (x : I) : gamma r I x ∈ Γ := by
    have hle : Submodule.span ℤ (Set.range g) ≤
        Γ.toSubmodule.comap (gamma r I).toIntLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Algebra.subset_adjoin (s := s) ⟨i, rfl⟩
    rw [hg] at hle
    exact hle Submodule.mem_top
  obtain ⟨U, V, hU, hV, hUA, hVA, h⟩ := diagonal_orders Γ hΓ
  have hxy (x y : I) := h _ _ (gamma_mul r I x y ▸ Γ.mul_mem (hγ x) (hγ y))
  exact ⟨U, V, hU, hV, hUA, hVA, fun x y => (hxy x y).1, fun x y => (hxy x y).2⟩

end

end GrossCrossings.Directional.GrossBridge
