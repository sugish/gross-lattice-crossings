import GrossCrossings.Directional.LensSphere31
import Mathlib.Logic.Equiv.Fin.Basic

/-! Flatten equal coordinate blocks and transport permutations of the blocks. -/

noncomputable section

namespace GrossCrossings.Directional.LensFlatten40

open LensSphere31

variable {t n : ℕ}

/-- Concatenate the blocks in increasing order, with no positivity assumptions. -/
def flat (v : Fin t → E n) : E (t * n) :=
  WithLp.toLp 2 (fun k => v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)

@[simp] theorem flat_apply (v : Fin t → E n) (i : Fin t) (j : Fin n) :
    flat v (finProdFinEquiv (i, j)) = v i j := by
  simp only [flat, PiLp.toLp_apply, Equiv.symm_apply_apply]

theorem flat_eq_zero_iff (v : Fin t → E n) : flat v = 0 ↔ ∀ i, v i = 0 := by
  constructor
  · intro h i
    apply PiLp.ext
    intro j
    rw [← flat_apply, h]
    rfl
  · intro h
    apply PiLp.ext
    intro k
    obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv : Fin t × Fin n ≃ Fin (t * n)).surjective k
    rw [flat_apply, h]
    rfl

theorem flat_smul (c : ℂ) (v : Fin t → E n) :
    flat (fun i => c • v i) = c • flat v := rfl

theorem continuous_flat (t n : ℕ) : Continuous (flat (t := t) (n := n)) := by
  unfold flat
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (t * n) => ℂ)).comp
  apply continuous_pi
  intro k
  exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) (finProdFinEquiv.symm k).2).comp
    (continuous_apply (finProdFinEquiv.symm k).1)

/-- At block `i` read the old block `σ i` at the same within-block coordinate. -/
def indexPerm (n : ℕ) (σ : Equiv.Perm (Fin t)) : Equiv.Perm (Fin (t * n)) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr σ (Equiv.refl (Fin n))).trans finProdFinEquiv)

@[simp] theorem indexPerm_apply (σ : Equiv.Perm (Fin t)) (i : Fin t) (j : Fin n) :
    indexPerm n σ (finProdFinEquiv (i, j)) = finProdFinEquiv (σ i, j) := by
  simp [indexPerm]

theorem flat_comp_apply (σ : Equiv.Perm (Fin t)) (v : Fin t → E n) (k : Fin (t * n)) :
    flat (v ∘ σ) k = flat v (indexPerm n σ k) := by
  obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv : Fin t × Fin n ≃ Fin (t * n)).surjective k
  rw [flat_apply, indexPerm_apply, flat_apply, Function.comp_apply]

/-- Block permutation as a complex-linear isometric equivalence. -/
def perm (n : ℕ) (σ : Equiv.Perm (Fin t)) : E (t * n) ≃ₗᵢ[ℂ] E (t * n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (indexPerm n σ).symm

theorem perm_apply (σ : Equiv.Perm (Fin t)) (v : E (t * n)) (k : Fin (t * n)) :
    perm n σ v k = v (indexPerm n σ k) := rfl

theorem perm_flat (σ : Equiv.Perm (Fin t)) (v : Fin t → E n) :
    perm n σ (flat v) = flat (v ∘ σ) := by
  apply PiLp.ext
  intro k
  rw [perm_apply, flat_comp_apply]

#print axioms flat_eq_zero_iff
#print axioms flat_smul
#print axioms continuous_flat
#print axioms perm_flat

end GrossCrossings.Directional.LensFlatten40
