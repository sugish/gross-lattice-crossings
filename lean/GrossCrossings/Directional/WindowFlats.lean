import GrossCrossings.Directional.WindowModels
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# The first window gives a Boolean span poset

S may contain zero and any number of representatives on a single line.
The rank is the actual vector-space dimension. Reverse inclusion is used
so a flat is identified with the set of deleted directions.
-/

namespace GrossCrossings.Directional.WindowFlats

open Submodule WindowModels

variable (K : Type*) [Field K] {E : Type*} [AddCommGroup E] [Module K E]

@[ext] structure Flat (S : Set E) where
  space : Submodule K E
  generated : space ≤ span K (S ∩ (space : Set E))

variable {K} {S : Set E}

instance : PartialOrder (Flat K S) where
  le X Y := Y.space ≤ X.space
  le_refl _ := le_rfl
  le_trans _ _ _ h k := k.trans h
  le_antisymm _ _ h k := Flat.ext (le_antisymm k h)

theorem generates (W : Flat K S) : span K (S ∩ (W.space : Set E)) = W.space :=
  le_antisymm (span_le.mpr (fun _ hx => hx.2)) W.generated

instance : OrderBot (Flat K S) where
  bot := ⟨span K S, span_mono (fun _ hx => ⟨hx, subset_span hx⟩)⟩
  bot_le W := W.generated.trans (span_mono Set.inter_subset_left)

noncomputable def rank (W : Flat K S) := Module.finrank K W.space

variable {n : ℕ} (v : Fin n → E)

noncomputable def deleted (W : Flat K S) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => v i ∉ W.space

@[simp] theorem mem_deleted (W : Flat K S) (i : Fin n) :
    i ∈ deleted v W ↔ v i ∉ W.space := by
  classical
  simp [deleted]

def restore (hv : ∀ i, v i ∈ S) (I : Finset (Fin n)) : Flat K S where
  space := span K (v '' (↑Iᶜ : Set (Fin n)))
  generated := by
    apply span_mono
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨hv i, subset_span ⟨i, hi, rfl⟩⟩

theorem restore_rank (hv : ∀ i, v i ∈ S) (I : Finset (Fin n)) :
    LinearIndependent K v → rank (K := K) (restore v hv I) = n - I.card := by
  intro h
  change Module.finrank K (span K (v '' (↑Iᶜ : Set (Fin n)))) = _
  rw [Set.image_eq_range]
  simpa [Function.comp_def] using finrank_span_eq_card
    (h.comp (fun x : ↥(Iᶜ : Finset (Fin n)) => x.val) Subtype.val_injective)

theorem deleted_restore (hv : ∀ i, v i ∈ S) (hi : LinearIndependent K v)
    (I : Finset (Fin n)) : deleted v (restore (K := K) v hv I) = I := by
  ext i
  rw [mem_deleted]
  change v i ∉ span K (v '' (↑Iᶜ : Set (Fin n))) ↔ i ∈ I
  constructor
  · intro hn
    by_contra hx
    exact hn (subset_span ⟨i, by simpa using hx, rfl⟩)
  · intro hx
    exact hi.notMem_span_image (by simpa using hx)

theorem restore_deleted (hv : ∀ i, v i ∈ S)
    (h : ∀ x ∈ S, ∃ i, ∃ c : K, c • v i = x)
    (W : Flat K S) : restore v hv (deleted v W) = W := by
  apply Flat.ext
  change span K (v '' (↑(deleted v W)ᶜ : Set (Fin n))) = W.space
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    simpa using hi
  · refine W.generated.trans (span_le.mpr ?_)
    rintro x ⟨hx, hW⟩
    obtain ⟨i, c, rfl⟩ := h x hx
    by_cases hc : c = 0
    · simp [hc]
    have hm : v i ∈ W.space := by
      simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using W.space.smul_mem c⁻¹ hW
    exact Submodule.smul_mem _ c (subset_span ⟨i, by simpa using hm, rfl⟩)

noncomputable def iso (hv : ∀ i, v i ∈ S) (hi : LinearIndependent K v)
    (h : ∀ x ∈ S, ∃ i, ∃ c : K, c • v i = x) :
    Flat K S ≃o Finset (Fin n) where
  toFun := deleted v
  invFun := restore v hv
  left_inv := restore_deleted v hv h
  right_inv := deleted_restore v hv hi
  map_rel_iff' := by
    intro X Y
    change deleted v X ⊆ deleted v Y ↔ Y.space ≤ X.space
    constructor
    · intro hxy
      have ht : (restore (K := K) v hv (deleted v Y)).space ≤
          (restore (K := K) v hv (deleted v X)).space := by
        exact span_mono (Set.image_mono (Finset.coe_subset.mpr (compl_le_compl hxy)))
      simpa only [restore_deleted v hv h] using ht
    · intro hxy i hix
      exact (mem_deleted v Y i).mpr (fun hiy => (mem_deleted v X i).mp hix (hxy hiy))

theorem ordinary (hv : ∀ i, v i ∈ S) (hi : LinearIndependent K v)
    (h : ∀ x ∈ S, ∃ i, ∃ c : K, c • v i = x) :
    Ordinary n (rank : Flat K S → ℕ) := by
  refine ⟨iso v hv hi h, fun W => ?_⟩
  change rank W = n - (deleted v W).card
  have hdim := restore_rank v hv (deleted v W) hi
  rwa [restore_deleted v hv h] at hdim

end GrossCrossings.Directional.WindowFlats
