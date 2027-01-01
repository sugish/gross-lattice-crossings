import GrossCrossings.Directional.LensProductDomain43
import GrossCrossings.Directional.LensJoinBand41
import Mathlib.Data.Fintype.EquivFin

/-! # Affine charts of the product skeleton with one parameter for time

Delete a positive coordinate from each factor and use the two unit-sum
equations to recover them. The disjoint sum of the remaining supports
has at most `k` elements. An optional slot records whether a vertex is
retained. This also works for `k = 0`.
-/

noncomputable section

namespace GrossCrossings.Directional.LensThinAtlas44

open LensSphere31 LensJoinAction41 LensThreshold37 LensJoinDim41 LensProductDomain43
open scoped Classical

abbrev U (k : ℕ) := (Fin k → ℝ) × ℝ

theorem finrank_U (k : ℕ) : Module.finrank ℝ (U k) = k + 1 := by
  unfold U
  rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, Module.finrank_self]

variable {k : ℕ} {A : Type}

private def read (j : Option (Fin k)) (w : Fin k → ℝ) : ℝ :=
  j.elim 0 w

/-- Assign separate slots to a small support and extend the parameter by zeros. -/
private theorem encode (s : Finset A) (hs : s.card ≤ k) (f : A → ℝ)
    (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (c : A → Option (Fin k)) (w : Fin k → ℝ), w ∈ Set.Icc 0 1 ∧
      ∀ i, read (c i) w = if i ∈ s then f i else 0 := by
  let e : s ↪ Fin k := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).toEmbedding.trans
    (Fin.castLEEmb hs)
  let c (i : A) := if h : i ∈ s then some (e ⟨i, h⟩) else none
  let w (j : Fin k) := if h : ∃ i : s, e i = j then f h.choose.val else 0
  have hw (j : Fin k) : w j ∈ Set.Icc (0 : ℝ) 1 := by
    unfold w
    split
    · exact hf _
    exact ⟨le_rfl, zero_le_one⟩
  refine ⟨c, w, ⟨fun j => (hw j).1, fun j => (hw j).2⟩, ?_⟩
  intro i
  by_cases hi : i ∈ s
  · have h : ∃ a : s, e a = e ⟨i, hi⟩ := ⟨⟨i, hi⟩, rfl⟩
    simp only [c, dif_pos hi, if_pos hi]
    change w (e ⟨i, hi⟩) = f i
    unfold w
    rw [dif_pos h, e.injective h.choose_spec]
  · simp only [c, dif_neg hi, if_neg hi]
    rfl

private theorem smooth_read (j : Option (Fin k)) :
    ContDiff ℝ 1 (fun z : U k => read j z.1) := by
  cases j with
  | none => exact contDiff_const
  | some i => exact (contDiff_apply ℝ ℝ i).comp contDiff_fst

variable [Fintype A]

private def restore (a : A) (c : A → Option (Fin k)) (z : U k) (i : A) : ℝ :=
  if i = a then 1 - ∑ j ∈ Finset.univ.erase a, read (c j) z.1 else read (c i) z.1

private theorem smooth_restore (a : A) (c : A → Option (Fin k)) :
    ContDiff ℝ 1 (restore a c) := by
  apply contDiff_pi.mpr
  intro i
  by_cases hi : i = a
  · simp only [restore, if_pos hi]
    exact contDiff_const.sub (ContDiff.sum fun j _ => smooth_read (c j))
  · simp only [restore, if_neg hi]
    exact smooth_read _

private theorem restore_eq (a : A) (c : A → Option (Fin k)) (z : U k) (f : A → ℝ)
    (hf : ∑ i, f i = 1) (hc : ∀ i, i ≠ a → read (c i) z.1 = f i) :
    restore a c z = f := by
  funext i
  unfold restore
  split
  · rename_i he
    subst i
    have hsum : (∑ j ∈ Finset.univ.erase a, read (c j) z.1) =
        ∑ j ∈ Finset.univ.erase a, f j :=
      Finset.sum_congr rfl fun j hj => hc j (Finset.mem_erase.mp hj).1
    rw [hsum, sub_eq_iff_eq_add, Finset.add_sum_erase _ _ (Finset.mem_univ a), hf]
  · exact hc i ‹i ≠ a›

private abbrev Index (A : Type) (k : ℕ) := (A × A) × ((A ⊕ A) → Option (Fin k))

private def point (i : Index A k) (z : U k) : ((A → ℝ) × (A → ℝ)) × ℝ :=
  ((restore i.1.1 (i.2 ∘ Sum.inl) z, restore i.1.2 (i.2 ∘ Sum.inr) z), z.2)

private theorem smooth_point (i : Index A k) : ContDiff ℝ 1 (point i) :=
  ((smooth_restore _ _).prodMk (smooth_restore _ _)).prodMk contDiff_snd

variable {p N : ℕ} [Fintype (C p)]

private theorem sum_arr (x : J p N) : ∑ i, arr x i = 1 :=
  (Fintype.sum_prod_type (arr x)).trans x.property.sum_one

private theorem in_cube (x : J p N) (i : Fin N × C p) : arr x i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨x.property.nonneg _ _, ?_⟩
  exact (Finset.single_le_sum (f := arr x) (fun j _ => x.property.nonneg j.1 j.2)
    (Finset.mem_univ i)).trans_eq (sum_arr x)

private theorem retain (x : J p N) (a i : Fin N × C p) (hi : i ≠ a) :
    (if i ∈ (support (arr x)).erase a then arr x i else 0) = arr x i := by
  split
  · rfl
  · rename_i h
    exact le_antisymm (x.property.nonneg _ _)
      (le_of_not_gt fun hp => h (Finset.mem_erase.mpr ⟨hi, mem_support.mpr hp⟩))

/-- A finite family of smooth maps covers the embedded cylinder using
one real parameter per face dimension and one for the common time. -/
theorem atlas (p N k : ℕ) [Fintype (C p)] :
    ∃ (I : Type) (_ : Finite I) (K : I → Set (U k)) (g : I → U k → Ambient p N),
      (∀ i, IsCompact (K i)) ∧ (∀ i, ContDiff ℝ 1 (g i)) ∧
      ∀ (x : B p N k) (t : unitInterval), ∃ i, ∃ z ∈ K i, g i z = emb (x, t) := by
  refine ⟨Index (Fin N × C p) k, inferInstance, fun _ => Set.Icc 0 1, point,
    fun _ => isCompact_Icc, smooth_point, ?_⟩
  intro x t
  let l := x.val.1
  let r := x.val.2
  obtain ⟨a, ha⟩ := LensJoinBand41.support_nonempty l
  obtain ⟨b, hb⟩ := LensJoinBand41.support_nonempty r
  let s := (support (arr l)).erase a
  let u := (support (arr r)).erase b
  have hs : (s.disjSum u).card ≤ k := by
    rw [Finset.card_disjSum, Finset.card_erase_of_mem ha, Finset.card_erase_of_mem hb,
      LensJoinBand41.card_support, LensJoinBand41.card_support]
    exact x.property
  obtain ⟨c, w, hw, hc⟩ := encode (s.disjSum u) hs (Sum.elim (arr l) (arr r))
    (Sum.rec (in_cube l) (in_cube r))
  let z : U k := (w, (t : ℝ))
  refine ⟨((a, b), c), z, ⟨⟨hw.1, t.property.1⟩, hw.2, t.property.2⟩,
    Prod.ext (Prod.ext ?_ ?_) rfl⟩
  · refine restore_eq a (c ∘ Sum.inl) z (arr l) (sum_arr l) ?_
    intro i hi
    change read (c (.inl i)) w = arr l i
    rw [hc]
    simpa [s] using retain l a i hi
  · refine restore_eq b (c ∘ Sum.inr) z (arr r) (sum_arr r) ?_
    intro i hi
    change read (c (.inr i)) w = arr r i
    rw [hc]
    simpa [u] using retain r b i hi

#print axioms finrank_U
#print axioms atlas

end GrossCrossings.Directional.LensThinAtlas44
