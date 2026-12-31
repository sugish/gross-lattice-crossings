import GrossCrossings.Directional.LensJoinBand41
import GrossCrossings.Directional.LensOrbitBatch40
import Mathlib.Data.Fintype.EquivFin

/-! # A finite family of charts for pairs of distinct translates in a cyclic join

A point of face dimension at most `k` has at most `k + 1` positive coordinates.
We use those coordinates and time as parameters. For each proposed support
and group element the two tags sum over that support and its translate.
Restricting the parameter cube to the tag equations makes every index legal,
including cases where the compact parameter set is empty.
-/

noncomputable section

namespace GrossCrossings.Directional.LensAtlas43

open LensSphere31 LensJoinAction41 LensThreshold37 LensJoinDim41 LensOrbitBatch40
open scoped Classical

abbrev U (k : ℕ) := (Fin (k + 1) → ℝ) × ℝ
abbrev W (p N : ℕ) := ((Fin N × C p) → ℝ) × ℝ
abbrev I (p N : ℕ) := Finset (Fin N × C p) × C p

/-- One slot for each vertex, with a harmless default for oversized index sets. -/
private def slot {V : Type} (k : ℕ) (s : Finset V) : s → Fin (k + 1) :=
  if h : s.card ≤ k + 1 then
    (Fin.castLEEmb h) ∘ (Fintype.equivFinOfCardEq (Fintype.card_coe s))
  else fun _ => 0

section Coordinates

variable {V : Type} {k : ℕ} {s : Finset V}

private theorem inj_slot (h : s.card ≤ k + 1) : Function.Injective (slot k s) := by
  unfold slot
  rw [dif_pos h]
  exact (Fin.castLEEmb h).injective.comp (Equiv.injective _)

/-- Copy the supported coordinates and fill unused slots with zero. -/
private def pad (k : ℕ) (s : Finset V) (x : V → ℝ) (j : Fin (k + 1)) : ℝ :=
  if h : ∃ i : s, slot k s i = j then x h.choose.val else 0

private theorem pad_slot (hs : s.card ≤ k + 1) (x : V → ℝ) (i : s) :
    pad k s x (slot k s i) = x i.val := by
  have h : ∃ j : s, slot k s j = slot k s i := ⟨i, rfl⟩
  unfold pad
  rw [dif_pos h, inj_slot hs h.choose_spec]

private theorem pad_mem (k : ℕ) (s : Finset V) {x : V → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (t : unitInterval) :
    (pad k s x, (t : ℝ)) ∈ Set.Icc (0 : U k) 1 := by
  have h (j : Fin (k + 1)) : pad k s x j ∈ Set.Icc (0 : ℝ) 1 := by
    unfold pad
    split
    · exact hx _
    exact ⟨le_rfl, zero_le_one⟩
  exact ⟨⟨fun j => (h j).1, t.property.1⟩, fun j => (h j).2, t.property.2⟩

private def coord (k : ℕ) (s : Finset V) (i : V) (z : U k) : ℝ :=
  if hi : i ∈ s then z.1 (slot k s ⟨i, hi⟩) else 0

private def read (k : ℕ) (s : Finset V) (e : Equiv.Perm V) (z : U k) : (V → ℝ) × ℝ :=
  (fun i => coord k s (e.symm i) z, z.2)

private def tag (s : Finset V) (e : Equiv.Perm V) (y : (V → ℝ) × ℝ) : ℝ :=
  ∑ i ∈ s, y.1 (e i)

private theorem read_pad (hs : s.card ≤ k + 1) (e : Equiv.Perm V) {x : V → ℝ}
    (hx : ∀ i ∉ s, x i = 0) (t : ℝ) :
    read k s e (pad k s x, t) = (x ∘ e.symm, t) := by
  refine Prod.ext ?_ rfl
  funext i
  change coord k s (e.symm i) _ = x (e.symm i)
  unfold coord
  split
  · exact pad_slot hs x _
  · rename_i hi
    exact (hx _ hi).symm

private theorem smooth_coord (k : ℕ) (s : Finset V) (i : V) :
    ContDiff ℝ 1 (coord k s i) := by
  unfold coord
  by_cases hi : i ∈ s
  · simp only [dif_pos hi]
    exact (contDiff_apply ℝ ℝ _).comp contDiff_fst
  · simp only [dif_neg hi]
    exact contDiff_const

variable [Fintype V]

private theorem smooth_read (k : ℕ) (s : Finset V) (e : Equiv.Perm V) :
    ContDiff ℝ 1 (read k s e) :=
  (contDiff_pi.mpr fun i => smooth_coord k s (e.symm i)).prodMk contDiff_snd

private theorem smooth_tag (s : Finset V) (e : Equiv.Perm V) :
    ContDiff ℝ 1 (tag s e) :=
  ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ (e i)).comp contDiff_fst

private def chart (k : ℕ) (s : Finset V) (e : Equiv.Perm V) :
    Chart (U k) ((V → ℝ) × ℝ) where
  K := (Set.Icc 0 1 ∩ {z | tag s 1 (read k s 1 z) = 1 ∧ tag s e (read k s 1 z) = 0}) ∩
    {z | tag s 1 (read k s e z) = 0 ∧ tag s e (read k s e z) = 1}
  g₀ := read k s 1
  g₁ := read k s e
  β₀ := tag s 1
  β₁ := tag s e
  compact := by
    have h (a b : Equiv.Perm V) (c : ℝ) : IsClosed {z | tag s a (read k s b z) = c} :=
      isClosed_eq ((smooth_tag s a).continuous.comp (smooth_read k s b).continuous)
        continuous_const
    exact (isCompact_Icc.inter_right ((h 1 1 1).inter (h e 1 0))).inter_right
      ((h 1 e 0).inter (h e e 1))
  hg₀ := smooth_read _ _ _
  hg₁ := smooth_read _ _ _
  hb₀ := smooth_tag _ _
  hb₁ := smooth_tag _ _
  h0 _ hz := hz.1.2
  h1 _ hz := hz.2

end Coordinates

theorem finrank_U (k : ℕ) : Module.finrank ℝ (U k) = k + 2 := by
  unfold U
  rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, Module.finrank_self]

/-- The indices are the possible supports paired with the translating element. -/
def atlas (p N k : ℕ) [Fintype (C p)] (i : I p N) : Chart (U k) (W p N) :=
  chart k i.1 (perm p N i.2)

variable {p N k : ℕ} [Fintype (C p)]

private theorem sum_arr (x : J p N) : ∑ i, arr x i = 1 :=
  (Fintype.sum_prod_type (arr x)).trans x.property.sum_one

private theorem off (x : J p N) (i : Fin N × C p) (hi : i ∉ support (arr x)) :
    arr x i = 0 :=
  le_antisymm (le_of_not_gt fun h => hi (mem_support.mpr h)) (x.property.nonneg _ _)

private theorem sum_on (x : J p N) : ∑ i ∈ support (arr x), arr x i = 1 :=
  (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => off x i hi).trans (sum_arr x)

/-- No positive label remains positive after nonidentity translation. -/
theorem disjoint_translate (x : J p N) (g : C p) (hg : g ≠ 1)
    (i : Fin N × C p) (hi : i ∈ support (arr x)) : arr x (perm p N g i) = 0 := by
  rcases i with ⟨j, a⟩
  rw [mem_support] at hi
  refine le_antisymm (le_of_not_gt fun h => hg ?_) (x.property.nonneg _ _)
  exact mul_right_cancel ((x.property.single j (g * a) a h hi).trans (one_mul a).symm)

private theorem tags (x : J p N) (g : C p) (hg : g ≠ 1) (t : ℝ) :
    let s := support (arr x)
    let e := perm p N g
    (tag s 1 (arr x, t) = 1 ∧ tag s e (arr x, t) = 0) ∧
    (tag s 1 (arr (act g x), t) = 0 ∧ tag s e (arr (act g x), t) = 1) := by
  refine ⟨⟨sum_on x, Finset.sum_eq_zero (disjoint_translate x g hg)⟩, ?_, ?_⟩
  · exact Finset.sum_eq_zero (disjoint_translate x g⁻¹ (inv_ne_one.mpr hg))
  · refine Eq.trans (Finset.sum_congr rfl ?_) (sum_on x)
    rintro ⟨j, a⟩ _
    exact act_apply g x j a

/-- Every point in the skeleton and its nontrivial translate occur at the
same chart parameter, with their common time coordinate unchanged. -/
theorem cover (x : J p N) (hx : dim x.val ≤ k) (t : unitInterval) (g : C p) (hg : g ≠ 1) :
    ∃ i : I p N, ∃ z ∈ (atlas p N k i).K,
      (atlas p N k i).g₀ z = (arr x, (t : ℝ)) ∧
      (atlas p N k i).g₁ z = (arr (act g x), (t : ℝ)) := by
  let s := support (arr x)
  let e := perm p N g
  have hs : s.card ≤ k + 1 := by
    rw [LensJoinBand41.card_support, ← dim_add_one x.property]
    exact Nat.succ_le_succ hx
  have hw (i : Fin N × C p) : arr x i ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨x.property.nonneg _ _, ?_⟩
    exact (Finset.single_le_sum (f := arr x) (fun j _ => x.property.nonneg j.1 j.2)
      (Finset.mem_univ i)).trans_eq (sum_arr x)
  let z : U k := (pad k s (arr x), (t : ℝ))
  have h₀ : read k s 1 z = (arr x, (t : ℝ)) := read_pad hs 1 (off x) t
  have h₁ : read k s e z = (arr (act g x), (t : ℝ)) := read_pad hs e (off x) t
  refine ⟨(s, g), z, ?_, h₀, h₁⟩
  change (z ∈ Set.Icc 0 1 ∧ tag s 1 (read k s 1 z) = 1 ∧ tag s e (read k s 1 z) = 0) ∧
    tag s 1 (read k s e z) = 0 ∧ tag s e (read k s e z) = 1
  rw [h₀, h₁]
  have ht := tags x g hg t
  exact ⟨⟨pad_mem k s hw t, ht.1⟩, ht.2⟩

#print axioms atlas
#print axioms finrank_U
#print axioms disjoint_translate
#print axioms cover

end GrossCrossings.Directional.LensAtlas43
