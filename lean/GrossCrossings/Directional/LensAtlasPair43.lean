import GrossCrossings.Directional.LensAtlas43

/-! # Charts on a product skeleton for translation in the first factor

The two supports share one list of parameters indexed by their disjoint
sum. Time occupies one further parameter. Both tags are sums of first-factor
coordinates, so changing the second point has no effect on them.
-/

noncomputable section

namespace GrossCrossings.Directional.LensAtlasPair43

open LensSphere31 LensJoinAction41 LensThreshold37 LensJoinDim41 LensOrbitBatch40
open LensAtlas43 (disjoint_translate)
open scoped Classical

abbrev V (p N : ℕ) := Fin N × C p
abbrev U (k : ℕ) := (Fin (k + 2) → ℝ) × ℝ
abbrev W (p N : ℕ) := ((V p N → ℝ) × (V p N → ℝ)) × ℝ
abbrev I (p N : ℕ) := (Finset (V p N) × Finset (V p N)) × C p

/-- One slot for each vertex, with a harmless default for oversized index sets. -/
private def slot {A : Type} (k : ℕ) (s : Finset A) : s → Fin (k + 2) :=
  if h : s.card ≤ k + 2 then
    (Fin.castLEEmb h) ∘ (Fintype.equivFinOfCardEq (Fintype.card_coe s))
  else fun _ => 0

section Coordinates

variable {A : Type} {k : ℕ} {s : Finset A}

private theorem inj_slot (h : s.card ≤ k + 2) : Function.Injective (slot k s) := by
  unfold slot
  rw [dif_pos h]
  exact (Fin.castLEEmb h).injective.comp (Equiv.injective _)

/-- Copy the supported coordinates and fill unused slots with zero. -/
private def pad (k : ℕ) (s : Finset A) (x : A → ℝ) (j : Fin (k + 2)) : ℝ :=
  if h : ∃ i : s, slot k s i = j then x h.choose.val else 0

private theorem pad_slot (hs : s.card ≤ k + 2) (x : A → ℝ) (i : s) :
    pad k s x (slot k s i) = x i.val := by
  have h : ∃ j : s, slot k s j = slot k s i := ⟨i, rfl⟩
  unfold pad
  rw [dif_pos h, inj_slot hs h.choose_spec]

private theorem pad_mem (k : ℕ) (s : Finset A) {x : A → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (t : unitInterval) :
    (pad k s x, (t : ℝ)) ∈ Set.Icc (0 : U k) 1 := by
  have h (j : Fin (k + 2)) : pad k s x j ∈ Set.Icc (0 : ℝ) 1 := by
    unfold pad
    split
    · exact hx _
    exact ⟨le_rfl, zero_le_one⟩
  exact ⟨⟨fun j => (h j).1, t.property.1⟩, fun j => (h j).2, t.property.2⟩

private def coord (k : ℕ) (s : Finset A) (i : A) (z : U k) : ℝ :=
  if hi : i ∈ s then z.1 (slot k s ⟨i, hi⟩) else 0

private def read (k : ℕ) (s r : Finset A) (e : Equiv.Perm A) (z : U k) :
    ((A → ℝ) × (A → ℝ)) × ℝ :=
  ((fun i => coord k (s.disjSum r) (.inl (e.symm i)) z,
    fun i => coord k (s.disjSum r) (.inr i) z), z.2)

private def tag (s : Finset A) (e : Equiv.Perm A) (y : ((A → ℝ) × (A → ℝ)) × ℝ) : ℝ :=
  ∑ i ∈ s, y.1.1 (e i)

private theorem read_pad {r : Finset A} (hs : (s.disjSum r).card ≤ k + 2)
    (e : Equiv.Perm A) {x y : A → ℝ} (hx : ∀ i ∉ s, x i = 0) (hy : ∀ i ∉ r, y i = 0)
    (t : ℝ) :
    read k s r e (pad k (s.disjSum r) (Sum.elim x y), t) = ((x ∘ e.symm, y), t) := by
  have H (i : A ⊕ A) :
      coord k (s.disjSum r) i (pad k (s.disjSum r) (Sum.elim x y), t) = Sum.elim x y i := by
    unfold coord
    split
    · exact pad_slot hs (Sum.elim x y) _
    · rename_i hi
      cases i with
      | inl i => exact (hx i (by simpa using hi)).symm
      | inr i => exact (hy i (by simpa using hi)).symm
  exact Prod.ext (Prod.ext (funext fun i => H (.inl (e.symm i)))
    (funext fun i => H (.inr i))) rfl

private theorem smooth_coord (k : ℕ) (s : Finset A) (i : A) :
    ContDiff ℝ 1 (coord k s i) := by
  unfold coord
  by_cases hi : i ∈ s
  · simp only [dif_pos hi]
    exact (contDiff_apply ℝ ℝ _).comp contDiff_fst
  · simp only [dif_neg hi]
    exact contDiff_const

variable [Fintype A]

private theorem smooth_read (k : ℕ) (s r : Finset A) (e : Equiv.Perm A) :
    ContDiff ℝ 1 (read k s r e) :=
  ((contDiff_pi.mpr fun i => smooth_coord k (s.disjSum r) (.inl (e.symm i))).prodMk
    (contDiff_pi.mpr fun i => smooth_coord k (s.disjSum r) (.inr i))).prodMk contDiff_snd

private theorem smooth_tag (s : Finset A) (e : Equiv.Perm A) :
    ContDiff ℝ 1 (tag s e) :=
  ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ (e i)).comp (contDiff_fst.comp contDiff_fst)

private def chart (k : ℕ) (s r : Finset A) (e : Equiv.Perm A) :
    Chart (U k) (((A → ℝ) × (A → ℝ)) × ℝ) where
  K := (Set.Icc 0 1 ∩ {z | tag s 1 (read k s r 1 z) = 1 ∧ tag s e (read k s r 1 z) = 0}) ∩
    {z | tag s 1 (read k s r e z) = 0 ∧ tag s e (read k s r e z) = 1}
  g₀ := read k s r 1
  g₁ := read k s r e
  β₀ := tag s 1
  β₁ := tag s e
  compact := by
    have h (a b : Equiv.Perm A) (c : ℝ) : IsClosed {z | tag s a (read k s r b z) = c} :=
      isClosed_eq ((smooth_tag s a).continuous.comp (smooth_read k s r b).continuous)
        continuous_const
    exact (isCompact_Icc.inter_right ((h 1 1 1).inter (h e 1 0))).inter_right
      ((h 1 e 0).inter (h e e 1))
  hg₀ := smooth_read _ _ _ _
  hg₁ := smooth_read _ _ _ _
  hb₀ := smooth_tag _ _
  hb₁ := smooth_tag _ _
  h0 _ hz := hz.1.2
  h1 _ hz := hz.2

end Coordinates

theorem finrank_U (k : ℕ) : Module.finrank ℝ (U k) = k + 3 := by
  unfold U
  rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, Module.finrank_self]

def atlas (p N k : ℕ) [Fintype (C p)] (i : I p N) : Chart (U k) (W p N) :=
  chart k i.1.1 i.1.2 (perm p N i.2)

variable {p N k : ℕ} [Fintype (C p)]

/-- Both tags ignore the right-hand array on the entire ambient space. -/
theorem beta_right (k : ℕ) (i : I p N) (x y y' : V p N → ℝ) (t : ℝ) :
    (atlas p N k i).β₀ ((x, y), t) = (atlas p N k i).β₀ ((x, y'), t) ∧
    (atlas p N k i).β₁ ((x, y), t) = (atlas p N k i).β₁ ((x, y'), t) :=
  ⟨rfl, rfl⟩

private theorem sum_arr (x : J p N) : ∑ i, arr x i = 1 :=
  (Fintype.sum_prod_type (arr x)).trans x.property.sum_one

private theorem off (x : J p N) (i : Fin N × C p) (hi : i ∉ support (arr x)) :
    arr x i = 0 :=
  le_antisymm (le_of_not_gt fun h => hi (mem_support.mpr h)) (x.property.nonneg _ _)

private theorem sum_on (x : J p N) : ∑ i ∈ support (arr x), arr x i = 1 :=
  (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => off x i hi).trans (sum_arr x)

private theorem in_cube (x : J p N) (i : V p N) : arr x i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨x.property.nonneg _ _, ?_⟩
  exact (Finset.single_le_sum (f := arr x) (fun j _ => x.property.nonneg j.1 j.2)
    (Finset.mem_univ i)).trans_eq (sum_arr x)

private theorem tags (x y : J p N) (g : C p) (hg : g ≠ 1) (t : ℝ) :
    let s := support (arr x)
    let e := perm p N g
    (tag s 1 ((arr x, arr y), t) = 1 ∧ tag s e ((arr x, arr y), t) = 0) ∧
    (tag s 1 ((arr (act g x), arr y), t) = 0 ∧ tag s e ((arr (act g x), arr y), t) = 1) := by
  refine ⟨⟨sum_on x, Finset.sum_eq_zero (disjoint_translate x g hg)⟩, ?_, ?_⟩
  · exact Finset.sum_eq_zero (disjoint_translate x g⁻¹ (inv_ne_one.mpr hg))
  · refine Eq.trans (Finset.sum_congr rfl ?_) (sum_on x)
    rintro ⟨j, a⟩ _
    exact act_apply g x j a

/-- A pair of total face dimension at most `k` uses at most `k+2` slots. -/
theorem cover (x y : J p N) (h : dim x.val + dim y.val ≤ k) (t : unitInterval)
    (g : C p) (hg : g ≠ 1) :
    ∃ i : I p N, ∃ z ∈ (atlas p N k i).K,
      (atlas p N k i).g₀ z = ((arr x, arr y), (t : ℝ)) ∧
      (atlas p N k i).g₁ z = ((arr (act g x), arr y), (t : ℝ)) := by
  let s := support (arr x)
  let r := support (arr y)
  let e := perm p N g
  have hs : (s.disjSum r).card ≤ k + 2 := by
    rw [Finset.card_disjSum, LensJoinBand41.card_support, LensJoinBand41.card_support,
      ← dim_add_one x.property, ← dim_add_one y.property]
    omega
  have hw : ∀ i, Sum.elim (arr x) (arr y) i ∈ Set.Icc (0 : ℝ) 1 := by
    rintro (i|i)
    · exact in_cube x i
    · exact in_cube y i
  let z : U k := (pad k (s.disjSum r) (Sum.elim (arr x) (arr y)), (t : ℝ))
  have h₀ : read k s r 1 z = ((arr x, arr y), (t : ℝ)) :=
    read_pad hs 1 (off x) (off y) t
  have h₁ : read k s r e z = ((arr (act g x), arr y), (t : ℝ)) :=
    read_pad hs e (off x) (off y) t
  refine ⟨((s, r), g), z, ?_, h₀, h₁⟩
  change (z ∈ Set.Icc 0 1 ∧ tag s 1 (read k s r 1 z) = 1 ∧ tag s e (read k s r 1 z) = 0) ∧
    tag s 1 (read k s r e z) = 0 ∧ tag s e (read k s r e z) = 1
  rw [h₀, h₁]
  have ht := tags x y g hg t
  exact ⟨⟨pad_mem k (s.disjSum r) hw t, ht.1⟩, ht.2⟩

#print axioms atlas
#print axioms finrank_U
#print axioms beta_right
#print axioms cover

end GrossCrossings.Directional.LensAtlasPair43
