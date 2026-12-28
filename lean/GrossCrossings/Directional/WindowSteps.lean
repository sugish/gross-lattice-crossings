import GrossCrossings.Directional.WindowInduction
import GrossCrossings.Directional.WindowAvoidance
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Set.Finite.Powerset

/-!
# Geometry of the intervals of a finite configuration

Work over any field and allow an infinite-dimensional ambient space.
Every reverse interval [a,b] has an element X of rank r(a)-1. A generator
of a outside X gives the rank-one extension of b required in the induction.
-/

namespace GrossCrossings.Directional.WindowFlats

open Finset Submodule WindowInduction

variable {K : Type*} [Field K] {E : Type*} [AddCommGroup E] [Module K E]
    {S : Set E}

/-- A flat is determined by the subset of the configuration that it contains. -/
theorem finite_flats (hs : S.Finite) : Finite (Flat K S) := by
  let data := fun X : Flat K S => S ∩ (X.space : Set E)
  refine Finite.of_finite_univ (Set.Finite.of_injOn (f := data) ?_ ?_ hs.powerset)
  · exact fun _ _ => Set.inter_subset_left
  · intro X _ Y _ h
    apply Flat.ext
    calc
      X.space = span K (data X) := (generates X).symm
      _ = span K (data Y) := congrArg (span K) h
      _ = Y.space := generates Y

theorem finite_space (hs : S.Finite) (X : Flat K S) : Module.Finite K X.space := by
  rw [← generates X]
  exact Module.Finite.span_of_finite K (hs.subset Set.inter_subset_left)

theorem strict_rank (hs : S.Finite) : StrictAnti (rank : Flat K S → ℕ) := by
  intro X Y h
  let _ := finite_space hs X
  exact Submodule.finrank_lt_finrank_of_lt
    (show Y.space < X.space from ⟨h.le, fun g => h.not_ge g⟩)

theorem extend_rank (hs : S.Finite) (X : Flat K S) {y : E} (hy : y ∈ S)
    (hn : y ∉ X.space) : rank (X ⊓ extraLine y hy) = rank X + 1 := by
  let _ := finite_space hs X
  have he := Submodule.finrank_sup_add_finrank_inf_eq X.space (span K {y})
  have hd : X.space ⊓ span K {y} = ⊥ := (disjoint_span_singleton_of_notMem hn).eq_bot
  have hy0 : y ≠ 0 := fun hz => hn (hz.symm ▸ X.space.zero_mem)
  rw [hd, finrank_span_singleton hy0, finrank_bot, add_zero] at he
  exact he

theorem outside {a x : Flat K S} (h : a < x) :
    ∃ y ∈ S, y ∈ a.space ∧ y ∉ x.space := by
  by_contra! hn
  refine h.not_ge (show a.space ≤ x.space from a.generated.trans (span_le.mpr ?_))
  exact fun z hz => hn z hz.1 hz.2

theorem extension_eq {x : Flat K S} {y : E} (hy : y ∈ S) (hxy : y ∈ x.space) :
    x ⊓ extraLine (K := K) y hy = x := by
  exact inf_eq_left.mpr ((span_singleton_le_iff_mem y x.space).mpr hxy)

variable [Fintype (Flat K S)] [DecidableEq (Flat K S)] [DecidableLE (Flat K S)]

/-- The dimension condition for every avoiding hyperplane is automatic. -/
theorem other_rank (hs : S.Finite) (a b : Flat K S) {y : E} (hy : y ∈ S)
    (X : Flat K S) (h : X ∈ other a b (b ⊓ extraLine y hy)) :
    rank X + 1 = rank a := by
  obtain ⟨hne, hmem⟩ := mem_erase.mp h
  obtain ⟨hxb, hxa⟩ := (mem_filter.mp hmem).2
  rw [← inf_assoc, inf_eq_left.mpr hxb] at hxa
  have hny : y ∉ X.space := by
    intro hm
    exact hne ((extension_eq hy hm).symm.trans hxa)
  exact (extend_rank hs X hy hny).symm.trans (congrArg rank hxa)

theorem interval_steps (hs : S.Finite) (a b : Flat K S) (hab : a < b) :
    ∃ e, Step rank a b e := by
  classical
  let T := univ.filter (fun X => a < X ∧ X ≤ b)
  have hT : T.Nonempty := ⟨b, mem_filter.mpr ⟨mem_univ _, hab, le_rfl⟩⟩
  obtain ⟨X, hx, hmax⟩ := exists_max_image T rank hT
  obtain ⟨hax, hxb⟩ := (mem_filter.mp hx).2
  obtain ⟨y, hy, hya, hyx⟩ := outside hax
  let l : Flat K S := extraLine y hy
  have hal : a ≤ l := (span_singleton_le_iff_mem y a.space).mpr hya
  have hxa : X ⊓ l = a := by
    have hle : a ≤ X ⊓ l := le_inf hax.le hal
    by_contra hne
    have ht : X ⊓ l ∈ T := mem_filter.mpr
      ⟨mem_univ _, lt_of_le_of_ne hle (Ne.symm hne), inf_le_left.trans hxb⟩
    have he : rank (X ⊓ l) = rank X + 1 := extend_rank hs X hy hyx
    exact (Nat.not_succ_le_self _) (he ▸ hmax _ ht)
  have hyb : y ∉ b.space := fun h => hyx ((show b.space ≤ X.space from hxb) h)
  refine ⟨b ⊓ l, le_inf hab.le hal, inf_le_left, extend_rank hs b hy hyb,
    ⟨X, mem_erase.mpr ⟨hax.ne', mem_filter.mpr ⟨mem_univ _, hxb, ?_⟩⟩⟩,
    other_rank hs a b hy⟩
  rw [← inf_assoc, inf_eq_left.mpr hxb, hxa]

variable [LocallyFiniteOrder (Flat K S)]

theorem interval_bound (hs : S.Finite) {a b : Flat K S} (hab : a ≤ b)
    {j : ℕ} (hj : rank b < j) (hja : j ≤ rank a) :
    Bound rank a b j :=
  universal (strict_rank hs) (interval_steps hs) hab hj hja

end GrossCrossings.Directional.WindowFlats
