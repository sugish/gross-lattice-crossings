import GrossCrossings.Directional.LensJoinAction41

/-! # Frames on pairs of cyclic joins

Projecting a positive vertex to its slot gives a bijection with the
active slots. Each nonempty support has trivial stabilizer because the
action preserves slots and is free on labels.
-/

noncomputable section

namespace GrossCrossings.Directional.LensJoinBand41

open LensSphere31 LensJoinModel41 LensJoinAction41 LensJoinDim41 LensThreshold37
open LensFlag37 LensSkeleton36

variable {p N : ℕ} [Fintype (C p)]

theorem card_support (x : J p N) :
    (support (arr x)).card = (active x.val).card := by
  refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
  · rintro ⟨i, g⟩ h
    apply mem_active.mpr
    exact (mem_support.mp h).trans_le (Finset.single_le_sum (f := x.val i)
      (fun k _ => x.property.nonneg i k) (Finset.mem_univ g))
  · rintro ⟨i, g⟩ h ⟨j, k⟩ h' he
    change i = j at he
    subst j
    rw [mem_support] at h h'
    exact Prod.ext rfl (x.property.single i g k h h')
  · intro i hi
    by_contra hn
    exact (mem_active.mp hi).not_ge (Finset.sum_nonpos fun g _ => le_of_not_gt fun hg =>
      hn ⟨(i, g), mem_support.mpr hg, rfl⟩)

theorem faceDim_arr (x : J p N) : faceDim (arr x) = dim x.val := by
  rw [faceDim, card_support, dim]

theorem support_nonempty (x : J p N) : (support (arr x)).Nonempty := by
  rw [← Finset.card_pos, card_support]
  exact Finset.card_pos.mpr (active_nonempty x.property)

theorem support_free (a : C p) (x : J p N)
    (he : (support (arr x)).map (perm p N a).toEmbedding = support (arr x)) : a = 1 := by
  obtain ⟨⟨i, g⟩, hg⟩ := support_nonempty x
  have h : (i, a * g) ∈ support (arr x) := by
    rw [← he]
    exact Finset.mem_map.mpr ⟨(i, g), hg, rfl⟩
  rw [mem_support] at h hg
  have eq : a * g = g := x.property.single i _ _ h hg
  exact mul_right_cancel (eq.trans (one_mul g).symm)

abbrev Band (p N P c : ℕ) [Fintype (C p)] :=
  ↥(LensBand37.high P c (arr (p := p) (N := N)) (arr (p := p) (N := N)))

def bandAct (p N P c : ℕ) [Fintype (C p)] :
    C p → C p → Band p N P c → Band p N P c :=
  LensBand37.highAct P c act act (perm p N) (perm p N) arr arr eqv eqv

/-- The high band of a pair of valid joins carries the rank-`p ^ stride p k` frame. -/
theorem frame [NeZero p] (N : ℕ) (hp : p.Prime) (ho : Odd p) (k : ℕ) :
    LensChart37.Frame (bandAct p N (p ^ stride p k) (stride p k * (p - 1)))
      (p ^ stride p k) := by
  classical
  exact LensBand37.frame hp ho k act act (perm p N) (perm p N) arr arr
    continuous_arr continuous_arr eqv eqv support_nonempty support_nonempty
    support_free support_free

#print axioms card_support
#print axioms faceDim_arr
#print axioms support_nonempty
#print axioms support_free
#print axioms frame

end GrossCrossings.Directional.LensJoinBand41
