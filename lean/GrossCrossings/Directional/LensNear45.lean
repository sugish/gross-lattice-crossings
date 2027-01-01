import GrossCrossings.Directional.LensBased44

/-! # A common height near the north pole

The complement of the region where the interpolating vector avoids zero
away from the north pole is compact. Its heights are uniformly below one.
-/

namespace GrossCrossings.Directional.LensNear45

open Filter Topology LensSphere31 LensNormalize39 LensProductDomain43 LensBased44

variable {p N m n s : ℕ} [Fintype (C p)]

theorem near (f g : Rep p N m n s) (hn : ∀ x, f.val x = (0,1) ↔ g.val x = (0,1))
    (c : Path ((1 : ℂ), (0 : ℂ)) (0,1))
    (he : ∀ x, f.val x = (0,1) → ∀ᶠ y in 𝓝 x, f.val y ≠ (0,1) →
      ∀ t, (c t).1 • (f.val y).1 + (c t).2 • (g.val y).1 ≠ 0) :
    ∃ a : ℝ, -1 < a ∧ a < 1 ∧ ∀ x, min (f.val x).2 (g.val x).2 - a = 0 →
      ∀ t, (c t).1 • (f.val x).1 + (c t).2 • (g.val x).1 ≠ 0 := by
  let S : Set (B p N m) := {y | f.val y ≠ (0,1) →
    ∀ t, (c t).1 • (f.val y).1 + (c t).2 • (g.val y).1 ≠ 0}
  have hS (x) (hx : f.val x = (0,1)) : x ∈ interior S :=
    mem_interior_iff_mem_nhds.mpr (he x hx)
  let K : Set ℝ := insert 0 ((fun x => (f.val x).2) '' (interior S)ᶜ)
  have hK : IsCompact K :=
    (isOpen_interior.isClosed_compl.isCompact.image f.cont.snd).insert 0
  have hz : (0 : ℝ) ∈ K := Set.mem_insert _ _
  obtain ⟨u, hu, hmax⟩ := hK.exists_isGreatest ⟨0,hz⟩
  have hu0 : 0 ≤ u := hmax hz
  have hu1 : u < 1 := by
    rcases Set.mem_insert_iff.mp hu with rfl | ⟨x,hx,rfl⟩
    · exact zero_lt_one
    by_contra! h
    apply hx
    apply hS
    have hunit := f.unit x
    unfold normSq at hunit
    have ht : (f.val x).2 = 1 := by nlinarith [sq_nonneg ‖(f.val x).1‖]
    rw [ht] at hunit
    exact Prod.ext (norm_eq_zero.mp (by nlinarith)) ht
  obtain ⟨a,hua,ha⟩ := exists_between hu1
  refine ⟨a, by linarith, ha, ?_⟩
  intro x hx
  have hm := sub_eq_zero.mp hx
  have hin : x ∈ interior S := by
    by_contra h
    have hle : (f.val x).2 ≤ u :=
      hmax (Set.mem_insert_iff.mpr (.inr ⟨x,h,rfl⟩))
    exact hua.not_ge (hm.symm.le.trans ((min_le_left _ _).trans hle))
  have hne : f.val x ≠ (0,1) := by
    intro h
    rw [h,(hn x).mp h,min_self] at hm
    exact ha.ne' hm
  exact (show x ∈ S from interior_subset hin) hne

#print axioms near

end GrossCrossings.Directional.LensNear45
