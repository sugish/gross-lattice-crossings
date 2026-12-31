import GrossCrossings.Directional.LensJoinBand41

/-! # The difference map on the lowest band of a pair of finite joins -/

noncomputable section

namespace GrossCrossings.Directional.LensJoinBottom41

open LensSphere31 LensJoinModel41 LensJoinAction41 LensJoinBand41 LensFlag37

variable {p N m k : ℕ} [NeZero p] [Fintype (C p)]

/-- Separate the two rows while retaining their validity proofs. -/
def rows (x : ↥(lowSet p N m)) : J p N × J p N :=
  (⟨x.val.1, x.property.1.1⟩, ⟨x.val.2, x.property.1.2⟩)

theorem continuous_rows : Continuous (rows (p := p) (N := N) (m := m)) :=
  ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

omit [NeZero p] in
private theorem move_eq (a : C p) (x y : J p N)
    (h : ∀ i g, y.val i (a*g) = x.val i g) : y = act a x := by
  apply Subtype.ext
  funext i g
  obtain ⟨g, rfl⟩ := (Equiv.mulLeft a).surjective g
  exact (h i g).trans (act_apply a x i g).symm

theorem rows_move (a b : C p) (x y : ↥(lowSet p N m)) (h : MovesBy a b x.val y.val) :
    rows y = (act a (rows x).1, act b (rows x).2) :=
  Prod.ext (move_eq a _ _ h.1) (move_eq b _ _ h.2)

theorem rows_mem_band (hk : 0 < k) (x : ↥(lowSet p N (2*k-1))) :
    rows x ∈ band 0 k arr arr := by
  refine ⟨Nat.zero_le _, ?_⟩
  rw [faceDim_arr, faceDim_arr]
  change ht x.val < 0 + 2*k
  have hx : ht x.val ≤ 2*k-1 := x.property.2
  omega

/-- The band construction works for all positive cyclic orders. -/
theorem bottom_any (p N : ℕ) [NeZero p] [Fintype (C p)] (hk : 0 < k) :
    ∃ f : ↥(lowSet p N (2*k-1)) → S k, Continuous f ∧
      ∀ (a b : C p) (x y : ↥(lowSet p N (2*k-1))),
        MovesBy a b x.val y.val → f y = (a⁻¹*b) • f x := by
  classical
  obtain ⟨f, hf, he⟩ := on_band 0 k act act (perm p N) (perm p N) arr arr
    continuous_arr continuous_arr eqv eqv support_nonempty support_nonempty support_free support_free
  let j : ↥(lowSet p N (2*k-1)) → ↥(band 0 k arr arr : Set (J p N × J p N)) :=
    fun x => ⟨rows x, rows_mem_band hk x⟩
  have hj : Continuous j := continuous_rows.subtype_mk _
  exact ⟨f ∘ j, hf.comp hj, fun a b x y h => he a b (j x) (j y) (rows_move a b x y h)⟩

/-- Specialization to the odd-prime models. -/
theorem bottom (N : ℕ) (_hp : p.Prime) (_ho : Odd p) (hk : 0 < k) :
    ∃ f : ↥(lowSet p N (2*k-1)) → S k, Continuous f ∧
      ∀ (a b : C p) (x y : ↥(lowSet p N (2*k-1))),
        MovesBy a b x.val y.val → f y = (a⁻¹*b) • f x :=
  bottom_any p N hk

#print axioms rows_mem_band
#print axioms bottom_any
#print axioms bottom

end GrossCrossings.Directional.LensJoinBottom41
