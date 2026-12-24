import GrossCrossings.Directional.WindowMultiplicity

/-! # The closed first window away from lattice points on the sphere -/

namespace GrossCrossings.Directional.HaarClosedCard

open WindowBasis WindowMultiplicity
open scoped Classical

variable {n : ℕ}

/-- Without a point on the sphere we can shrink the closed ball and
retain precisely the same lattice points, including the origin. -/
theorem shrink (L : Submodule ℤ (E n)) [DiscreteTopology L]
    {b : ℝ} (hb : 0 < b) (hs : ∀ x ∈ L, ‖x‖ ≠ b) :
    ∃ c : ℝ, 0 ≤ c ∧ c < b ∧ ∀ x ∈ L, ‖x‖ ≤ b ↔ ‖x‖ ≤ c := by
  let S := Metric.closedBall (0 : E n) b ∩ (L : Set (E n))
  have hf : S.Finite := by
    change (_ ∩ (L.toAddSubgroup : Set (E n))).Finite
    have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall inferInstance
  have hn : S.Nonempty := ⟨0, mem_closedBall_zero_iff.mpr (by simpa using hb.le), L.zero_mem⟩
  obtain ⟨y,hy,hmax⟩ := Set.exists_max_image S (fun x => ‖x‖) hf hn
  have hlt : ‖y‖ < b := lt_of_le_of_ne (mem_closedBall_zero_iff.mp hy.1) (hs y hy.2)
  exact ⟨‖y‖, norm_nonneg _, hlt, fun x hx =>
    ⟨fun h => hmax x ⟨mem_closedBall_zero_iff.mpr h,hx⟩, fun h => h.trans hlt.le⟩⟩

/-- The usual signed and ordered basis count extends to the endpoint
if the sphere of the prescribed radius misses the lattice. -/
theorem card (L : Submodule ℤ (E n)) [DiscreteTopology L] [IsZLattice ℝ L] [NeZero n]
    (e : OrthonormalBasis (Fin n) ℝ (E n)) {b : ℝ}
    (hu : ZLattice.covolume L = 1) (hb : 0 < b) (hi : b^n ≤ 2 / Real.sqrt 3)
    (hs : ∀ x ∈ L, ‖x‖ ≠ b) :
    Nat.card (slice L e b) = if full L b then 2 ^ (n - 1) * n.factorial else 0 := by
  obtain ⟨c,hc,hcb,he⟩ := shrink L hb hs
  have ht := (pow_lt_pow_left₀ hcb hc (NeZero.ne n)).trans_le hi
  have hf : full L b ↔ full L c := by
    constructor
    · rintro ⟨v,hv,hli,hl⟩
      exact ⟨v,hv,hli,fun i => (he _ (hv i)).mp (hl i)⟩
    · rintro ⟨v,hv,hli,hl⟩
      exact ⟨v,hv,hli,fun i => (he _ (hv i)).mpr (hl i)⟩
  have eqv : slice L e b ≃ slice L e c := by
    unfold slice
    refine Equiv.subtypeEquivRight fun v => ?_
    constructor
    · rintro ⟨hv,hl,hd⟩
      exact ⟨hv,fun i => (he _ (hv i)).mp (hl i),hd⟩
    · rintro ⟨hv,hl,hd⟩
      exact ⟨hv,fun i => (he _ (hv i)).mpr (hl i),hd⟩
  rw [Nat.card_congr eqv, WindowMultiplicity.card e hu ht, hf]

end GrossCrossings.Directional.HaarClosedCard
