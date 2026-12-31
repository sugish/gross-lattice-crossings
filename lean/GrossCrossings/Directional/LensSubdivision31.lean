import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Uniform time subdivision with a compact parameter space

Closed projection gives a common time cover for every parameter.
The parameter space itself does not need a metric or a separation axiom.
-/

namespace GrossCrossings.Directional.LensSubdivision31

open Set

variable {X S : Type*} [TopologicalSpace X] [CompactSpace X] [MetricSpace S]

/-- A monotone subdivision, with the same times for all parameters and
oscillation less than the prescribed tolerance on each whole interval. -/
theorem subdivision_lt (H : X × unitInterval → S) (hH : Continuous H)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ t : ℕ → unitInterval, t 0 = 0 ∧ t n = 1 ∧ Monotone t ∧
      ∀ i : ℕ, ∀ r ∈ Icc (t i) (t (i+1)), ∀ s ∈ Icc (t i) (t (i+1)),
        ∀ x : X, dist (H (x,r)) (H (x,s)) < ε := by
  let U (u : unitInterval) : Set unitInterval :=
    {t | ∀ x : X, dist (H (x,t)) (H (x,u)) < ε / 2}
  have ho (u : unitInterval) : IsOpen (U u) := by
    let bad : Set (X × unitInterval) := {z | ε / 2 ≤ dist (H z) (H (z.1,u))}
    have hc : IsClosed bad :=
      isClosed_le continuous_const (hH.dist (hH.comp (continuous_fst.prodMk continuous_const)))
    have he : (U u)ᶜ = Prod.snd '' bad := by
      ext t
      simp [U, bad]
    rw [← isClosed_compl_iff, he]
    exact isClosedMap_snd_of_compactSpace _ hc
  have hcov : univ ⊆ ⋃ u, U u := by
    intro t _
    refine mem_iUnion.mpr ⟨t, fun x => ?_⟩
    rw [dist_self]
    exact half_pos hε
  obtain ⟨t, ht, hm, ⟨n, hn⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval ho hcov
  refine ⟨n, t, ht, hn n le_rfl, hm, ?_⟩
  intro i r hr s hs x
  obtain ⟨u, hu⟩ := hsub i
  refine lt_of_le_of_lt (dist_triangle _ (H (x,u)) _) ?_
  rw [dist_comm (H (x,u)) (H (x,s))]
  exact (add_lt_add (hu hr x) (hu hs x)).trans_eq (add_halves ε)

/-- In particular consecutive times have distance strictly below one. -/
theorem subdivision (H : X × unitInterval → S) (hH : Continuous H) :
    ∃ n : ℕ, ∃ t : ℕ → unitInterval, t 0 = 0 ∧ t n = 1 ∧
      ∀ i < n, ∀ x : X, dist (H (x,t i)) (H (x,t (i + 1))) < 1 := by
  obtain ⟨n, t, ht, hn, hm, h⟩ := subdivision_lt H hH zero_lt_one
  refine ⟨n, t, ht, hn, ?_⟩
  intro i _
  have he := hm (Nat.le_succ i)
  exact h i _ (left_mem_Icc.mpr he) _ (right_mem_Icc.mpr he)

#print axioms subdivision

end GrossCrossings.Directional.LensSubdivision31
