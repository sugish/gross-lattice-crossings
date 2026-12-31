import GrossCrossings.Directional.LensFine39
import GrossCrossings.Directional.LensPairMove39

/-!
# Simultaneous pairwise avoidance for three fields

The induction works for any finite set of ordered pairs. The maximum
of the two norms in each previously treated pair has a positive lower
bound on the compact cylinder. Staying within this bound preserves all
earlier pairs, while halving the remaining tolerance controls the total
distance from the original fields.
-/

namespace GrossCrossings.Directional.LensTrio39

open LensSphere31 LensTilt37

variable {p q n : ℕ} [NeZero p] {ι : Type*}

private theorem margin (g : ι → Space q × ℝ → E n) (hg : ∀ i, ContDiff ℝ 1 (g i))
    (s : Finset (ι × ι))
    (h : ∀ e ∈ s, ∀ z, atTime (g e.1) z ≠ 0 ∨ atTime (g e.2) z ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e ∈ s, ∀ z, δ ≤ max ‖atTime (g e.1) z‖ ‖atTime (g e.2) z‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert e s _ ih =>
    obtain ⟨δ, hδ, hold⟩ := ih (fun r hr => h r (Finset.mem_insert_of_mem hr))
    have hc := (evaluation (hg e.1).continuous).norm.max (evaluation (hg e.2).continuous).norm
    obtain ⟨η, hη, hnew⟩ := isCompact_univ.exists_forall_le' hc.continuousOn
      (a := 0) (fun z _ => lt_max_iff.mpr
        ((h e (Finset.mem_insert_self e s) z).imp norm_pos_iff.mpr norm_pos_iff.mpr))
    refine ⟨min δ η, lt_min hδ hη, ?_⟩
    intro r hr z
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact (min_le_right _ _).trans (hnew z (Set.mem_univ z))
    · exact (min_le_left _ _).trans (hold r hr z)

private theorem perturbOn (hq : q < n) (f : ι → Space q × ℝ → E n)
    (hf : ∀ i, ContDiff ℝ 1 (f i)) (hc : ∀ i, correct p (f i))
    (s : Finset (ι × ι)) (hne : ∀ e ∈ s, e.1 ≠ e.2) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : ι → Space q × ℝ → E n, (∀ i, ContDiff ℝ 1 (F i)) ∧ (∀ i, correct p (F i)) ∧
      (∀ i z, dist (atTime (F i) z) (atTime (f i) z) < ε) ∧
      ∀ e ∈ s, ∀ z, atTime (F e.1) z ≠ 0 ∨ atTime (F e.2) z ≠ 0 := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty => exact ⟨f, hf, hc, by simpa using fun _ : ι => fun _ : PathBase q => hε, by simp⟩
  | @insert e s _ ih =>
    have hij := hne e (Finset.mem_insert_self e s)
    have hh : 0 < ε / 2 := half_pos hε
    obtain ⟨g, hg, hgc, hclose, hs⟩ :=
      ih (fun r hr => hne r (Finset.mem_insert_of_mem hr)) hh
    obtain ⟨δ, hδ, hmin⟩ := margin g hg s hs
    obtain ⟨u, v, hu, hv, huc, hvc, hud, hvd, huv⟩ :=
      LensPairMove39.perturb hq (g e.1) (g e.2) (hg e.1) (hg e.2) (hgc e.1) (hgc e.2)
        (min δ (ε / 2)) (lt_min hδ hh)
    let F := fun i => if i = e.1 then u else if i = e.2 then v else g i
    have hstep (i : ι) (z : PathBase q) :
        dist (atTime (F i) z) (atTime (g i) z) < min δ (ε / 2) := by
      unfold F
      split
      · subst i
        exact hud z
      · split
        · subst i
          exact hvd z
        · rw [dist_self]
          exact lt_min hδ hh
    refine ⟨F, ?_, ?_, ?_, ?_⟩
    · intro i
      unfold F
      split_ifs <;> first | exact hu | exact hv | exact hg i
    · intro i
      unfold F
      split_ifs <;> first | exact huc | exact hvc | exact hgc i
    · intro i z
      have h := add_lt_add ((lt_min_iff.mp (hstep i z)).2) (hclose i z)
      rw [add_halves] at h
      exact (dist_triangle _ (atTime (g i) z) _).trans_lt h
    · intro r hr z
      rcases Finset.mem_insert.mp hr with rfl | hr
      · simpa [F, hij.symm] using huv z
      · by_contra! hz
        have h₁ := (lt_min_iff.mp (hstep r.1 z)).1
        have h₂ := (lt_min_iff.mp (hstep r.2 z)).1
        rw [hz.1, dist_zero_left] at h₁
        rw [hz.2, dist_zero_left] at h₂
        exact (hmin r hr z).not_gt (max_lt h₁ h₂)

/-- Approximate all three components to a prescribed tolerance, with no common
zero for any pair of distinct components anywhere in the cylinder. -/
theorem perturb (hq : q < n) (f : Fin 3 → Space q × ℝ → E n)
    (hf : ∀ i, ContDiff ℝ 1 (f i)) (hc : ∀ i, correct p (f i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Fin 3 → Space q × ℝ → E n, (∀ i, ContDiff ℝ 1 (F i)) ∧ (∀ i, correct p (F i)) ∧
      (∀ i z, dist (atTime (F i) z) (atTime (f i) z) < ε) ∧
      ∀ i j, i ≠ j → ∀ z, atTime (F i) z ≠ 0 ∨ atTime (F j) z ≠ 0 := by
  let s := Finset.univ.filter (fun e : Fin 3 × Fin 3 => e.1 ≠ e.2)
  obtain ⟨F, hF, hFc, hclose, hs⟩ :=
    perturbOn hq f hf hc s (fun _ he => (Finset.mem_filter.mp he).2) hε
  exact ⟨F, hF, hFc, hclose, fun i j hij =>
    hs (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)⟩

#print axioms perturb

end GrossCrossings.Directional.LensTrio39
