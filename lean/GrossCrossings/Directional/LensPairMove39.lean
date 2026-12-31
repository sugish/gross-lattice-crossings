import GrossCrossings.Directional.LensPairAvoid39
import GrossCrossings.Directional.LensFine39
import GrossCrossings.Directional.LensCover37

/-! Perturb two equivariant maps uniformly so that they have no common zero. -/

namespace GrossCrossings.Directional.LensPairMove39

open LensSphere31 LensTilt37 LensCover37

variable {p q n : ℕ} [NeZero p]

/-- If a common zero survives, each tag processed so far vanishes there.
The error tolerance is measured against the initial maps throughout. -/
private theorem on_tags (hq : q < n) (f g : Space q × ℝ → E n)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hfc : correct p f) (hgc : correct p g)
    (ε : ℝ) (he : 0 < ε) (s : Finset (Fin q × Fin q)) :
    ∃ f' g' : Space q × ℝ → E n,
      ContDiff ℝ 1 f' ∧ ContDiff ℝ 1 g' ∧ correct p f' ∧ correct p g' ∧
      (∀ z, dist (atTime f' z) (atTime f z) < ε) ∧
      (∀ z, dist (atTime g' z) (atTime g z) < ε) ∧
      ∀ z : PathBase q, atTime f' z = 0 → atTime g' z = 0 →
        ∀ i ∈ s, T i (↑z.1.1, ↑z.1.2) = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨f, g, hf, hg, hfc, hgc, ?_, ?_, ?_⟩
    · intro z
      rwa [dist_self]
    · intro z
      rwa [dist_self]
    · exact fun _ _ _ i hi => (Finset.notMem_empty i hi).elim
  | @insert i s _ ih =>
    obtain ⟨u, v, hu, hv, huc, hvc, huf, hvg, hold⟩ := ih
    have ht := contDiff_T i
    let U := {ab : E n × E n | ∀ z,
      dist (atTime (tilt (T i) u (ab.1, 0)) z) (atTime f z) < ε}
    let V := {ab : E n × E n | ∀ z,
      dist (atTime (tilt (T i) v (ab.2, 0)) z) (atTime g z) < ε}
    have hU : IsOpen U :=
      (LensFine39.isOpen_tilt _ (evaluation hf.continuous) ht.continuous hu.continuous ε).preimage
        (show Continuous (fun ab : E n × E n => (ab.1, (0 : E n))) from
          continuous_fst.prodMk continuous_const)
    have hV : IsOpen V :=
      (LensFine39.isOpen_tilt _ (evaluation hg.continuous) ht.continuous hv.continuous ε).preimage
        (show Continuous (fun ab : E n × E n => (ab.2, (0 : E n))) from
          continuous_snd.prodMk continuous_const)
    have h0 : (0 : E n × E n) ∈ U ∩ V := by
      constructor
      · change ∀ z, dist (atTime (tilt (T i) u 0) z) (atTime f z) < ε
        rwa [tilt_zero]
      · change ∀ z, dist (atTime (tilt (T i) v 0) z) (atTime g z) < ε
        rwa [tilt_zero]
    obtain ⟨ab, ⟨hu', hv'⟩, ha⟩ :=
      (LensPairAvoid39.dense_lens hq u v hu hv).inter_open_nonempty _ (hU.inter hV) ⟨0, h0⟩
    refine ⟨tilt (T i) u (ab.1, 0), tilt (T i) v (ab.2, 0),
      smooth ht hu _, smooth ht hv _, equivariant (T_smul i) huc _,
      equivariant (T_smul i) hvc _, hu', hv', ?_⟩
    intro z h₁ h₂
    have hz : T i (↑z.1.1, ↑z.1.2) = 0 := by
      by_contra hn
      apply (ha (↑z.1.1, ↑z.1.2) z.2 _ hn).elim
      · intro h
        exact h (by simpa only [atTime, tilt, smul_zero, add_zero] using h₁)
      · intro h
        exact h (by simpa only [atTime, tilt, smul_zero, add_zero] using h₂)
    have hu0 : atTime u z = 0 := by
      simpa only [atTime, tilt, hz, zero_smul, add_zero] using h₁
    have hv0 : atTime v z = 0 := by
      simpa only [atTime, tilt, hz, zero_smul, add_zero] using h₂
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hz
    · exact hold z hu0 hv0 j hj

/-- Two equivariant maps into a strictly larger complex space admit
arbitrarily close equivariant C¹ perturbations avoiding simultaneous zeros. -/
theorem perturb (hq : q < n) (f g : Space q × ℝ → E n)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hfc : correct p f) (hgc : correct p g)
    (ε : ℝ) (he : 0 < ε) :
    ∃ f' g' : Space q × ℝ → E n,
      ContDiff ℝ 1 f' ∧ ContDiff ℝ 1 g' ∧ correct p f' ∧ correct p g' ∧
      (∀ z, dist (atTime f' z) (atTime f z) < ε) ∧
      (∀ z, dist (atTime g' z) (atTime g z) < ε) ∧
      ∀ z : PathBase q, atTime f' z ≠ 0 ∨ atTime g' z ≠ 0 := by
  obtain ⟨u, v, hu, hv, huc, hvc, huf, hvg, hall⟩ :=
    on_tags hq f g hf hg hfc hgc ε he Finset.univ
  refine ⟨u, v, hu, hv, huc, hvc, huf, hvg, ?_⟩
  intro z
  obtain ⟨i, hi⟩ := cover z.1
  by_cases hz : atTime u z = 0
  · exact Or.inr fun h => T_ne_zero hi (hall z hz h i (Finset.mem_univ _))
  · exact Or.inl hz

#print axioms perturb

end GrossCrossings.Directional.LensPairMove39
