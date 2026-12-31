import GrossCrossings.Directional.LensSmooth37
import GrossCrossings.Directional.LensTilt37
import GrossCrossings.Directional.LensDouble37
import GrossCrossings.Directional.LensProtect37
import GrossCrossings.Directional.LensCover37
import GrossCrossings.Directional.LensSigned37

/-!
# From a homotopy between poles to a section

Perturb the vector component only. At each step add a tag times an affine
function of time. Any simultaneous zero at two distinct times forces the
new tag to vanish, so all previously excluded simultaneous zeros stay
excluded. The height never changes.
-/

namespace GrossCrossings.Directional.LensMove37

open LensSphere31 LensTilt37 LensCover37 LensProtect37
variable {q k p : ℕ} [NeZero p]

private theorem perturb (hk : q+2 ≤ k)
    (H : PathBase q → ℝ) (hH : Continuous H)
    (g : Space q × ℝ → E k) (hg : ContDiff ℝ 1 g)
    (hc : correct p g) (hguard : Guard H (atTime g)) (s : Finset (Fin q × Fin q)) :
    ∃ f : Space q × ℝ → E k, ContDiff ℝ 1 f ∧ correct p f ∧ Guard H (atTime f) ∧
      ∀ x : Base q, ∀ u v : unitInterval, u ≠ v →
        atTime f (x,u) = 0 → atTime f (x,v) = 0 →
        ∀ i ∈ s, T i (↑x.1, ↑x.2) = 0 := by
  have hd : Module.finrank ℝ (Space q) + 5 < Module.finrank ℝ (E k × E k) := by
    simp only [Space, Module.finrank_prod, E, finrank_real_of_complex, finrank_euclideanSpace_fin]
    omega
  induction s using Finset.induction_on with
  | empty => exact ⟨g,hg,hc,hguard, fun _ _ _ _ _ _ i hi => (Finset.notMem_empty i hi).elim⟩
  | @insert i s _ ih =>
    obtain ⟨f,hf,hfc,hs,hn⟩ := ih
    have ht := contDiff_T i
    have hop : IsOpen {ab : E k × E k | Guard H (atTime (tilt (T i) f ab))} :=
      isOpen_guard hH (joint ht.continuous hf.continuous)
    have h0 : (0 : E k × E k) ∈ {ab | Guard H (atTime (tilt (T i) f ab))} := by
      change Guard H (atTime (tilt (T i) f 0))
      rwa [tilt_zero]
    obtain ⟨ab,hb,ha⟩ := (LensDouble37.dense hd f hf).inter_open_nonempty _ hop ⟨0,h0⟩
    refine ⟨tilt (T i) f ab, smooth ht hf ab, equivariant (T_smul i) hfc ab, ?_, ?_⟩
    · exact hb
    intro x u v huv hu hv
    have hz : T i (↑x.1,↑x.2) = 0 := by
      by_contra hne
      have hdist : (u : ℝ) ≠ (v : ℝ) := fun h => huv (Subtype.ext h)
      exact (ha (↑x.1,↑x.2) u v _ hdist hne).elim (fun h => h hu) (fun h => h hv)
    have htu : atTime f (x,u) = 0 := by simpa only [atTime, tilt, hz, zero_smul, add_zero] using hu
    have htv : atTime f (x,v) = 0 := by simpa only [atTime, tilt, hz, zero_smul, add_zero] using hv
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hz
    · exact hn x u v huv htu htv j hj

/-- The vector component of a unit homotopy may vanish. It must
have norm one at the equator. Only the signs at the ends are needed. -/
theorem difference (hk : q+2 ≤ k)
    (V : PathBase q → E k) (H : PathBase q → ℝ)
    (hV : Continuous V) (hH : Continuous H)
    (he : ∀ (a b : C p) x y t,
      V ((a • x,b • y),t) = ((a⁻¹*b).val:ℂ) • V ((x,y),t))
    (hi : ∀ (a b : C p) x y t, H ((a • x,b • y),t) = H ((x,y),t))
    (h0 : ∀ x, 0 < H (x,0)) (h1 : ∀ x, H (x,1) < 0)
    (hu : ∀ z, H z = 0 → ‖V z‖ = 1) : LensData31.Difference p q k := by
  obtain ⟨g,hg,happrox,hgc⟩ := LensSmooth37.approx V hV he
  have hg0 : Guard H (atTime g) := by
    intro x t hzero hgv
    have hl : dist (atTime g (x,t)) (V (x,t)) < 1 := happrox (x,t)
    rw [hgv, dist_zero_left, hu _ hzero] at hl
    exact (lt_irrefl _) hl
  obtain ⟨f,hf,hfc,hg',ht⟩ := perturb (p := p) hk H hH g hg hgc hg0 Finset.univ
  apply LensSigned37.difference (atTime f) H (evaluation hf.continuous) hH hfc hi h0 h1
  intro x u v hu' hv'
  by_cases huv : u = v
  · subst v
    exact Or.inl (hg' x u (le_antisymm hv' hu'))
  obtain ⟨i,hi'⟩ := cover x
  by_cases hfu : atTime f (x,u) = 0
  · exact Or.inr (fun hfv => T_ne_zero hi' (ht x u v huv hfu hfv i (Finset.mem_univ _)))
  · exact Or.inl hfu

#print axioms difference
end GrossCrossings.Directional.LensMove37
