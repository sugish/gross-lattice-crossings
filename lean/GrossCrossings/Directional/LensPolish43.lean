import GrossCrossings.Directional.LensRestore43
import GrossCrossings.Directional.LensOrbitCap40

/-! # A relative deformation to a family with sparse translates

If two distinct translates cannot simultaneously have zero adjusted
horizontal coordinate, their radial projections cannot both be north.
One cutoff works over the whole compact family. The deformation to that
cutoff fixes the original south pole at every stage.
-/

noncomputable section
namespace GrossCrossings.Directional.LensPolish43

open LensSphere31 LensNormalize39

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- Deform a path of maps to a path with at most one active translate at
each point. The second time coordinate parametrizes the deformation. -/
theorem polish (G : Type*) [Group G] [Finite G] [MulAction G X] [ContinuousConstSMul G X]
    (F : X × unitInterval → E n × ℝ) (a : X × unitInterval → E n)
    (hF : Continuous F) (ha : Continuous a) (hu : ∀ z, normSq (F z) = 1)
    (hd : ∀ z, dist (a z) (F z).1 < 1 / 2)
    (hsep : ∀ g : G, g ≠ 1 → ∀ x t, a (x,t) ≠ 0 ∨ a (g • x,t) ≠ 0) :
    ∃ H : (X × unitInterval) × unitInterval → E n × ℝ,
      Continuous H ∧ (∀ z, normSq (H z) = 1) ∧ (∀ z, H (z,0) = F z) ∧
      (∀ z, F z = (0,-1) → ∀ t, H (z,t) = (0,-1)) ∧
      (∀ z, (F z).2 ≤ 0 → H (z,1) = (0,-1)) ∧
      (∀ t, LensOrbitFold40.Sparse G (fun x => H ((x,t),1))) ∧
      ∀ z w, F z = F w → a z = a w → ∀ t, H (z,t) = H (w,t) := by
  let V (z) := (a z, (F z).2)
  have hv (z) : V z ≠ 0 := LensAdjust39.pair_ne_zero (hu z) (hd z)
  let P (z) := normalize (V z)
  have hP : Continuous P := continuous_normalize (ha.prodMk hF.snd) hv
  have hp (z) : normSq (P z) = 1 := normSq_normalize (hv z)
  have north (z) (h : P z = (0,1)) : a z = 0 :=
    (LensAdjust39.north_condition (hu z) (hd z) (congrArg Prod.snd h)).1
  have hdisj (g : G) (hg : g ≠ 1) (x : X) (t : unitInterval)
      (h : P (x,t) = (0,1)) : P (g • x,t) ≠ (0,1) := by
    intro h'
    exact ((hsep g hg x t).resolve_left (not_not.mpr (north _ h))) (north _ h')
  obtain ⟨r, hr, hr', hs⟩ := LensOrbitCap40.threshold G P hP hp hdisj
  obtain ⟨H, hH, hunit, h0, h1, hfix, heq⟩ :=
    LensRestore43.restore F a hF ha hu hd hr hr'
  refine ⟨H, hH, hunit, h0, hfix, ?_, ?_, heq⟩
  · intro z hz
    exact (h1 z).trans (LensRestore43.cap_normalize_south (a z) hz hr.le)
  · intro t x i j hij
    exact (hs x t i j hij).imp (h1 (i • x,t)).trans (h1 (j • x,t)).trans

#print axioms polish

end GrossCrossings.Directional.LensPolish43
