import GrossCrossings.Directional.LensPolish43
import GrossCrossings.Directional.LensRetime43

/-! # Relative orbit separation

The retimed deformation fixes every originally isolated contribution.
Its value is determined by the original map on the indexed orbit and
the adjusted horizontal coordinate at the point in question.
-/

noncomputable section
namespace GrossCrossings.Directional.LensRelativeOrbit43

open LensSphere31 LensNormalize39 LensOrbitFold40 LensRetime43

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [CompactSpace X]

theorem separate (G : Type*) [Group G] [Finite G] [MulAction G X] [ContinuousConstSMul G X]
    (F : X × unitInterval → E n × ℝ) (a : X × unitInterval → E n)
    (hF : Continuous F) (ha : Continuous a) (hu : ∀ z, normSq (F z) = 1)
    (hd : ∀ z, dist (a z) (F z).1 < 1 / 2)
    (hsep : ∀ g : G, g ≠ 1 → ∀ x t, a (x,t) ≠ 0 ∨ a (g • x,t) ≠ 0) :
    ∃ H : (X × unitInterval) × unitInterval → E n × ℝ,
      Continuous H ∧ (∀ z, normSq (H z) = 1) ∧ (∀ z, H (z,0) = F z) ∧
      (∀ z, F z = (0,-1) ∨ Alone G F z → ∀ u, H (z,u) = F z) ∧
      (∀ t, Sparse G (fun x => H ((x,t),1))) ∧
      ∀ z w, (∀ g : G, F (g • z.1,z.2) = F (g • w.1,w.2)) →
        a z = a w → ∀ u, H (z,u) = H (w,u) := by
  classical
  let := Fintype.ofFinite G
  obtain ⟨H, hc, hv, h₀, he, hl, hs, heq⟩ :=
    LensPolish43.polish G F a hF ha hu hd hsep
  obtain ⟨hc', hv', h₀', hfix, hs'⟩ := relative G F hF hu H hc hv h₀ he hl hs
  refine ⟨adjust G F H, hc', hv', h₀', hfix, hs', ?_⟩
  intro z w horb haw u
  have hzw : F z = F w := by simpa only [one_smul, Prod.mk.eta] using horb (1 : G)
  have hr : rivals G F z = rivals G F w := by
    unfold rivals
    apply Finset.sum_congr rfl
    intro g _
    rw [horb g.val]
  have ht : atTime G F z = atTime G F w := by rw [atTime, atTime, hzw, hr]
  simp only [adjust, ht]
  exact heq z w hzw haw _

#print axioms separate

end GrossCrossings.Directional.LensRelativeOrbit43
