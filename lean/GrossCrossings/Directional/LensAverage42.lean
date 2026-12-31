import GrossCrossings.Directional.LensTietze37
import Mathlib.Topology.UnitInterval

/-!
# Invariant extension on a closed part of a cylinder

The parameter is fixed by the action. Normality is imposed directly
on the cylinder, where the two Tietze extensions are taken.
-/

namespace GrossCrossings.Directional.LensAverage42

open LensSphere31

variable {X G : Type} [TopologicalSpace X] [NormalSpace (X × unitInterval)]
  [Group G] [Fintype G] [MulAction G X] [ContinuousConstSMul G X] {k : ℕ}

/-- Extend an invariant pair of a vector and a real number. Averaging
preserves all specified values, even at points with nontrivial stabilizer. -/
theorem extend {D : Set (X × unitInterval)} (hD : IsClosed D)
    (hi : ∀ g : G, ∀ z : X × unitInterval, z ∈ D → (g • z.1,z.2) ∈ D)
    (f : X × unitInterval → E k × ℝ) (hf : ContinuousOn f D)
    (he : ∀ g : G, ∀ z : X × unitInterval, z ∈ D → f (g • z.1,z.2) = f z) :
    ∃ F : X × unitInterval → E k × ℝ, Continuous F ∧
      (∀ (g : G) x t, F (g • x,t) = F (x,t)) ∧ ∀ z ∈ D, F z = f z := by
  have hc : Continuous (fun z : D => f z.val) := continuousOn_iff_continuous_domRestrict.mp hf
  obtain ⟨v,hv,hvD⟩ := LensTietze37.extend hD (fun z => (f z.val).1) hc.fst
  obtain ⟨r,hr,hrD⟩ := LensTietze37.extendReal hD (fun z => (f z.val).2) hc.snd
  let u (z : X × unitInterval) := (v z,r z)
  have hu : Continuous u := hv.prodMk hr
  have huD (z : X × unitInterval) (hz : z ∈ D) : u z = f z :=
    Prod.ext (hvD ⟨z,hz⟩) (hrD ⟨z,hz⟩)
  let w := (Fintype.card G : ℝ)⁻¹
  have hw : ∑ _g : G, w = 1 := by
    have hn : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn.ne'
  let F (z : X × unitInterval) := ∑ g : G, w • u (g • z.1,z.2)
  refine ⟨F,?_,?_,?_⟩
  · exact continuous_finsetSum _ fun g _ =>
      (hu.comp ((continuous_fst.const_smul g).prodMk continuous_snd)).const_smul w
  · intro g x t
    unfold F
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ ?_
    intro a
    change w • u (a • g • x,t) = w • u ((a*g) • x,t)
    rw [mul_smul]
  · intro z hz
    have hterm (g : G) : u (g • z.1,z.2) = f z := (huD _ (hi g z hz)).trans (he g z hz)
    unfold F
    simp only [hterm, ← Finset.sum_smul, hw, one_smul]

#print axioms extend

end GrossCrossings.Directional.LensAverage42
