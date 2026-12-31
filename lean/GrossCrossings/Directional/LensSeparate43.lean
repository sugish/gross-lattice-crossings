import GrossCrossings.Directional.LensJoinDomain43
import GrossCrossings.Directional.LensEndFix43
import GrossCrossings.Directional.LensRelativeOrbit43
import GrossCrossings.Directional.LensAtlas43
import GrossCrossings.Directional.LensClear43
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Strong relative orbit separation on a finite join

The input is a map on the actual cylinder. One time variable is part
of the domain. The other is the deformation parameter. Neither an
approximation nor a general position hypothesis is required as input. -/

namespace GrossCrossings.Directional.LensSeparate43

open LensSphere31 LensJoinDomain43 LensNormalize39 LensOrbitFold40 LensRetime43

variable {p N k n : ℕ} [Fintype (C p)]

theorem clear (hd : k+2 < 4*n) (F : K p N k × unitInterval → E n × ℝ)
    (hc : Continuous F) :
    ∃ a : K p N k × unitInterval → E n, Continuous a ∧
      (∀ z, dist (a z) (F z).1 < 1/2) ∧
      ∀ g : C p, g ≠ 1 → ∀ x t, a (x,t) ≠ 0 ∨ a (g • x,t) ≠ 0 := by
  have hdim : Module.finrank ℝ (LensAtlas43.U k) < 2 * Module.finrank ℝ (E n) := by
    rw [LensAtlas43.finrank_U, finrank_real_of_complex, finrank_euclideanSpace_fin]
    omega
  obtain ⟨h,hc',hclose,hgood⟩ :=
    LensClear43.approx j closed_j (fun z => (F z).1) hc.fst
      (LensAtlas43.atlas p N k) hdim (ε := 1/2) (by norm_num)
  refine ⟨h ∘ j, hc'.continuous.comp continuous_j, hclose, ?_⟩
  intro g hg x t
  obtain ⟨i,z,hz,h₀,h₁⟩ := LensAtlas43.cover x.val x.property t g hg
  have hx := hgood i z hz
  rw [h₀,h₁] at hx
  exact hx

/-- Preserve every original south value and every point at which all
other group elements give the south pole, throughout the deformation. -/
theorem separate (hd : k+2 < 4*n) (F : K p N k × unitInterval → E n × ℝ)
    (hc : Continuous F) (hu : ∀ z, normSq (F z) = 1) :
    ∃ H : (K p N k × unitInterval) × unitInterval → E n × ℝ,
      Continuous H ∧ (∀ z, normSq (H z) = 1) ∧ (∀ z, H (z,0) = F z) ∧
      (∀ z, F z = (0,-1) ∨ Alone (C p) F z → ∀ u, H (z,u) = F z) ∧
      ∀ t, Sparse (C p) (fun x => H ((x,t),1)) := by
  obtain ⟨a,ha,hclose,ha'⟩ := clear hd F hc
  obtain ⟨H,hH,hn,h0,hfix,hs,_⟩ := LensRelativeOrbit43.separate (C p) F a hc ha hu hclose ha'
  exact ⟨H,hH,hn,h0,hfix,hs⟩

theorem cylinder (hd : k+2 < 4*n) {F : K p N k × unitInterval → E n × ℝ}
    (hc : Continuous F) (hu : ∀ z, normSq (F z) = 1)
    (h0 : Sparse (C p) (fun x => F (x,0))) (h1 : Sparse (C p) (fun x => F (x,1))) :
    ∃ D : K p N k × unitInterval → E n × ℝ, Continuous D ∧
      (∀ z, normSq (D z) = 1) ∧ (∀ x, D (x,0) = F (x,0)) ∧
      (∀ x, D (x,1) = F (x,1)) ∧ (∀ z, F z = (0,-1) → D z = (0,-1)) ∧
      ∀ t, Sparse (C p) (fun x => D (x,t)) := by
  obtain ⟨H,hH,hn,_,hfix,hs⟩ := separate hd F hc hu
  exact ⟨fun z => H (z,1), LensEndFix43.ends (C p) hH hn hfix hs h0 h1⟩

#print axioms clear
#print axioms separate
#print axioms cylinder
end GrossCrossings.Directional.LensSeparate43
