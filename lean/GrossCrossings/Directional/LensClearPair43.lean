import GrossCrossings.Directional.LensAtlasPair43
import GrossCrossings.Directional.LensClearInv43
import GrossCrossings.Directional.LensProductDomain43

/-! # Separation on the product skeleton with right invariance

The right action is used for averaging on the ambient space and on the
cylinder. The left action supplies the pairs to separate.
-/

namespace GrossCrossings.Directional.LensClearPair43

open LensSphere31 LensProductDomain43 LensAtlasPair43

theorem clear {p N k n : ℕ} [Fintype (C p)] (hd : k + 3 < 4 * n)
    (F : B p N k × unitInterval → E n × ℝ) (hc : Continuous F)
    (hi : ∀ (a : C p) x t, F (right a x, t) = F (x, t)) :
    ∃ a : B p N k × unitInterval → E n, Continuous a ∧
      (∀ z, dist (a z) (F z).1 < 1 / 2) ∧
      (∀ g : C p, g ≠ 1 → ∀ x t, a (x, t) ≠ 0 ∨ a (g • x, t) ≠ 0) ∧
      ∀ (b : C p) x t, a (right b x, t) = a (x, t) := by
  let _ := rightAction p N k
  let _ := ambientAction p N
  have hdim : Module.finrank ℝ (U k) < 2 * Module.finrank ℝ (E n) := by
    simp only [finrank_U, E, finrank_real_of_complex, finrank_euclideanSpace_fin]
    omega
  have hF (a : C p) (z : B p N k × unitInterval) : (F (a • z)).1 = (F z).1 :=
    congrArg Prod.fst (hi a z.1 z.2)
  have hβ (i : I p N) (a : C p) (w : Ambient p N) :
      (atlas p N k i).β₀ (a • w) = (atlas p N k i).β₀ w ∧
      (atlas p N k i).β₁ (a • w) = (atlas p N k i).β₁ w :=
    beta_right k i w.1.1 (rightAmbient a w).1.2 w.1.2 w.2
  obtain ⟨h, hh, hdist, hinv, hclear⟩ :=
    LensClearInv43.approx (G := C p) emb closed_emb (fun z => (F z).1) hc.fst
      (atlas p N k) hdim smooth_smul emb_equivariant hF hβ (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨h ∘ emb, hh.continuous.comp continuous_emb, hdist, ?_, ?_⟩
  · intro g hg x t
    obtain ⟨i, z, hz, h₀, h₁⟩ := cover x.val.1 x.val.2 x.property t g hg
    have hs := hclear i z hz
    rw [h₀, h₁] at hs
    exact hs
  · intro b x t
    exact hinv b (emb (x, t))

#print axioms clear

end GrossCrossings.Directional.LensClearPair43
