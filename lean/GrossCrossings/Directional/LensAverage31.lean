import GrossCrossings.Directional.LensSphere31
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex

/-! # Averaging a smooth approximation on the scalar lens sphere -/

namespace GrossCrossings.Directional.LensAverage31

open LensSphere31

/-- Averaging over the scalar action preserves the strict approximation bound
because each orbit of approximating values lies in one open ball. -/
theorem average {p n k : ℕ} [NeZero p] {f : S n → E k} {g : E n → E k}
    (hf : ∀ (a : C p) (x : S n), f (a • x) = f x)
    (hg : ContDiff ℝ 1 g) (hclose : ∀ x : S n, dist (g x) (f x) < 1) :
    ∃ G : E n → E k, ContDiff ℝ 1 G ∧
      (∀ x : S n, dist (G x) (f x) < 1) ∧
      ∀ (a : C p) (x : S n), G (a • x) = G x := by
  classical
  let _ : Fintype (C p) := Fintype.ofFinite _
  let w := (Fintype.card (C p) : ℝ)⁻¹
  have hc : 0 < (Fintype.card (C p) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hw : ∑ _a : C p, w = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hc.ne'
  let G (x : E n) := ∑ a : C p, w • g (scalarIso a x)
  refine ⟨G, ?_, ?_, ?_⟩
  · exact ContDiff.sum fun a _ => (hg.comp (scalarIso (n := n) a).contDiff).const_smul w
  · intro x
    apply Metric.mem_ball.mp
    refine (convex_ball (f x) 1).sum_mem (z := fun a : C p => g (a • x : S n))
      (fun _ _ => (inv_pos.mpr hc).le) hw ?_
    intro a _
    apply Metric.mem_ball.mpr
    simpa only [hf a x] using hclose (a • x)
  · intro a x
    change (∑ b : C p, w • g (b • (a • x) : S n)) = ∑ b : C p, w • g (b • x : S n)
    refine Fintype.sum_equiv (Equiv.mulRight a) _ _ ?_
    intro b
    rw [← mul_smul]
    rfl

#print axioms average

end GrossCrossings.Directional.LensAverage31
