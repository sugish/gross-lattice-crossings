import GrossCrossings.Directional.SignFiberAtEdge
import GrossCrossings.Directional.SignFiberEdgeSharp
import GrossCrossings.Directional.SignFiberUniformRows

/-!
# The edge law and its sharp uniform error at a prime-product center

The sample size is shifted by a fixed integer from the rounded center.
The same local estimates must hold uniformly on the cutoff interval [2,3].
We require no subsequence on which the rounding phase has a limit.
-/

namespace GrossCrossings.Directional.SignFiberBoundary

open Filter Topology Real SignFiberAssemblyLink SignFiberPrime SignFiberWindow
  SignFiberEdgeRatio SignFiberEdgeUniform SignFiberAssemblyRate SignFiberUniformRows

variable {a : ℕ} {m R : ℕ → ℕ} {j : ℤ} {B : ℕ → ℝ → ℝ} {δ c v : ℝ}

/-- Read B n x as the unnormalized moment restricted to lengths at most x.
The second conclusion gives the pointwise limit, the third the exact leading
asymptotic for the uniform error after clipping the survival function at 3. -/
def Conclusion (R : ℕ → ℕ) (B : ℕ → ℝ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < B n 3 - B n 2) ∧
  (∀ t : ℝ, 0 ≤ t →
    Tendsto (fun n => (B n 3 - B n (cut (R n) t)) / (B n 3 - B n 2))
      atTop (𝓝 (exp (-t)))) ∧
  Tendsto (fun n => discrepancy (R n) (B n) / loss (R n)) atTop (𝓝 1)

theorem of_local (h : SignFiberPNT.PNT) (hc : AtCenter (q a) m)
    (hr : Tendsto R atTop atTop)
    (H : Weights (blocks m R j) (prob a) R δ c v)
    (hb : Local (blocks m R j) (prob a) R δ c B) : Conclusion R B := by
  obtain ⟨γ, hγ, hB⟩ := prime_approx hc hr H hb
  have hs := SignFiberEdgeSharp.sharp_of_order (B := B) (r := R) (size_atTop hc hr j)
    (hr.eventually (eventually_gt_atTop 3)) (shift_scale h hc hr j)
    hγ (SignFiberEdgeWeight.exp_le hc hr j hγ) hB
  exact ⟨hs.1, fun _ ht => (SignFiberAtEdge.conditional h hc hr hγ hB ht).2, hs.2⟩

/-- The truncation parameters can be chosen before seeing the experiment. -/
theorem at_center (h : SignFiberPNT.PNT) (hc : AtCenter (q a) m)
    (hr : Tendsto R atTop atTop) (j : ℤ) :
    ∃ δ c v, Weights (blocks m R j) (prob a) R δ c v ∧
      ∀ B, Local (blocks m R j) (prob a) R δ c B → Conclusion R B := by
  obtain ⟨δ,c,v,H⟩ := prime_setup h hc hr j
  exact ⟨δ,c,v,H,fun _ hb => of_local h hc hr H hb⟩

end GrossCrossings.Directional.SignFiberBoundary
