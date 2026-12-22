import GrossCrossings.Directional.SignFiberSecondLocation
import GrossCrossings.Directional.SignFiberEdgeScale
import GrossCrossings.Directional.SignFiberOuter

/-!
# The second transition when the upper cutoff is removed

The score is the excess above the ordinary contribution. The three
absolute errors refer to the total, the diameter, and a moving cutoff.
The score expansion has to be accurate over a displacement of order log r.
-/

namespace GrossCrossings.Directional.SignFiberSecondWindow

open Filter Real Topology SignFiberClipped SignFiberEdgeRatio

noncomputable def A : ℝ := 8 * √(2 / π)

variable {r : ℕ → ℕ} {κ D m μ Q H : ℕ → ℝ} {B : ℕ → ℝ → ℝ} {θ d t : ℝ}

/-- At fixed offset d from the earlier center, the rescaled logarithmic
distance has an exponential component with odds exp (-θ d).
The rest of the mass escapes to infinity. -/
theorem second_window (hr : Tendsto r atTop atTop) (ht : 0 ≤ t)
    (hθ : 0 < θ) (hκ : Tendsto κ atTop (𝓝 θ))
    (hsmall : Tendsto (fun n => (κ n - θ) * log (r n : ℝ)) atTop (𝓝 0))
    (hD : ∀ᶠ n in atTop, 0 < D n)
    (hscore : Tendsto (fun n => log (D n) + κ n * (m n - μ n)) atTop (𝓝 0))
    (hpos : Tendsto (fun n => m n - (μ n - ((3/2) * log (r n : ℝ) - log A) / θ))
      atTop (𝓝 d))
    (hQ : ∀ᶠ n in atTop, Q n = ((r n : ℝ) - 3) / (r n : ℝ) * D n)
    (hH : Tendsto (fun n => H n - (1 + Q n * ((r n : ℝ) / (r n - 3 : ℝ))))
      atTop (𝓝 0))
    (h₂ : Tendsto (fun n => B n 2 - Q n * K (r n) 2) atTop (𝓝 0))
    (ha : Tendsto (fun n => B n (cut (r n) t) - Q n * K (r n) (cut (r n) t))
      atTop (𝓝 0)) :
    Tendsto (fun n => H n - B n 2) atTop (𝓝 (1 + exp (-θ * d))) ∧
    Tendsto (fun n => (B n (cut (r n) t) - B n 2) / (H n - B n 2)) atTop
      (𝓝 (exp (-θ * d) * (1 - exp (-t)) / (1 + exp (-θ * d)))) := by
  have hA : 0 < A := by unfold A; positivity
  have hq := SignFiberSecondLocation.Q_limit hr hθ hκ hsmall hA hD hscore hpos hQ
  have hs := SignFiberEdgeScale.edge_scale_finite hr hq
  rw [mul_assoc (exp (-θ * d) / A), show 8 * √(2 / π) = A from rfl,
    div_mul_cancel₀ _ hA.ne'] at hs
  exact SignFiberOuter.finite_limit hr ht hH h₂ ha (exp_pos _).le hs

end GrossCrossings.Directional.SignFiberSecondWindow
