import GrossCrossings.Directional.SignFiberBeyondLower
import GrossCrossings.Directional.SignFiberEdgeRate
import GrossCrossings.Directional.SignFiberEdgeRatio

/-!
# From three exponential error estimates to the logarithmic edge law

Here B is the restricted moment and Q is its geometric coefficient.
The approximation estimates are inputs. The lower bound for the tail
and all normalization steps follow from the clipped section integral.
-/

namespace GrossCrossings.Directional.SignFiberEdgeLimit

open Filter Real SignFiberClipped SignFiberBeyond SignFiberBeyondLower
  SignFiberEdgeRate SignFiberEdgeRatio
open scoped Real Topology

/-- A lower bound directly in terms of the cumulative section integral. -/
theorem tail_lower {j : ℕ} (hj : 3 < j) :
    6 / (π * ((j : ℝ) - 3) * √(j : ℝ)) ≤ (j : ℝ) / ((j : ℝ) - 3) - K j 2 := by
  rw [K_tail_integral hj le_rfl]
  exact tail_two_lower hj

/-- For three moving observations with exponentially small absolute errors,
the denominator is eventually positive and the survival ratio tends to exp(-t).
The coefficient Q may itself tend to zero under the stated lower bound. -/
theorem edge_limit_of_exp {m r : ℕ → ℕ} {Q : ℕ → ℝ} {B : ℕ → ℝ → ℝ} {t c : ℝ}
    (ht : 0 ≤ t) (hr : Tendsto r atTop atTop) (hm : Tendsto m atTop atTop)
    (hrm : ∀ᶠ n in atTop, r n ≤ m n) (hc : 0 < c)
    (hQ : ∀ᶠ n in atTop, exp (-c * (m n : ℝ) / 2) ≤ Q n)
    (h₂ : ∀ᶠ n in atTop, |B n 2 - Q n * K (r n) 2| ≤ exp (-c * (m n : ℝ)))
    (ha : ∀ᶠ n in atTop,
      |B n (cut (r n) t) - Q n * K (r n) (cut (r n) t)| ≤ exp (-c * (m n : ℝ)))
    (h₃ : ∀ᶠ n in atTop, |B n 3 - Q n * K (r n) 3| ≤ exp (-c * (m n : ℝ))) :
    (∀ᶠ n in atTop, 0 < B n 3 - B n 2) ∧
    Tendsto (fun n => (B n 3 - B n (cut (r n) t)) / (B n 3 - B n 2))
      atTop (𝓝 (exp (-t))) := by
  have hpos : ∀ᶠ n in atTop, 0 < Q n := hQ.mono fun _ h => (exp_pos _).trans_le h
  have rel (x : ℕ → ℝ)
      (hx : ∀ᶠ n in atTop, |B n (x n) - Q n * K (r n) (x n)| ≤ exp (-c * (m n : ℝ))) :
      Tendsto (fun n => (B n (x n) - Q n * K (r n) (x n)) / scale (r n) (Q n))
        atTop (𝓝 0) :=
    relative_error_of_exp (E := fun n => B n (x n) - Q n * K (r n) (x n))
      (ε := fun n => exp (-c * (m n : ℝ))) tail_lower hr hm hrm hc hQ hx
      (Eventually.of_forall fun _ => le_rfl)
  have h₂' := rel (fun _ => 2) h₂
  have ha' := rel (fun n => cut (r n) t) ha
  have h₃' := rel (fun _ => 3) h₃
  exact ⟨edge_den_pos (B := B) hr hpos h₂' h₃', edge_ratio (B := B) ht hr hpos h₂' ha' h₃'⟩

end GrossCrossings.Directional.SignFiberEdgeLimit
