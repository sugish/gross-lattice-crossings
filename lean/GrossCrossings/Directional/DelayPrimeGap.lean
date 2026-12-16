import GrossCrossings.Directional.DelayStability
import Mathlib.Data.Nat.Prime.Basic

/-!
# Arithmetic separation from the optimal scale

Take u = p^(1/8) and z = r²/u² on the branch with prime index r.
A near optimum requires the prime r to be close to √(C/M) times u.
The distance estimate holds with any lower bound common to all primes.
The arithmetic identification of this branch is on paper.
-/

open Real
namespace GrossCrossings.Directional.DelayOpt
noncomputable section

def scale : ℝ := √(C/M)

/-- This is the scaled version of the proximity of z to C/M. -/
theorem scale_gap {a b j z h u r : ℝ} (hf : Feasible a b j z) (hh : 0 < h)
    (he : h ≤ envelope a b j z) (hδ : C^2-h^2 ≤ 1/6)
    (hu : 0 < u) (hr : 0 ≤ r) (hz : r^2 = z*u^2) :
    scale * |r - scale*u| ≤ 12*C*u*(C-h) := by
  have hc : 0 < C := by unfold C; positivity
  have hm : 0 < M := by unfold M; positivity
  have hs : 0 ≤ scale := Real.sqrt_nonneg _
  have hsq : scale^2 = C/M := sq_sqrt (by positivity)
  have hnear := (stable hf hh he hδ).2.2.2
  have had : C^2-h^2 ≤ 2*C*(C-h) := by nlinarith only [sq_nonneg (C-h)]
  apply le_of_mul_le_mul_right _ hu
  calc
    _ = scale*u*|r-scale*u| := by ring
    _ ≤ (r+scale*u)*|r-scale*u| :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hr) (abs_nonneg _)
    _ = |(z-C/M)*u^2| := by
      rw [← abs_of_nonneg (show 0 ≤ r+scale*u by positivity), ← abs_mul]
      congr 1
      linarith only [hz,congrArg (fun x : ℝ => u^2*x) hsq]
    _ = |z-C/M| * u^2 := by rw [abs_mul,abs_of_nonneg (sq_nonneg u)]
    _ ≤ 12*C*u*(C-h)*u := by
      linarith only [mul_le_mul_of_nonneg_right hnear (sq_nonneg u),
        mul_le_mul_of_nonneg_right had (sq_nonneg u)]

/-- A prime-free interval at the optimal scale forces a loss in the
original, unnormalized delay. Here d is the larger squared minimum. -/
theorem prime_gap {a b z h u d n L : ℝ} {r : ℕ} (hf : Feasible a b 1 z)
    (hh : 0 < h) (he : h ≤ envelope a b 1 z) (hδ : C^2-h^2 ≤ 1/6)
    (hu : 0 < u) (hr : r.Prime) (hz : (r:ℝ)^2 = z*u^2)
    (hn : n = h*u^6+d/4)
    (hgap : ∀ q : ℕ, q.Prime → L ≤ |(q:ℝ)-scale*u|) :
    scale*L*u^5 ≤ 12*C*(C*u^6-n+d/4) := by
  have hs : 0 ≤ scale := Real.sqrt_nonneg _
  have h₁ := scale_gap hf hh he hδ hu (Nat.cast_nonneg r) hz
  have h₂ := le_trans (mul_le_mul_of_nonneg_left (hgap r hr) hs) h₁
  rw [hn]
  linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ u^5 by positivity)]

end
end GrossCrossings.Directional.DelayOpt
