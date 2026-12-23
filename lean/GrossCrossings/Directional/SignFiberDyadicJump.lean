import GrossCrossings.Directional.SignFiberDyadicCentered
import GrossCrossings.Directional.SignFiberDyadicSolve
import GrossCrossings.Directional.SignFiberDyadicVariance
import GrossCrossings.Directional.SignFiberDyadicSlope

/-!
# The jump on the grid of consecutive odd primes

From a prime-counting input to adjacent coefficients, then from row
controls at two gates to the jump in the tail. The coefficient statement
holds at every positive scale. The analytic row and remainder estimates
in the probability statement are separate hypotheses.
-/

namespace GrossCrossings.Directional.SignFiberDyadicJump

open Filter Real Topology SignFiberDyadicBand SignFiberLocation SignFiberWindow
open SignFiberDyadicSolve SignFiberDyadicLaw
noncomputable section

variable {m r k : ℕ → ℕ} {x p p' : ℕ → ℝ} {d : ℝ}

theorem coefficient (hp : SignFiberPNT.PNT) (hm : Tendsto m atTop atTop)
    (hw : Tendsto (fun i => (2:ℝ)^(r i-1) / ((m i:ℝ)*log (m i))) atTop (𝓝 dStar))
    (hd : 0 < d)
    (hk : Tendsto (fun i => (k i:ℝ) / m i) atTop (𝓝 (d * log (1 + 1/d)))) :
    Tendsto (fun i => tilted (m i) (r i) (k i + 1) / tilted (m i) (r i) (k i))
      atTop (𝓝 (dStar/d)) := by
  have hi := SignFiberDyadicSolve.interior hm hd hk
  have hstar := dStar_pos
  have hv := SignFiberDyadicSolve.limit (SignFiberPNT.nth_limit hp 1) hm hd hk hi
  have hratio : Tendsto (fun i => v m k i / 2^(r i-1)) atTop (𝓝 (d/dStar)) := by
    refine (hv.div hw hstar.ne').congr' ?_
    filter_upwards [hm.eventually_gt_atTop 1] with i hi'
    have hm' : (1:ℝ) < m i := by exact_mod_cast hi'
    have h0 := log_pos hm'
    have h1 := zero_lt_one.trans hm'
    simp only [Pi.div_apply]
    field_simp
  have hV := SignFiberDyadicVariance.odd_primes hp hm hd hv
  have ht := SignFiberDyadicCentered.centered_ratio (div_pos hd hstar) hratio
    ((spec hi).mono fun _ e => e.2) hV
  rw [one_div, inv_div] at ht
  exact ht

/-- The same scale multiplier x² is used before and after the jump. -/
theorem variable_jump (hp : SignFiberPNT.PNT) (hm : Tendsto m atTop atTop)
    (hr : Tendsto r atTop atTop) (hkt : Tendsto k atTop atTop)
    (hw : Tendsto (fun i => (2:ℝ)^(r i-1) / ((m i:ℝ)*log (m i))) atTop (𝓝 dStar))
    (hd : 0 < d)
    (hk : Tendsto (fun i => (k i:ℝ) / m i) atTop (𝓝 (d * log (1 + 1/d))))
    (H : Controlled m k x (fun _ => 1) p)
    (H' : Controlled m (fun i => k i + 1) x
      (fun i => ((2:ℝ) ^ k i + 1) / 2^(k i + 1)) p') :
    Tendsto (fun i => p' i / p i / (8 / 2^r i)) atTop (𝓝 (dStar/d)) := by
  have hc := coefficient hp hm hw hd hk
  have h0 : dStar/d ≠ 0 := (div_pos dStar_pos hd).ne'
  have hq := hc.div_const (dStar/d)
  rw [div_self h0] at hq
  have h1 := H.limit
  simp only [one_pow, mul_one] at h1
  have h2 : Tendsto (fun i => (p' i / (dStar/d)) /
      (x i ^ 2 * level (m i) (k i + 1) / (dStar/d)) *
      (((2:ℝ)^k i + 1) / 2^(k i + 1)) ^ 3) atTop (𝓝 1) := by
    simpa only [div_div_div_cancel_right₀ h0] using H'.limit
  obtain ⟨_,_,_,_,_,_,hrows,_⟩ := H
  have hj := jump hkt h1 h2 (by
    filter_upwards [hrows,hr.eventually_gt_atTop 0] with i hh hr'
    rw [div_right_comm, mul_div_mul_left _ _ (pow_ne_zero 2 hh.area.ne'),
      div_mul_eq_mul_div, level_ratio hh.central hr']) hq
  have h := hj.mul_const (dStar/d)
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards with i

  rw [div_right_comm (p' i) (dStar/d), div_right_comm _ (dStar/d), div_mul_cancel₀ _ h0]

/-- At the principal density θ, under the two physical row controls.
Neither a Gaussian local approximation nor any coefficient-ratio input
is required. -/
theorem central (hp : SignFiberPNT.PNT) (hm : Tendsto m atTop atTop)
    (hr : Tendsto r atTop atTop) (hkt : Tendsto k atTop atTop)
    (hw : Tendsto (fun i => (2:ℝ)^(r i-1) / ((m i:ℝ)*log (m i))) atTop (𝓝 dStar))
    (hk : Tendsto (fun i => (k i:ℝ) / m i) atTop (𝓝 θ))
    (H : Controlled m k x (fun _ => 1) p)
    (H' : Controlled m (fun i => k i + 1) x
      (fun i => ((2:ℝ) ^ k i + 1) / 2^(k i + 1)) p') :
    Tendsto (fun i => p' i / p i / (8 / 2^r i)) atTop (𝓝 1) ∧
    Tendsto (fun i => (p i - p' i) / p i) atTop (𝓝 1) := by
  rw [← SignFiberDyadicSlope.at_star] at hk
  have hq := coefficient hp hm hw dStar_pos hk
  rw [div_self dStar_pos.ne'] at hq
  exact boundary hr hkt H H' hq

end
end GrossCrossings.Directional.SignFiberDyadicJump
