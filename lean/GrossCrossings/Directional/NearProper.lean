import GrossCrossings.Directional.FourthWeight

/-!
# Retaining the mass at full denominators

For a high proper divisor d of a rough D the number of reduced
numerators is at most D/Z. A fourth-moment bound on this grid gives
a saving of sqrt Z in the second moment. Sum over the labelled
denominators before subtracting the proper grids.
-/

namespace GrossCrossings.Directional.Near
open Finset

variable {ι κ : Type*}

/-- Pass from the normalized fourth moment to the proper-grid energy. -/
theorem short_grid (s : Finset ι) (a : ι → ℂ)
    {Z D B : ℝ} (hz : 0 ≤ Z) (hb : 0 ≤ B)
    (hsize : Z * s.card ≤ D)
    (hfour : D * ∑ j ∈ s, ‖a j‖ ^ 4 ≤ B ^ 2) :
    Real.sqrt Z * ∑ j ∈ s, ‖a j‖ ^ 2 ≤ B := by
  have hc : (∑ j ∈ s, ‖a j‖ ^ 2)^2 ≤ (s.card : ℝ) * ∑ j ∈ s, ‖a j‖ ^ 4 := by
    rw [show (∑ j ∈ s, ‖a j‖ ^ 4) = ∑ j ∈ s, (‖a j‖ ^ 2)^2 from
      sum_congr rfl fun _ _ => by ring]
    simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ))
      (fun j => ‖a j‖ ^ 2)
  have h : (Real.sqrt Z * ∑ j ∈ s, ‖a j‖ ^ 2)^2 ≤ B ^ 2 := by
    rw [mul_pow,Real.sq_sqrt hz]
    apply (mul_le_mul_of_nonneg_left hc hz).trans
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hsize
      (sum_nonneg fun j _ => by positivity)).trans hfour
  nlinarith

/-- A bound on the total fourth-moment budgets for the proper
grids leaves half of a given lower bound on the aggregate mass.
The disjoint sets index (D,d), with d=D in the first set. -/
theorem retain_full [DecidableEq ι] (full proper : Finset ι)
    (s : ι → Finset κ) (a : ι → κ → ℂ) (D B : ι → ℝ)
    {Z L : ℝ} (hz : 0 < Z) (hdis : Disjoint full proper)
    (hb : ∀ i ∈ proper, 0 ≤ B i)
    (hsize : ∀ i ∈ proper, Z * (s i).card ≤ D i)
    (hfour : ∀ i ∈ proper, D i * ∑ j ∈ s i, ‖a i j‖ ^ 4 ≤ B i ^ 2)
    (hmass : L ≤ ∑ i ∈ full ∪ proper, ∑ j ∈ s i, ‖a i j‖ ^ 2)
    (hcap : 2 * ∑ i ∈ proper, B i ≤ Real.sqrt Z * L) :
    L/2 ≤ ∑ i ∈ full, ∑ j ∈ s i, ‖a i j‖ ^ 2 := by
  have hp : Real.sqrt Z * (∑ i ∈ proper, ∑ j ∈ s i, ‖a i j‖ ^ 2) ≤
      ∑ i ∈ proper, B i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => short_grid (s i) (a i) hz.le
      (hb i hi) (hsize i hi) (hfour i hi)
  have hsmall : (∑ i ∈ proper, ∑ j ∈ s i, ‖a i j‖ ^ 2) ≤ L/2 := by
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hz)
    linarith only [hp,hcap]
  rw [sum_union hdis] at hmass
  linarith only [hmass,hsmall]

end GrossCrossings.Directional.Near
