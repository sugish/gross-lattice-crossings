import GrossCrossings.Directional.DelayProfile

/-!
# From asymmetric windows to the coefficient in the joint frequency

Here t denotes the positive eighth root of p/P. The input from prime
counting consists of estimates on the cells of a finite partition.
The comparison allows the real-zero weight and the number of primes
in a cell to vary. No lower bound on an individual cell is assumed.
-/

open Finset Filter Topology Real
namespace GrossCrossings.Directional.JointWindow
open GrossCrossings.Directional.DelayOpt
noncomputable section

def lam : ℝ := √(C / M)
def rho : ℝ := 7/19
def coeff : ℝ := 104 * lam / (7 * C)
def width (t g : ℝ) : ℝ := 4 * g / (M * lam^2 * t)

private theorem mpos : 0 < M := by unfold M; positivity
private theorem cpos : 0 < C := by unfold C; positivity
private theorem lpos : 0 < lam := by
  exact sqrt_pos.2 (div_pos cpos mpos)

theorem normalization : M * lam^2 = C := by
  unfold lam
  rw [sq_sqrt (div_pos cpos mpos).le]
  field_simp [mpos.ne']

/-- The two linearized losses at the endpoints both equal the target. -/
theorem edge {t : ℝ} (ht : 0 < t) (g : ℝ) :
    (2*M*lam) * ((lam*t/8) * width t g) = g ∧
    (2*M*lam) * rho * ((lam*t/8) * (width t g / rho)) = g := by
  unfold width rho
  constructor <;> field_simp [mpos.ne', lpos.ne'] <;> ring

/-- The derivative of the center map cancels the eighth root t.
This equality tests both the width normalization and the ratio of slopes. -/
theorem combine {t : ℝ} (ht : 0 < t) (g : ℝ) :
    lam * t * (width t g + width t g / rho) = coeff * g := by
  unfold coeff width rho
  rw [normalization]
  field_simp [cpos.ne', lpos.ne']
  ring

/-- h is the cell length, d the local density and b the relative width.
The formula uses the prime-center count, the count per center,
and the full asymmetric width, in that order. -/
theorem cell {t P R L : ℝ} (ht : 0 < t) (hp : 0 < P) (hr : 0 < R)
    (hl : 0 < L) (h d g w : ℝ) :
    (lam * R * h / (t^7 * P * L)) * (d * t^8 * P / L)
      * (w / R) * (width t g + width t g / rho) =
    (d * h / L) * (coeff * w / L) * g := by
  calc
    _ = (d*h/L) * (w/L) * (lam*t*(width t g + width t g/rho)) := by
      field_simp
    _ = _ := by rw [combine ht]; ring

/-- Assemble local relative comparisons and two discarded remainders. -/
theorem assemble {ι : Type*} (I : Finset ι) (x y : ι → ℝ)
    {k e X Y : ℝ} (hk : 0 ≤ k) (he : 0 ≤ e)
    (hx : |X - ∑ i ∈ I, x i| ≤ e * X)
    (hy : |Y - ∑ i ∈ I, y i| ≤ e * k * X)
    (hloc : ∀ i ∈ I, |y i - k * x i| ≤ e * k * x i) :
    |Y - k * X| ≤ (3 + e) * e * (k * X) := by
  have hl : |(∑ i ∈ I, y i) - k * (∑ i ∈ I, x i)| ≤
      e * k * (∑ i ∈ I, x i) := by
    rw [mul_sum, ← sum_sub_distrib, mul_sum]
    exact le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum hloc)
  have hr : k * (∑ i ∈ I, x i) ≤ k * (X + e*X) := by
    exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hx).1]) hk
  have hm := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 hk
  have hn := mul_le_mul_of_nonneg_left hr he
  rcases abs_le.mp hy with ⟨a,b⟩
  rcases abs_le.mp hl with ⟨c,d⟩
  apply abs_le.mpr
  constructor <;> linarith

/-- Passing to relative errors needs positivity of the total main term
only. It may shrink arbitrarily quickly. -/
theorem relative {X Y k e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < k n * X n)
    (h : ∀ᶠ n in atTop, |Y n - k n * X n| ≤ (3 + e n) * e n * (k n * X n)) :
    Tendsto (fun n => Y n / (k n * X n)) atTop (𝓝 1) := by
  have hv : Tendsto (fun n => (3 + e n) * e n) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (3:ℝ))).add he).mul he
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ hv
  filter_upwards [hp,h] with n hn hh
  rw [Real.dist_eq, div_sub_one hn.ne', abs_div, abs_of_pos hn]
  exact (div_le_iff₀ hn).mpr hh

end
end GrossCrossings.Directional.JointWindow
