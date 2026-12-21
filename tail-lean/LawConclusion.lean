import LawTable
import LawDensity
import LawUniform
import LawMeasure

/-!
# The natural density of the explicit marked-axis test

The table is the concrete list of 247 conditions. Below we compute the
actual prime density of the predicate it defines together with the
long-axis congruence. Applying the last two statements to a new statistic
requires the displayed pointwise reduction at right-hand thresholds.
-/

noncomputable section
namespace LowerLaw
open Filter Topology MeasureTheory Set ProbabilityTheory
open GrossCrossings.Directional.Tail

theorem density (x : ℝ) (hx : 20 < x) :
    Tendsto (primeDensity (accepted x)) atTop (𝓝 (mass x)) :=
  density_of_uniform x hx uniform

def passes (x : ℝ) (p : ℕ) : Prop :=
  ¬ tableHit (p:ℤ) x ∧ ¬ longAxis x (p:ℤ)

theorem passes_iff {p : ℕ} {x : ℝ} (hp : p.Prime) (h : 3 < p) (hx : 20 < x) :
    passes x p ↔ accepted x p := by
  have h2 : (p:ℤ) % 2 ≠ 0 := by
    have hc := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    have := Nat.prime_two.coprime_iff_not_dvd.mp hc
    rw [Nat.dvd_iff_mod_eq_zero] at this
    omega
  have h3 : (p:ℤ) % 3 ≠ 0 := by
    have hc := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
    have := Nat.prime_three.coprime_iff_not_dvd.mp hc
    rw [Nat.dvd_iff_mod_eq_zero] at this
    omega
  unfold passes accepted fixed
  rw [table_iff h2 h3 hx]
  exact and_congr_left' (by omega)

theorem test_density (x : ℝ) (hx : 20 < x) :
    Tendsto (primeDensity (passes x)) atTop (𝓝 (mass x)) := by
  refine primeDensity_congr ?_ (density x hx)
  filter_upwards [eventually_gt_atTop 3] with p hp
  exact fun h => (passes_iff h hp hx).symm

def Reduces (z : ℕ → ℝ) (x : ℝ) : Prop :=
  ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ p : ℕ in atTop, p.Prime →
    (z p ≤ slope x + ε ↔ passes x p)

theorem from_reduction {z : ℕ → ℝ} {x : ℝ} (hx : 20 < x) (h : Reduces z x) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),
      Tendsto (primeDensity (fun p => z p ≤ slope x + ε)) atTop (𝓝 (mass x)) := by
  filter_upwards [h] with ε hε
  refine primeDensity_congr ?_ (test_density x hx)
  filter_upwards [hε] with p hp
  exact fun h' => (hp h').symm

theorem cdf_from_reduction {z : ℕ → ℝ} {x : ℝ} {μ : ProbabilityMeasure ℝ}
    (hx : 20 < x) (h : Reduces z x) (hw : Tendsto (primeLaw z) atTop (𝓝 μ)) :
    (μ : Measure ℝ).real (Iic (slope x)) = mass x := by
  rw [← cdf_eq_real]
  apply cdf_of_right_limits hw
  filter_upwards [from_reduction hx h] with ε he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with X hX
  exact (primeLaw_cdf z hX (slope x + ε)).symm

end LowerLaw
end
#print axioms LowerLaw.density
#print axioms LowerLaw.test_density
#print axioms LowerLaw.from_reduction
#print axioms LowerLaw.cdf_from_reduction
