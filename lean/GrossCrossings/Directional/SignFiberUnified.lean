import GrossCrossings.Directional.SignFiberPNT
import GrossCrossings.Directional.SignFiberWindow
import GrossCrossings.Directional.SignFiberWindowLaw
import GrossCrossings.Directional.SignFiberGridMoment

/-!
# Position, growing moment and shape on the same sequence

Index the list of primes from zero. a = 0 and a = 1 give the two
extremal lists. We assume PNT and the analytic estimates on the two
falling-factorial integrals. The latter are stated on the sample
spaces themselves, which can vary with n.
-/

namespace GrossCrossings.Directional.SignFiberUnified

open MeasureTheory Filter Topology Real SignFiberWindow SignFiberLocation
  SignFiberGridMoment SignFiberCrossing SignFiberRounding SignFiberWindowLaw SignFiberPrime

noncomputable section

/-- The local probabilities are those of the primitive grids at the
shifted integer sample size. -/
def grid (a : ℕ) (m R : ℕ → ℕ) (j : ℤ) (n : ℕ) : ℝ :=
  SignFiberFormula.score Finset.univ
    (SignFiberGrid.probability (orders a (shift (m (R n)) j))) (R n)

theorem prime_scale (h : SignFiberPNT.PNT) (a : ℕ) : PrimeScale (q a) :=
  SignFiberPNT.nth_limit h a

/-- Choice of integer centers independent of the later subsequence. -/
theorem centers {a : ℕ} (ha : a ≤ 1) :
    ∃ m : ℕ → ℕ, AtCenter (q a) m ∧
      ∀ r, 5 ≤ r → ⌈center (model (q a) r) (m r)⌉ = (m r : ℤ) ∧
        ∀ x, IsZero (model (q a) r) x ↔ x = center (model (q a) r) (m r) := by
  have he : ∀ r : ℕ, ∃ i, 5 ≤ r → IsCrossing (model (q a) r) i := by
    intro r
    by_cases hr : 5 ≤ r
    · obtain ⟨i,hi⟩ := (prime_crossings ha hr).2.exists
      exact ⟨i,fun _ => hi⟩
    · exact ⟨0,fun h => (hr h).elim⟩
  choose m hm using he
  refine ⟨m, (eventually_ge_atTop 5).mono (fun r hr => hm r hr), fun r hr =>
    ⟨ceil_center (hm r hr), fun x => zero_iff (hm r hr) (fun i _ => D_pos _ (by omega) i)⟩⟩

variable {a : ℕ} {m R : ℕ → ℕ} {b : ℝ}
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {ν : (n : ℕ) → Measure (Ω n)} {X : (n : ℕ) → Ω n → ℕ} {Z : (n : ℕ) → Ω n → ℝ}

/-- The critical ratio and the rounding phase refer to the corrected
product. X is the count and Z the rescaled length. The conclusion
uses the measure biased by ordered tuples of distinct hits. -/
theorem joint (h : SignFiberPNT.PNT) (hc : AtCenter (q a) m)
    (hr : Tendsto R atTop atTop) (hb : Tendsto (fun n => phase (q a) m (R n)) atTop (𝓝 b))
    (j : ℤ) (hI : ∀ n, Integrable (weight (X n) (R n)) (ν n))
    (htot : ∀ n, 0 < total (ν n) (X n) (R n))
    (hz : ∀ n, Measurable (Z n)) (hz₀ : ∀ n, ∀ᵐ ω ∂ν n, 0 ≤ Z n ω)
    (he : MomentEstimates ν X Z R (grid a m R j)) :
    Tendsto (fun r : ℕ => (2:ℝ)^(r-1) / ((m r : ℝ) * log (m r))) atTop (𝓝 dStar) ∧
    0 ≤ b ∧ b ≤ 1 ∧
    Tendsto (fun n => total (ν n) (X n) (R n)) atTop (𝓝 (1 + excess j b)) ∧
    WeakLaw (fun n => law (ν n) (X n) (Z n) (R n)) (excess j b / (1 + excess j b)) := by
  have hl := first_location (q_strictMono a) (fun i => (q_prime a i).pos) (prime_scale h a) hc
  have hb' := phase_limit_mem (m := fun n => m (R n)) (U := fun n => model (q a) (R n))
    (hr.eventually hc) hb
  refine ⟨hl,hb'.1,hb'.2,?_⟩
  let i : ∀ n, IsProbabilityMeasure (law (ν n) (X n) (Z n) (R n)) :=
    fun n => law_probability (hI n) (htot n) (hz n)
  obtain ⟨ε,hε⟩ := he 2 (by norm_num)
  exact of_excess (fun n => law_nonneg (X n) (R n) (hz n) (hz₀ n))
    (moment_input hI htot hz he) hε (exp_pos _).le (prime_grid (prime_scale h a) hc hr hb j)

/-- The excess is also the odds of observing the finite part in the limit. -/
theorem odds (j : ℤ) (b : ℝ) :
    let prob := excess j b / (1 + excess j b)
    prob / (1 - prob) = excess j b := by
  have hp : 0 < excess j b := exp_pos _
  dsimp only
  rw [one_sub_div (by positivity), add_sub_cancel_right, div_div_div_cancel_right₀ (by positivity),
    div_one]

end
end GrossCrossings.Directional.SignFiberUnified
