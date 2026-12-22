import GrossCrossings.Directional.SignFiberAssemblyRate
import GrossCrossings.Directional.SignFiberTailInput
import GrossCrossings.Directional.SignFiberUnified

/-!
# From local estimates at the shifted prime grid to the joint law

The prime factors in the grid are indexed by Fin, whereas conditional
fiber estimates use a finite range of natural numbers. These descriptions
give exactly the same score, including when a negative shift clips at zero.

The input about the experiment consists of the integrated conditional
estimates and the decomposition of each actual moment. No distribution
or asymptotic assumption on the moments themselves is used.
-/

namespace GrossCrossings.Directional.SignFiberAssemblyLink

open Filter Topology Real Finset MeasureTheory SignFiberFormula SignFiberAssembly
  SignFiberAssemblyRate SignFiberPrime SignFiberUnified SignFiberLocation
noncomputable section

variable {a : ℕ} {m R : ℕ → ℕ} {j : ℤ} {δ c v b : ℝ}

/-- The number of prime inputs after taking a subsequence and a fixed shift. -/
def size (m R : ℕ → ℕ) (j : ℤ) (n : ℕ) : ℕ := SignFiberRounding.shift (m (R n)) j

def blocks (m R : ℕ → ℕ) (j : ℤ) (n : ℕ) : Finset ℕ := range (size m R j n)

def prob (a : ℕ) (_n i : ℕ) : ℝ := 1 / ((q a i : ℝ) + 1)

/-- The grid probability at the first prime already accounts for the
order-four input used in place of the even prime. -/
theorem grid_eq_range (a : ℕ) (m R : ℕ → ℕ) (j : ℤ) :
    grid a m R j = fun n => score (blocks m R j n) (prob a n) (R n) := by
  funext n
  unfold grid score blocks prob size
  simp only [card_univ, Fintype.card_fin, card_range, probability_eq]
  rw [Fin.prod_univ_eq_prod_range
    (fun i => 1 + ((2 : ℝ) ^ (R n - 1) - 1) * (1 / ((q a i : ℝ) + 1)))]

theorem size_atTop (hc : SignFiberWindow.AtCenter (q a) m)
    (hr : Tendsto R atTop atTop) (j : ℤ) :
    Tendsto (size m R j) atTop atTop := by
  have hm := crossing_atTop (m := m) (q_strictMono a) (hc.mono fun _ h => Or.inr h)
  exact (SignFiberShift.index_atTop hm j).comp hr

theorem blocks_atTop (hc : SignFiberWindow.AtCenter (q a) m)
    (hr : Tendsto R atTop atTop) (j : ℤ) :
    Tendsto (fun n => (blocks m R j n).card) atTop atTop := by
  simp only [blocks, card_range]
  exact size_atTop hc hr j

/-- The translation by j preserves the critical scale required for both tails. -/
theorem shift_scale (h : SignFiberPNT.PNT) (hc : SignFiberWindow.AtCenter (q a) m)
    (hr : Tendsto R atTop atTop) (j : ℤ) :
    Tendsto (fun n => w (R n) / ((size m R j n : ℝ) * log (size m R j n))) atTop
      (𝓝 dStar) := by
  have hp (i : ℕ) := (q_prime a i).pos
  have hm := crossing_atTop (m := m) (q_strictMono a) (hc.mono fun _ h' => Or.inr h')
  have hs := (SignFiberWindow.first_location (q_strictMono a) hp (prime_scale h a) hc).comp hr
  have hm' : Tendsto (fun n => (m (R n) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hm.comp hr)
  have ht := SignFiberShift.translate_scale hm' j
  have hdiv := hs.div ht one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hm'.eventually (eventually_gt_atTop 1),
    (hm.comp hr).eventually (eventually_ge_atTop j.natAbs)] with n hmn hj
  have hj' : 0 ≤ (m (R n) : ℤ) + j := by
    change j.natAbs ≤ m (R n) at hj
    omega
  have hpos : 0 < (m (R n) : ℝ) * log (m (R n)) :=
    mul_pos (zero_lt_one.trans hmn) (log_pos hmn)
  simp only [Pi.div_apply, Function.comp_apply, size, w, SignFiberRounding.shift_cast _ j hj',
    div_div_div_cancel_right₀ hpos.ne']

/-- The prime input supplies a common choice of cutoff fraction, gain and
tilt for every truncation of the experiment. -/
theorem prime_setup (h : SignFiberPNT.PNT) (hc : SignFiberWindow.AtCenter (q a) m)
    (hr : Tendsto R atTop atTop) (j : ℤ) :
    ∃ δ c v, Weights (blocks m R j) (prob a) R δ c v := by
  have hp (i : ℕ) := (q_prime a i).pos
  have hlim := SignFiberWindow.product_limit (q_strictMono a) hp (prime_scale h a)
  have hu := SignFiberTailInput.primeUpper hp hlim
    (SignFiberComparison.correction_tendsto (q_strictMono a)) (size_atTop hc hr j)
    dStar_pos (shift_scale h hc hr j)
  refine prime_weights dStar_pos f_dStar (blocks_atTop hc hr j)
    (p := fun i => (q a i : ℝ)) (fun i => by exact_mod_cast hp i) ?_ hu
  exact Eventually.of_forall fun _ _ _ => ⟨by unfold prob; positivity, le_rfl⟩

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {ν : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℕ} {Z : ∀ n, Ω n → ℝ}

/-- Inputs still needed about the actual experiment. Each fixed nonnegative
cutoff can have its own constants and starting index. The two equalities
identify the ordinary, single-fiber and residual contributions in that
experiment, without assuming estimates for the resulting total sums. -/
def LocalRows (ν : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℕ) (Z : ∀ n, Ω n → ℝ)
    (a : ℕ) (m R : ℕ → ℕ) (j : ℤ) (δ c : ℝ) : Prop :=
  ∀ z : ℝ, 0 ≤ z → ∃ (B : Rates c) (D : ℕ → ℕ) (cut full : ℕ → Data ℕ),
    ∀ᶠ n in atTop,
      Rows B (blocks m R j n) (R n) (D n) δ z (cut n) (full n) ∧
      SignFiberGridMoment.truncated (ν n) (X n) (Z n) (R n) z =
        value (blocks m R j n) (prob a n) (cut n) ∧
      SignFiberGridMoment.total (ν n) (X n) (R n) =
        value (blocks m R j n) (prob a n) (full n)

/-- The score is the same at every truncation. The vanishing error sequence
is allowed to depend on the cutoff. -/
theorem moments_of_rows (hc : SignFiberWindow.AtCenter (q a) m)
    (hr : Tendsto R atTop atTop) (H : Weights (blocks m R j) (prob a) R δ c v)
    (hrows : LocalRows ν X Z a m R j δ c) :
    SignFiberGridMoment.MomentEstimates ν X Z R (grid a m R j) := by
  rw [grid_eq_range]
  intro z hz
  obtain ⟨B, D, cut, full, h⟩ := hrows z hz
  have he := estimates_of_rates (cut := cut) (full := full) (D := D)
    B H (blocks_atTop hc hr j) hr hz (h.mono fun _ hn => hn.1)
  refine ⟨_, he.grows, he.small, he.nonneg, ?_, ?_⟩
  · filter_upwards [h, he.restricted] with n hn he'
    rw [hn.2.1]
    exact he'
  · filter_upwards [h, he.total] with n hn he'
    rw [hn.2.2]
    exact he'

/-- Choose the parameters before choosing the experiment. In particular,
the conditional input can be supplied independently for each cutoff. -/
theorem prime_moments (h : SignFiberPNT.PNT) (hc : SignFiberWindow.AtCenter (q a) m)
    (hr : Tendsto R atTop atTop) (j : ℤ) :
    ∃ δ c v, Weights (blocks m R j) (prob a) R δ c v ∧
      ∀ {S : ℕ → Type*} [∀ n, MeasurableSpace (S n)]
        {μ : ∀ n, Measure (S n)} {Y : ∀ n, S n → ℕ} {z : ∀ n, S n → ℝ},
        LocalRows μ Y z a m R j δ c →
          SignFiberGridMoment.MomentEstimates μ Y z R (grid a m R j) := by
  obtain ⟨δ, c, v, H⟩ := prime_setup h hc hr j
  exact ⟨δ, c, v, H, fun {_} _ {_} {_} {_} => moments_of_rows hc hr H⟩

/-- Use the witnesses from prime_setup and the local analytic inputs at
their cutoff and rate. The prime number theorem is an explicit assumption. -/
theorem joint_of_rows (h : SignFiberPNT.PNT) (hc : SignFiberWindow.AtCenter (q a) m)
    (hr : Tendsto R atTop atTop)
    (hb : Tendsto (fun n => SignFiberWindow.phase (q a) m (R n)) atTop (𝓝 b))
    (j : ℤ) (hI : ∀ n, Integrable (SignFiberGridMoment.weight (X n) (R n)) (ν n))
    (htot : ∀ n, 0 < SignFiberGridMoment.total (ν n) (X n) (R n))
    (hz : ∀ n, Measurable (Z n)) (hz₀ : ∀ n, ∀ᵐ ω ∂ν n, 0 ≤ Z n ω)
    (H : Weights (blocks m R j) (prob a) R δ c v) (hrows : LocalRows ν X Z a m R j δ c) :
    Tendsto (fun r => (2 : ℝ) ^ (r - 1) / ((m r : ℝ) * log (m r))) atTop (𝓝 dStar) ∧
    0 ≤ b ∧ b ≤ 1 ∧
    Tendsto (fun n => SignFiberGridMoment.total (ν n) (X n) (R n)) atTop
      (𝓝 (1 + SignFiberWindow.excess j b)) ∧
    SignFiberWindowLaw.WeakLaw
      (fun n => SignFiberGridMoment.law (ν n) (X n) (Z n) (R n))
      (SignFiberWindow.excess j b / (1 + SignFiberWindow.excess j b)) :=
  SignFiberUnified.joint h hc hr hb j hI htot hz hz₀ (moments_of_rows hc hr H hrows)

end
end GrossCrossings.Directional.SignFiberAssemblyLink
