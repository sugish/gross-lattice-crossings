import GrossCrossings.Directional.SignFiberLocation
import GrossCrossings.Directional.SignFiberComparison
import GrossCrossings.Directional.SignFiberLogAverage
import GrossCrossings.Directional.SignFiberEntropy
import GrossCrossings.Directional.SignFiberRounding
import GrossCrossings.Directional.SignFiberShift
import GrossCrossings.Directional.SignFiberPrime

/-!
# One parameter for the position and the rounded critical window

An asymptotic for the entries of the prime list is the only number-theoretic
input here. The conclusion concerns the corrected product. Passage to the
observed count and shape uses separate error estimates.
-/

namespace GrossCrossings.Directional.SignFiberWindow

open Filter Topology Real Finset SignFiberCrossing SignFiberLocation SignFiberRounding
noncomputable section

def PrimeScale (p : ℕ → ℕ) : Prop :=
  Tendsto (fun i : ℕ => (p i : ℝ) / (((i : ℝ) + 1) * log ((i : ℝ) + 1))) atTop (𝓝 1)

def θ : ℝ := log 2 - log (1 + dStar)
def model (p : ℕ → ℕ) (r : ℕ) := D p (2 ^ (r - 1)) r
def phase (p m : ℕ → ℕ) (r : ℕ) := (m r : ℝ) - center (model p r) (m r)
def excess (j : ℤ) (b : ℝ) := exp (-θ * ((j : ℝ) + b))

variable {p m : ℕ → ℕ}

theorem theta_pos : 0 < θ := by
  have hu : dStar < 29382 / 100000 := (Classical.choose_spec SignTransition.root).2.2.2.2.1
  have hd := dStar_pos
  exact sub_pos.mpr (log_lt_log (by positivity) (by linarith))

theorem product_limit (hp : StrictMono p) (hp' : ∀ i, 0 < p i) (hs : PrimeScale p) :
    ProductLimit p := by
  intro d hd
  have hlog := SignFiberLogAverage.mean_abs p hp' hs
  have herr := hlog.add (SignFiberComparison.correction_tendsto hp)
  rw [zero_add] at herr
  let main (n : ℕ) := (∑ i ∈ range n, log (1 + d * (n:ℝ) / ((i:ℝ) + 1))) / (n:ℝ)
  have h : Tendsto (fun n : ℕ =>
      log (P p (d * ((n : ℝ) * log n)) n) / (n : ℝ) - main n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [Real.norm_eq_abs, ← mul_assoc d, ← div_eq_inv_mul]
    exact SignFiberComparison.comparison hp' hn hd
  have he := h.add (SignFiberEntropy.limit hd)
  rw [zero_add] at he
  exact he.congr' (Eventually.of_forall fun _ => sub_add_cancel _ _)

def AtCenter (p m : ℕ → ℕ) : Prop :=
  ∀ᶠ r in atTop, IsCrossing (model p r) (m r)

theorem first_location (hp : StrictMono p) (hp' : ∀ i, 0 < p i) (hs : PrimeScale p)
    (hc : AtCenter p m) :
    Tendsto (fun r : ℕ => (2:ℝ)^(r-1) / ((m r : ℝ) * log (m r))) atTop (𝓝 dStar) :=
  location hp (product_limit hp hp' hs) (hc.mono fun _ h => Or.inr h)

theorem local_slope (hp : StrictMono p) (hp' : ∀ i, 0 < p i) (hs : PrimeScale p)
    (hc : AtCenter p m) (j : ℤ) :
    Tendsto (fun r => step (model p r) (m r) j) atTop (𝓝 (-θ)) := by
  have hm : Tendsto m atTop atTop :=
    crossing_atTop hp (hc.mono fun _ h => Or.inr h)
  exact slope (r := id) tendsto_id hm dStar_pos.le j (SignFiberShift.shift_prime hs hm j)
    (SignFiberShift.shift_ratio hs hm (first_location hp hp' hs hc) j)

/-- Only the rounding phase needs a subsequence. No distribution of phases
is assumed or asserted. The score on the left is the actual prime product. -/
theorem rounded (hp : StrictMono p) (hp' : ∀ i, 0 < p i) (hs : PrimeScale p)
    (hc : AtCenter p m) {R : ℕ → ℕ} (hr : Tendsto R atTop atTop)
    {b : ℝ} (hb : Tendsto (fun n => phase p m (R n)) atTop (𝓝 b)) (j : ℤ) :
    0 ≤ b ∧ b ≤ 1 ∧
    Tendsto (fun n => model p (R n) (shift (m (R n)) j)) atTop (𝓝 (excess j b)) := by
  have hcr : ∀ᶠ n in atTop, IsCrossing (model p (R n)) (m (R n)) := hr.eventually hc
  have h := phase_limit_mem hcr hb
  refine ⟨h.1, h.2, model_limit hcr (fun i => (local_slope hp hp' hs hc i).comp hr) hb j ?_⟩
  filter_upwards [hr.eventually (eventually_ge_atTop 4)] with n hn
  exact D_pos p hn _

/-- In the two extremal lists we can use the finite local probabilities
on primitive residue pairs, also at the shifted sample size. -/
theorem prime_grid {a : ℕ} (hs : PrimeScale (SignFiberPrime.q a))
    (hc : AtCenter (SignFiberPrime.q a) m) {R : ℕ → ℕ} (hr : Tendsto R atTop atTop)
    {b : ℝ} (hb : Tendsto (fun n => phase (SignFiberPrime.q a) m (R n)) atTop (𝓝 b))
    (j : ℤ) :
    Tendsto (fun n => C (R n) * SignFiberFormula.score univ
        (SignFiberGrid.probability (SignFiberPrime.orders a (shift (m (R n)) j))) (R n))
      atTop (𝓝 (excess j b)) := by
  have hp := SignFiberPrime.q_strictMono a
  have hm : Tendsto m atTop atTop := crossing_atTop hp (hc.mono fun _ h => Or.inr h)
  have hi := (SignFiberShift.index_atTop hm j).comp hr
  refine (rounded hp (fun i => (SignFiberPrime.q_prime a i).pos) hs hc hr hb j).2.2.congr' ?_
  filter_upwards [hi.eventually (eventually_gt_atTop 0)] with n hn
  have hn' : 0 < shift (m (R n)) j := hn
  rw [SignFiberPrime.score_eq_T a _ hn']
  rfl

end
end GrossCrossings.Directional.SignFiberWindow
