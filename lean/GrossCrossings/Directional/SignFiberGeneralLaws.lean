import GrossCrossings.Directional.SignFiberGeneralProgression
import GrossCrossings.Directional.SignFiberOffsets
import GrossCrossings.Directional.SignFiberWindowLaw

/-!
# Both laws at moving integer offsets from the interpolated centers

The position is measured directly on the real sample-size axis. There
is no separate assumption about the rounding phase. The moment errors
for the measured experiment are still required.
-/

namespace GrossCrossings.Directional.SignFiberGeneral

open Filter Topology Real SignFiberCenter SignFiberCrossing SignFiberLocation
  SignFiberRounding SignFiberWindow SignFiberClipped SignFiberEdgeRatio
  MeasureTheory SignFiberWindowLaw SignFiberWeak SignFiberShape
noncomputable section

variable {p m n R k : ℕ → ℕ} {c a d t : ℝ} {A : ℕ → ℝ}

/-- Any convergent real offset suffices, including when the nearest integer
to the interpolated center changes side infinitely often. -/
theorem Scale.offset (h : Scale p c) (ha : Power A a) (hm : Cross p A m)
    (hr : Tendsto R atTop atTop)
    (hd : Tendsto (fun i => (k i:ℝ) - μ p A m (R i)) atTop (𝓝 d)) :
    Tendsto (fun i => U p A (R i) (k i)) atTop (𝓝 (exp (-θ*d))) := by
  have hc : ∀ᶠ i in atTop, IsCrossing (U p A (R i)) (m (R i)) := hr.eventually hm
  have hp : ∀ᶠ i in atTop, ∀ j, 0 < U p A (R i) j := by
    filter_upwards [hr.eventually ha.pos, hr.eventually_gt_atTop 1] with i hi hi'
    exact fun j => mul_pos hi (score_pos p (one_lt_pow₀ (by norm_num) (by omega)) j)
  have he : Tendsto (fun i => U p A (R i) (k i) / U p A (R i) (k i)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hp] with i hi
    exact (div_self (hi _).ne').symm
  have ht := SignFiberOffsets.bounded_error (E := fun i => U p A (R i) (k i))
    (k := k) hc (fun j => (h.steps ha hm j).comp hr)
    (hd.abs.eventually (gt_mem_nhds (lt_add_one _)) |>.mono fun _ hi => hi.le) hp he
  have hu := ht.add (continuous_exp.tendsto _ |>.comp (hd.const_mul (-θ)))
  rw [zero_add] at hu
  exact hu.congr' (Eventually.of_forall fun _ => sub_add_cancel _ _)

/-- First transition. The full weak law uses the moment estimates at all
fixed nonnegative cutoffs. -/
theorem Scale.first_law (h : Scale p c) (hm : Cross p full m)
    (hr : Tendsto R atTop atTop)
    (hd : Tendsto (fun i => (k i:ℝ) - μ p full m (R i)) atTop (𝓝 d))
    {ν : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
    (hs : ∀ i, ∀ᵐ x ∂ν i, 0 ≤ x)
    (ht : MomentInput ν R (fun i => T p (2^(R i-1)) (k i)))
    {B H ε : ℕ → ℝ} (he : Estimates 2 R (fun i => T p (2^(R i-1)) (k i)) B H ε) :
    Tendsto H atTop (𝓝 (1 + exp (-θ*d))) ∧
      WeakLaw ν (exp (-θ*d) / (1 + exp (-θ*d))) := by
  refine of_excess hs ht he (exp_pos _).le ?_
  simpa only [full_eq, model, D] using h.offset full_power hm hr hd

variable {H q : ℕ → ℝ} {B : ℕ → ℝ → ℝ}

/-- Second transition at the exact center, with the three absolute errors
required in the outer region. -/
theorem Scale.second_law (h : Scale p c) (hn : Cross p edge n)
    (hr : Tendsto R atTop atTop)
    (hd : Tendsto (fun i => (k i:ℝ) - μ p edge n (R i)) atTop (𝓝 d))
    (ht : 0 ≤ t) (hq : ∀ᶠ i in atTop, q i = Q p (R i) (k i))
    (hH : Tendsto (fun i => H i - (1 + q i * ((R i : ℝ) / (R i - 3 : ℝ)))) atTop (𝓝 0))
    (h₂ : Tendsto (fun i => B i 2 - q i * K (R i) 2) atTop (𝓝 0))
    (ha : Tendsto (fun i => B i (cut (R i) t) - q i * K (R i) (cut (R i) t)) atTop (𝓝 0)) :
    Tendsto (fun i => H i - B i 2) atTop (𝓝 (1 + exp (-θ*d))) ∧
    Tendsto (fun i => (B i (cut (R i) t) - B i 2) / (H i - B i 2)) atTop
      (𝓝 (exp (-θ*d) * (1 - exp (-t)) / (1 + exp (-θ*d)))) := by
  refine SignFiberOuter.finite_limit hr ht hH h₂ ha (exp_pos _).le
    ((h.offset edge_power hn hr hd).congr' ?_)
  filter_upwards [hq] with i hi
  rw [edge_eq, hi]

/-- The reference location uses only the *first* center. The local score
expansion and its rate are consequences of the entry hypothesis. -/
theorem Rate.second_window (h : Rate p c) (hm : Cross p full m)
    (hr : Tendsto R atTop atTop)
    (hd : Tendsto (fun i => (k i:ℝ) - (μ p full m (R i) - reference (R i) / θ))
      atTop (𝓝 d))
    (ht : 0 ≤ t) (hq : ∀ᶠ i in atTop, q i = Q p (R i) (k i))
    (hH : Tendsto (fun i => H i - (1 + q i * ((R i : ℝ) / (R i - 3 : ℝ)))) atTop (𝓝 0))
    (h₂ : Tendsto (fun i => B i 2 - q i * K (R i) 2) atTop (𝓝 0))
    (ha : Tendsto (fun i => B i (cut (R i) t) - q i * K (R i) (cut (R i) t)) atTop (𝓝 0)) :
    Tendsto (fun i => H i - B i 2) atTop (𝓝 (1 + exp (-θ*d))) ∧
    Tendsto (fun i => (B i (cut (R i) t) - B i 2) / (H i - B i 2)) atTop
      (𝓝 (exp (-θ*d) * (1 - exp (-t)) / (1 + exp (-θ*d)))) := by
  obtain ⟨n,hn⟩ := edge_power.exists_cross h.mono
  refine h.toScale.second_law hn hr ?_ ht hq hH h₂ ha
  have hu := hd.add ((h.precision hm hn).comp hr)
  rw [add_zero] at hu
  exact hu.congr' (Eventually.of_forall fun _ => by simp only [Function.comp_apply]; ring)

end
end GrossCrossings.Directional.SignFiberGeneral
