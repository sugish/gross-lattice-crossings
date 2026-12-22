import GrossCrossings.Directional.SignFiberRounding
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Moving offsets from the fiber center

The bounded-offset argument uses only a finite selection of fixed
shifts. For offsets escaping to either side we use the interval minimum
property of the product, rather than assuming it decreases everywhere.
The transfer to observed excesses still requires a relative estimate
along the chosen sample sizes.
-/

namespace GrossCrossings.Directional.SignFiberOffsets

open Real Filter Topology SignFiberCrossing SignFiberRounding

variable {U : ℕ → ℕ → ℝ} {m k r p : ℕ → ℕ} {θ : ℝ} {E : ℕ → ℝ}

section Bounded

/-- No convergence of the offset or of the rounding phase is required. -/
theorem bounded_shift_error (hc : ∀ᶠ n in atTop, IsCrossing (U n) (m n))
    (hs : ∀ i : ℤ, Tendsto (fun n => step (U n) (m n) i) atTop (𝓝 (-θ)))
    {j : ℕ → ℤ} {S : Finset ℤ} (hj : ∀ᶠ n in atTop, j n ∈ S)
    (hp : ∀ᶠ n in atTop, ∀ i : ℕ, 0 < U n i)
    (he : Tendsto (fun n => E n / U n (shift (m n) (j n))) atTop (𝓝 1)) :
    Tendsto (fun n => E n -
      exp (-θ * ((j n : ℝ) + ((m n : ℝ) - center (U n) (m n))))) atTop (𝓝 0) := by
  let V (i : ℤ) (n : ℕ) := U n (shift (m n) i)
  let F (i : ℤ) (n : ℕ) := E n / V (j n) n * V i n
  let err (i : ℤ) (n : ℕ) :=
    F i n - exp (-θ * ((i : ℝ) + ((m n : ℝ) - center (U n) (m n))))
  have h (i : ℤ) : Tendsto (err i) atTop (𝓝 0) := by
    have hi : ∀ᶠ n in atTop, 0 < V i n := hp.mono fun n hn => hn _
    refine excess_error (E := F i) hc hs i hi (he.congr' ?_)
    filter_upwards [hi] with n hn
    exact (mul_div_cancel_right₀ (E n / V (j n) n) hn.ne').symm
  refine tendsto_iff_forall_eventually_mem.mpr fun B hB => ?_
  have hall : ∀ᶠ n in atTop, ∀ i ∈ S, err i n ∈ B :=
    (S.eventually_all).mpr fun i _ => (h i).eventually hB
  filter_upwards [hall, hj, hp] with n hn hnj hnp
  have hF : F (j n) n = E n := div_mul_cancel₀ _ (hnp _).ne'
  have ht := hn (j n) hnj
  unfold err at ht
  rwa [hF] at ht

/-- The real-center version of the bounded window. -/
theorem bounded_error (hc : ∀ᶠ n in atTop, IsCrossing (U n) (m n))
    (hs : ∀ i : ℤ, Tendsto (fun n => step (U n) (m n) i) atTop (𝓝 (-θ)))
    {B : ℝ} (hk : ∀ᶠ n in atTop, |(k n : ℝ) - center (U n) (m n)| ≤ B)
    (hp : ∀ᶠ n in atTop, ∀ i : ℕ, 0 < U n i)
    (he : Tendsto (fun n => E n / U n (k n)) atTop (𝓝 1)) :
    Tendsto (fun n => E n - exp (-θ * ((k n : ℝ) - center (U n) (m n))))
      atTop (𝓝 0) := by
  let j (n : ℕ) : ℤ := (k n : ℤ) - m n
  have hjk (n : ℕ) : shift (m n) (j n) = k n := by unfold shift j; omega
  obtain ⟨K,hK⟩ := exists_nat_gt (B+1)
  have hj : ∀ᶠ n in atTop, j n ∈ Finset.Icc (-(K:ℤ)) (K:ℤ) := by
    filter_upwards [hc, hk] with n hn hkn
    obtain ⟨ha,hb⟩ := abs_le.mp hkn
    obtain ⟨hl,hu⟩ := center_mem hn
    rw [Finset.mem_Icc, ← Int.cast_le (R := ℝ), ← Int.cast_le (R := ℝ)]
    unfold j
    push_cast
    constructor <;> linarith
  have hr : Tendsto (fun n => E n / U n (shift (m n) (j n))) atTop (𝓝 1) := by
    simpa only [hjk] using he
  refine (bounded_shift_error hc hs hj hp hr).congr' ?_
  filter_upwards [] with n
  unfold j
  push_cast
  ring_nf

end Bounded

/-- Every value on a closed interval is at least the smaller endpoint.
In particular this remains valid when the interval contains the peak. -/
def EndpointMin (V : ℕ → ℝ) : Prop :=
  ∀ s i t : ℕ, s ≤ i → i ≤ t → min (V s) (V t) ≤ V i

theorem product_min (hp : StrictMono p) {w a : ℝ} (hw : 1 < w) (ha : 0 < a) :
    EndpointMin (fun i => a * SignFiberCenter.score p w i) := by
  intro s i t hsi hit
  rcases le_total (SignFiberCenter.factor p w i) 1 with h | h
  · have hh := (SignFiberCrossing.ratio_bounds hp hw ha i (t-i)).2
    rw [Nat.add_sub_of_le hit] at hh
    have hr := hh.trans (pow_le_one₀ (SignFiberCenter.factor_pos p hw _).le h)
    exact (min_le_right _ _).trans
      ((div_le_one (mul_pos ha (SignFiberCenter.score_pos p hw _))).mp hr)
  · have hh := (SignFiberCrossing.ratio_bounds hp hw ha s (i-s)).1
    rw [Nat.add_sub_of_le hsi] at hh
    have hf : 1 ≤ SignFiberCenter.factor p w (i-1) :=
      h.trans ((SignFiberCenter.factor_strictAnti hp hw).antitone (Nat.sub_le i 1))
    have hr := (one_le_pow₀ hf).trans hh
    exact (min_le_left _ _).trans
      ((one_le_div (mul_pos ha (SignFiberCenter.score_pos p hw _))).mp hr)

theorem D_min (hp : StrictMono p) {r : ℕ} (hr : 4 ≤ r) :
    EndpointMin (D p (2^(r-1)) r) := by
  have hc : 0 < C r := (by norm_num : (0:ℝ) < 1/2).trans (half_lt_C hr)
  have he : D p (2^(r-1)) r =
      fun i => 2 * C r * SignFiberCenter.score p (2^(r-1)) i :=
    funext (D_eq p _ r)
  rw [he]
  exact product_min hp (one_lt_pow₀ (by norm_num) (by omega)) (by positivity)


/-- Even at sample size one the excess of the model grows without
bound. This is what is needed if the observation moves past the peak. -/
theorem first_tendsto (p : ℕ → ℕ) (hr : Tendsto r atTop atTop) :
    Tendsto (fun n => D p (2^(r n-1)) (r n) 1) atTop atTop := by
  have hr' : Tendsto (fun n => r n - 1) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [hr.eventually (eventually_ge_atTop (b+1))] with n hn
    exact Nat.le_sub_one_of_lt hn
  have hw : Tendsto (fun n => (2:ℝ)^(r n-1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp hr'
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [hr.eventually (eventually_ge_atTop 4),
    hw.eventually (eventually_ge_atTop (b * (2 * ((p 0 : ℝ) + 1))))] with n hrn hwn
  rw [D_eq, SignFiberCenter.score, Finset.prod_range_one, SignFiberCenter.factor]
  apply le_trans _ (le_mul_of_one_le_left (by positivity) (show 1 ≤ 2*C (r n) by
    linarith [half_lt_C hrn]))
  rw [le_div_iff₀ (by positivity)]
  exact hwn.trans (le_add_of_nonneg_left (by positivity))

section Escaping

/-- No uniform limits for the slopes over expanding intervals are needed.
The left endpoint at one must be controlled separately. -/
theorem model_left (hc : ∀ᶠ n in atTop, IsCrossing (U n) (m n))
    (hs : ∀ i : ℤ, Tendsto (fun n => step (U n) (m n) i) atTop (𝓝 (-θ)))
    (hθ : 0 < θ) (hp : ∀ᶠ n in atTop, ∀ i : ℕ, 0 < U n i)
    (hq : ∀ᶠ n in atTop, EndpointMin (U n))
    (h₁ : Tendsto (fun n => U n 1) atTop atTop)
    (hk : ∀ᶠ n in atTop, 1 ≤ k n)
    (hd : Tendsto (fun n => (k n : ℝ) - center (U n) (m n)) atTop atBot) :
    Tendsto (fun n => U n (k n)) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  let B := max b 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨a, ha⟩ := exists_nat_gt ((log B - log (1/2)) / θ)
  have ha' : log B - log (1/2) < -θ * ((-(a:ℤ) : ℤ) : ℝ) := by
    rw [div_lt_iff₀ hθ] at ha
    push_cast
    linarith
  filter_upwards [hc, hp, hq, h₁.eventually (eventually_ge_atTop b), hk,
      hd.eventually (eventually_le_atBot (-(a:ℝ))),
      (shift_difference hs (-(a:ℤ))).eventually (lt_mem_nhds ha')]
      with n hcn hpn hqn ht hkn hdn hn
  have hi : k n ≤ shift (m n) (-(a:ℤ)) := by
    have hle : k n + a ≤ m n := by
      have hh : (k n : ℝ) + a ≤ m n := by linarith [(center_mem hcn).2]
      exact_mod_cast hh
    unfold shift
    omega
  refine le_trans (le_min ht ?_) (hqn 1 (k n) _ hkn hi)
  refine (le_max_left b 1).trans (le_of_lt ((log_lt_log_iff hB (hpn _)).mp ?_))
  linarith [log_lt_log (by norm_num : (0:ℝ) < 1/2) hcn.lower]

/-- The right tail is bounded by every fixed right-shift value once
the observation has passed that shift. -/
theorem model_right (hc : ∀ᶠ n in atTop, IsCrossing (U n) (m n))
    (hs : ∀ i : ℤ, Tendsto (fun n => step (U n) (m n) i) atTop (𝓝 (-θ)))
    (hθ : 0 < θ) (hp : ∀ᶠ n in atTop, ∀ i : ℕ, 0 < U n i)
    (hq : ∀ᶠ n in atTop, EndpointMin (U n))
    (hd : Tendsto (fun n => (k n : ℝ) - center (U n) (m n)) atTop atTop) :
    Tendsto (fun n => U n (k n)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => hp.mono (fun n hn => hb.trans (hn _)), ?_⟩
  intro b hb
  obtain ⟨a, ha⟩ := exists_nat_gt (-log b / θ)
  have ha' : -θ * ((a:ℤ) : ℝ) < log b := by
    rw [div_lt_iff₀ hθ] at ha
    push_cast
    linarith
  filter_upwards [hc, hp, hq, hd.eventually (eventually_ge_atTop ((a:ℝ)+1)),
      (shift_difference hs (a:ℤ)).eventually (gt_mem_nhds ha')]
      with n hcn hpn hqn hdn hn
  have hi : m n + a ≤ k n := by
    have hh : (m n : ℝ) + a ≤ k n := by linarith [(center_mem hcn).1]
    exact_mod_cast hh
  have hm := hcn.two_le
  have hmk : m n < k n := by
    have hh : (m n : ℝ) < k n := by
      linarith [(center_mem hcn).1, Nat.cast_nonneg (α := ℝ) a]
    exact_mod_cast hh
  have hle : U n (k n) ≤ U n (shift (m n) (a:ℤ)) := by
    have hs₁ := hcn.before (m n-1) (by omega) (by omega)
    have hs₂ := hcn.after (k n) hmk
    have h := hqn (m n-1) (shift (m n) (a:ℤ)) (k n)
      (by unfold shift; omega) (by unfold shift; omega)
    rwa [min_eq_right (hs₂.trans hs₁).le] at h
  exact hle.trans_lt ((log_lt_log_iff (hpn _) hb).mp (by
    linarith [crossing_log_nonpos hcn]))

end Escaping

/-- Here r may itself be a subsequence of moment orders. -/
noncomputable def model (p r : ℕ → ℕ) (n : ℕ) : ℕ → ℝ :=
  D p (2^(r n-1)) (r n)

theorem model_pos (p : ℕ → ℕ) (hr : Tendsto r atTop atTop) :
    ∀ᶠ n in atTop, ∀ i : ℕ, 0 < model p r n i :=
  (hr.eventually (eventually_ge_atTop 4)).mono fun _ h => D_pos p h

theorem model_min (hp : StrictMono p) (hr : Tendsto r atTop atTop) :
    ∀ᶠ n in atTop, EndpointMin (model p r n) :=
  (hr.eventually (eventually_ge_atTop 4)).mono fun _ h => D_min hp h

/-- The product diverges arbitrarily far to the left of its center,
including at sample size one. The conclusion for an observed excess
uses the relative estimate at the observed sizes. -/
theorem left_infinite (hp : StrictMono p) (hr : Tendsto r atTop atTop)
    (hc : ∀ᶠ n in atTop, IsCrossing (model p r n) (m n))
    (hs : ∀ i : ℤ, Tendsto (fun n => step (model p r n) (m n) i) atTop (𝓝 (-θ)))
    (hθ : 0 < θ) (hk : ∀ᶠ n in atTop, 1 ≤ k n)
    (hd : Tendsto (fun n => (k n : ℝ) - center (model p r n) (m n)) atTop atBot)
    (he : Tendsto (fun n => E n / model p r n (k n)) atTop (𝓝 1)) :
    Tendsto E atTop atTop := by
  have ht := model_left hc hs hθ (model_pos p hr) (model_min hp hr) (first_tendsto p hr) hk hd
  refine (he.pos_mul_atTop zero_lt_one ht).congr' ?_
  filter_upwards [model_pos p hr] with n hn
  exact div_mul_cancel₀ _ (hn _).ne'

theorem right_zero (hp : StrictMono p) (hr : Tendsto r atTop atTop)
    (hc : ∀ᶠ n in atTop, IsCrossing (model p r n) (m n))
    (hs : ∀ i : ℤ, Tendsto (fun n => step (model p r n) (m n) i) atTop (𝓝 (-θ)))
    (hθ : 0 < θ)
    (hd : Tendsto (fun n => (k n : ℝ) - center (model p r n) (m n)) atTop atTop)
    (he : Tendsto (fun n => E n / model p r n (k n)) atTop (𝓝 1)) :
    Tendsto E atTop (𝓝 0) := by
  have ht := model_right hc hs hθ (model_pos p hr) (model_min hp hr) hd
  have h := he.mul ht
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [model_pos p hr] with n hn
  exact div_mul_cancel₀ _ (hn _).ne'

end GrossCrossings.Directional.SignFiberOffsets
