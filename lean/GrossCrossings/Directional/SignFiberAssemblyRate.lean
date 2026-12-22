import GrossCrossings.Directional.SignFiberAssembly
import GrossCrossings.Directional.SignFiberTailProducts

/-!
# Exponential losses in the assembly of the two fiber moments

The prime-product input at multiplier one controls the score. The same
input at two other multipliers controls the endpoints. The powers of
Z = exp(ε m) in the local estimates are charged separately against the
savings for horizontal concentration and the two tails.
-/

namespace GrossCrossings.Directional.SignFiberAssemblyRate

open Filter Topology Real Finset SignFiberFormula SignFiberClipped
  SignFiberAssembly SignFiberShape SignFiberTails
noncomputable section

variable {ι : Type*} {I : ℕ → Finset ι} {p : ι → ℝ}
  {α : ℕ → ι → ℝ} {r D : ℕ → ℕ} {a d δ c v : ℝ}

/-- A factor of two is retained because M = 2^(m-1). -/
theorem score_subexp (hroot : SignTransition.f d = log 2)
    (hm : Tendsto (fun n => (I n).card) atTop atTop)
    (hp : ∀ i, 0 < p i)
    (hα : ∀ᶠ n in atTop, ∀ i ∈ I n, 0 ≤ α n i ∧ α n i ≤ 1 / (p i + 1))
    (hu : PrimeUpper I p (fun n => w (r n)) d) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n in atTop, score (I n) (α n) (r n) ≤ 2 * exp (η * (I n).card) := by
  have hlog := hu 1 zero_lt_one (log 2 + η) (by rw [one_mul, hroot]; exact lt_add_of_pos_right _ hη)
  filter_upwards [hα, hlog, hm.eventually (eventually_ge_atTop 1)] with n ha hl hn
  have hw : 1 ≤ w (r n) := one_le_pow₀ (by norm_num)
  have hw' := zero_lt_one.trans_le hw
  have hm' : (0 : ℝ) < (I n).card := by exact_mod_cast (show 0 < (I n).card from hn)
  have hprod : 0 < ∏ i ∈ I n, (1 + 1 * w (r n) / p i) :=
    prod_pos fun i _ => add_pos zero_lt_one (div_pos (mul_pos zero_lt_one hw') (hp i))
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ ((I n).card - 1))).2
  refine le_trans ?_ (le_trans ((log_le_iff_le_exp hprod).mp ((div_le_iff₀ hm').mp hl)) ?_)
  · refine prod_le_prod (fun i hi => add_nonneg zero_le_one
      (mul_nonneg (sub_nonneg.mpr hw) (ha i hi).1)) ?_
    intro i hi
    have ha' := (ha i hi).2.trans (div_le_div_of_nonneg_left zero_le_one (hp i)
      (le_add_of_nonneg_right zero_le_one))
    rw [one_mul, ← mul_one_div]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg (sub_le_self _ zero_le_one) ha'
      (sub_nonneg.mpr hw) (div_nonneg zero_le_one (hp i).le))
  · rw [add_mul, exp_add, mul_comm (log 2), exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
    have hpow : (2 : ℝ) ^ (I n).card = 2 * 2 ^ ((I n).card - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    exact le_of_eq (by rw [hpow]; ring)

/-- The endpoint products, with the extra factor M only at the sparse end. -/
structure Weights (I : ℕ → Finset ι) (α : ℕ → ι → ℝ) (r : ℕ → ℕ)
    (δ c v : ℝ) : Prop where
  δ_pos : 0 < δ
  c_pos : 0 < c
  v_pos : 0 < v
  v_le : v ≤ 1
  probabilities : ∀ᶠ n in atTop, ∀ i ∈ I n, 0 ≤ α n i ∧ α n i ≤ 1
  subexp : ∀ η : ℝ, 0 < η →
    ∀ᶠ n in atTop, score (I n) (α n) (r n) ≤ 2 * exp (η * (I n).card)
  products : ∀ᶠ n in atTop, ∀ k : ℕ, (k : ℝ) < δ * (I n).card →
    leftBound (I n) (α n) (r n) k v ≤ M (I n) * exp (-c * (I n).card) ∧
    rightBound (I n) (α n) (r n) k v ≤ exp (-c * (I n).card)

/-- The same prime upper bounds give both endpoint products and the score
allowance. The tilt, cutoff fraction and rate are chosen together. -/
theorem prime_weights (hd : 0 < d) (hroot : SignTransition.f d = log 2)
    (hm : Tendsto (fun n => (I n).card) atTop atTop)
    (hp : ∀ i, 0 < p i)
    (hα : ∀ᶠ n in atTop, ∀ i ∈ I n, 0 ≤ α n i ∧ α n i ≤ 1 / (p i + 1))
    (hu : PrimeUpper I p (fun n => w (r n)) d) :
    ∃ δ c v, Weights I α r δ c v := by
  have hw : ∀ᶠ n in atTop, 0 ≤ w (r n) :=
    Eventually.of_forall fun n => by unfold w; positivity
  obtain ⟨δ, c, v, hδ, hc, hv, hv', ht⟩ :=
    SignFiberTailProducts.two_products hd hroot hm hp hw hu
  refine ⟨δ, c, v, hδ, hc, hv, hv', ?_, score_subexp hroot hm hp hα hu, ?_⟩
  · filter_upwards [hα] with n ha
    intro i hi
    exact ⟨(ha i hi).1, (ha i hi).2.trans (div_le_self zero_le_one
      (le_add_of_nonneg_left (hp i).le))⟩
  · filter_upwards [hα, ht] with n ha ht'
    exact ht' (α n) ha

/-- At an integral boundary the index on that boundary belongs to the middle. -/
theorem cutoff_iff {x : ℝ} (hx : 0 < x) (k : ℕ) :
    k ≤ ⌈x⌉₊ - 1 ↔ (k : ℝ) < x := by
  have := Nat.ceil_pos.mpr hx
  rw [← Nat.lt_ceil]
  omega

/-- The gains for the ordinary region, the residual, and horizontal
concentration can be different. The parameter c comes from the prime tails. -/
structure Rates (c : ℝ) where
  C : ℝ
  ε : ℝ
  c₂ : ℝ
  ordinary : ℝ
  residual : ℝ
  C_nonneg : 0 ≤ C
  ε_nonneg : 0 ≤ ε
  middle_gain : 3 * ε < c₂
  tail_gain : 3 * ε < c
  ordinary_pos : 0 < ordinary
  residual_pos : 0 < residual

/-- Bounds on the coefficients of a single conditional estimate.
The two endpoints use respectively the volume factors Z³ and Z². -/
structure Costs (R : Rates c) (m base : ℝ) (X : Data ι) : Prop where
  ordinary : |X.ordinary - base| ≤ R.C * exp (-R.ordinary * m)
  residual : |X.residual| ≤ R.C * exp (-R.residual * m)
  middle : X.central ≤ R.C * exp ((3 * R.ε - R.c₂) * m)
  few : X.few ≤ R.C * exp (3 * R.ε * m)
  many : X.many ≤ R.C * exp (2 * R.ε * m)

/-- Explicit bound after inserting a score allowance of exp(η m). -/
def envelope (R : Rates c) (η m : ℝ) : ℝ :=
  R.C * exp (-R.ordinary * m) +
  (R.C * 2 * exp ((3 * R.ε - R.c₂ + η) * m) +
    (R.C + 4 * A) * exp ((3 * R.ε - c) * m) +
    (R.C + 4 * A) * exp ((2 * R.ε - c) * m)) +
  R.C * exp (-R.residual * m)

private theorem product_cost {x y B E u t m : ℝ} (hx : 0 ≤ x)
    (hx' : x ≤ B * exp (u * m)) (hy' : y ≤ E * exp (t * m)) (hE : 0 ≤ E) :
    x * y ≤ B * E * exp ((u + t) * m) := by
  refine (mul_le_mul_of_nonneg hx' hy' hx (mul_nonneg hE (exp_pos _).le)).trans_eq ?_
  rw [add_mul, exp_add]
  ring

private theorem endpoint_cost {x y g C u m : ℝ} (hx : 0 ≤ x) (hg : 0 ≤ g) (hg' : g ≤ 4 * A)
    (hu : 0 ≤ u) (hm : 0 ≤ m) (hx' : x ≤ C * exp (u * m)) (hy : y ≤ exp (-c * m)) :
    (x + g) * y ≤ (C + 4 * A) * exp ((u - c) * m) := by
  have h : x + g ≤ (C + 4 * A) * exp (u * m) := by
    rw [add_mul]
    exact add_le_add hx' (hg'.trans (le_mul_of_one_le_right (by have := A_pos; positivity)
      (one_le_exp (mul_nonneg hu hm))))
  have hy' : y ≤ 1 * exp (-c * m) := by simpa only [one_mul]
  simpa only [mul_one, sub_eq_add_neg] using
    product_cost (add_nonneg hx hg) h hy' zero_le_one

/-- Finite bookkeeping before taking either moment limit. -/
theorem error_le {J : Finset ι} {b : ι → ℝ} {k t : ℕ} {base G η : ℝ}
    {X : Data ι} (R : Rates c) (h : Conditional J t k G X)
    (hX : Costs R J.card base X) (hG : |G| ≤ 4 * A)
    (hs : score J b t ≤ 2 * exp (η * J.card))
    (hl : leftBound J b t k v ≤ M J * exp (-c * J.card))
    (hr : rightBound J b t k v ≤ exp (-c * J.card)) :
    error J b t k v base G X ≤ envelope R η J.card := by
  have hm : 1 ≤ M J := one_le_pow₀ (by norm_num)
  have hm' := zero_lt_one.trans_le hm
  have he := R.ε_nonneg
  refine add_le_add (add_le_add hX.ordinary (add_le_add (add_le_add
    (product_cost h.central_nonneg hX.middle hs (by norm_num)) ?_) ?_)) hX.residual
  · rw [div_mul_eq_mul_div, mul_div_assoc]
    refine endpoint_cost h.few_nonneg (abs_nonneg G) hG (by positivity)
      (by positivity) hX.few ?_
    exact (div_le_iff₀ hm').mpr (hl.trans_eq (mul_comm _ _))
  · exact endpoint_cost h.many_nonneg (div_nonneg (abs_nonneg _) hm'.le)
      ((div_le_self (abs_nonneg G) hm).trans hG) (by positivity) (by positivity) hX.many hr

private theorem decay {m : ℕ → ℝ} (hm : Tendsto m atTop atTop) {u : ℝ}
    (hu : u < 0) (B : ℝ) : Tendsto (fun n => B * exp (u * m n)) atTop (𝓝 0) := by
  simpa only [mul_zero, Function.comp_apply] using
    (tendsto_exp_atBot.comp (hm.const_mul_atTop_of_neg hu)).const_mul B

/-- All five exponents are negative if the score allowance fits into the
remaining gain in the central range. -/
theorem envelope_zero (R : Rates c) {m : ℕ → ℝ} (hm : Tendsto m atTop atTop) {η : ℝ}
    (hη : η < R.c₂ - 3 * R.ε) :
    Tendsto (fun n => envelope R η (m n)) atTop (𝓝 0) := by
  have h₁ := decay hm (neg_neg_of_pos R.ordinary_pos) R.C
  have h₂ := decay hm (by linarith : 3 * R.ε - R.c₂ + η < 0) (R.C * 2)
  have h₃ := decay hm (sub_neg.mpr R.tail_gain) (R.C + 4 * A)
  have h₄ := decay hm (by linarith [R.tail_gain, R.ε_nonneg] : 2 * R.ε - c < 0) (R.C + 4 * A)
  have h₅ := decay hm (neg_neg_of_pos R.residual_pos) R.C
  simpa only [envelope, zero_add] using (h₁.add ((h₂.add h₃).add h₄)).add h₅

/-- Both section coefficients are bounded independently of the cutoff. -/
theorem coefficient_bounds {t : ℕ} (ht : 3 < t) (ha : 0 ≤ a) :
    |A * K t a| ≤ 4 * A ∧ |geometry t| ≤ 4 * A := by
  have ht' : (4 : ℝ) ≤ t := by exact_mod_cast (show 4 ≤ t from ht)
  have hden : 1 ≤ (t : ℝ) - 3 := by linarith
  have hlim := div_le_self (by norm_num : (0 : ℝ) ≤ 3) hden
  obtain ⟨h₁, h₂⟩ := clipped_bounds ht ha
  obtain ⟨h₃, h₄⟩ := F_mem ha
  have hk : 0 ≤ K t a := by linarith
  have hg : geometry t = A * (t / ((t : ℝ) - 3)) := by
    rw [geometry, SignFiberSection.normalized_integral ht, A, div_mul_div_comm]
  rw [hg, mul_comm 4, abs_of_nonneg (mul_nonneg A_pos.le hk),
    abs_of_nonneg (mul_nonneg A_pos.le (div_nonneg (by positivity) (by linarith)))]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) A_pos.le,
    mul_le_mul_of_nonneg_left ((div_le_iff₀ (by linarith)).mpr (by linarith)) A_pos.le⟩

/-- At each size, the local analytic estimates enter separately for the
restricted and total moments. The endpoint inequality is strict. -/
structure Rows (R : Rates c) (J : Finset ι) (t k : ℕ) (δ a : ℝ) (cut full : Data ι) : Prop where
  cutoff : (k : ℝ) < δ * J.card
  restricted : Conditional J t k (A * K t a) cut
  total : Conditional J t k (geometry t) full
  cut_costs : Costs R J.card 0 cut
  full_costs : Costs R J.card 1 full

variable [DecidableEq ι] {cut full : ℕ → Data ι}

/-- The exponential estimates imply the small error required by the
normalization argument, also for scores tending to infinity. -/
theorem pairError_zero (R : Rates c) (H : Weights I α r δ c v)
    (hm : Tendsto (fun n => (I n).card) atTop atTop) (hr : Tendsto r atTop atTop)
    (ha : 0 ≤ a)
    (h : ∀ᶠ n in atTop, Rows R (I n) (r n) (D n) δ a (cut n) (full n)) :
    Tendsto (fun n => pairError (I n) (α n) (r n) (D n) v a (cut n) (full n))
      atTop (𝓝 0) := by
  obtain ⟨η, hη, hη'⟩ := exists_between (sub_pos.mpr R.middle_gain)
  refine squeeze_zero' ?_ ?_
    (envelope_zero R (tendsto_natCast_atTop_atTop.comp hm) hη')
  · filter_upwards [h, H.probabilities] with n hn hp
    exact ((abs_nonneg _).trans
      (SignFiberAssembly.restricted hp H.v_pos H.v_le hn.restricted)).trans (le_max_left _ _)
  · filter_upwards [h, H.products, H.subexp η hη, hr.eventually (eventually_gt_atTop 3)]
      with n hn ht hs hnr
    obtain ⟨hl, hr'⟩ := ht (D n) hn.cutoff
    obtain ⟨hc, hf⟩ := coefficient_bounds hnr ha
    exact max_le (error_le R hn.restricted hn.cut_costs hc hs hl hr')
      (error_le R hn.total hn.full_costs hf hs hl hr')

/-- Direct input to the finite-score and diverging-score shape theorems. -/
theorem estimates_of_rates (R : Rates c) (H : Weights I α r δ c v)
    (hm : Tendsto (fun n => (I n).card) atTop atTop) (hr : Tendsto r atTop atTop)
    (ha : 0 ≤ a)
    (h : ∀ᶠ n in atTop, Rows R (I n) (r n) (D n) δ a (cut n) (full n)) :
    SignFiberShape.Estimates a r (fun n => score (I n) (α n) (r n))
      (fun n => value (I n) (α n) (cut n)) (fun n => value (I n) (α n) (full n))
      (fun n => pairError (I n) (α n) (r n) (D n) v a (cut n) (full n)) := by
  refine SignFiberAssembly.estimates (v := fun _ => v) hr ?_ (pairError_zero R H hm hr ha h)
  filter_upwards [h, H.probabilities] with n hn hp
  exact ⟨hp, H.v_pos, H.v_le, hn.restricted, hn.total⟩

end
end GrossCrossings.Directional.SignFiberAssemblyRate
