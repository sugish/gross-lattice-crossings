import GrossCrossings.Directional.SignFiberVerticalPartial

/-!
# Uniform decay of the retained vertical error

The moduli need not be prime. Pairwise coprimality and nontriviality
force distinct orders, so the product is at least k!. A single term of
the exponential series gives an explicit threshold for any decay rate.
When k ≥ δ m, every rate 0 ≤ b < δ/2 on the m log m scale follows uniformly
over all arc and section parameters.
-/

namespace GrossCrossings.Directional.SignFiberVerticalDecay

open Finset Real Filter SignFiberVerticalPartial
noncomputable section
variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- Distinct integers strictly larger than d dominate the first k choices
d+1 through d+k. The estimate applies to arbitrary subsets. -/
theorem shifted_factorial_le (N : ι → ℕ) (d : ℕ) (hN : ∀ i, d < N i)
    (hinj : Function.Injective N) (s : Finset ι) :
    (d + s.card).factorial ≤ d.factorial * ∏ i ∈ s, N i := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | hs
    · simp [he]
    obtain ⟨j, hj, hmax⟩ := s.exists_max_image N hs
    have hsub : s.image N ⊆ Icc (d+1) (N j) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact mem_Icc.mpr ⟨hN i, hmax i hi⟩
    have hcard := card_le_card hsub
    rw [card_image_of_injective _ hinj, Nat.card_Icc] at hcard
    have hj' := hN j
    have hk : d + s.card ≤ N j := by omega
    have heq : d + s.card = (d + (s.erase j).card) + 1 := by
      rw [card_erase_of_mem hj]
      have := hs.card_pos
      omega
    rw [heq, Nat.factorial_succ, ← prod_erase_mul s N hj, ← mul_assoc, mul_comm _ (N j)]
    exact Nat.mul_le_mul (heq ▸ hk) (ih _ (erase_ssubset hj))

omit [Fintype ι] in
theorem distinct_orders (N : ι → ℕ) (hN : ∀ i, 1 < N i)
    (hc : Pairwise (fun i j => (N i).Coprime (N j))) :
    Function.Injective N := by
  intro i j h
  by_contra hij
  have hcop : (N i).Coprime (N j) := hc hij
  rw [← h, Nat.coprime_self] at hcop
  exact (hN i).ne hcop.symm

/-- Pairwise coprime nontrivial orders give factorial growth. -/
theorem factorial_le_product (N : ι → ℕ) (hN : ∀ i, 1 < N i)
    (hc : Pairwise (fun i j => (N i).Coprime (N j))) :
    (Fintype.card ι).factorial ≤ ∏ i, N i := by
  simpa using shifted_factorial_le N 0 (fun i => Nat.zero_lt_of_lt (hN i))
    (distinct_orders N hN hc) univ

/-- A single exponential-series term gives an explicit threshold for any
fixed exponential base. -/
theorem pow_le_factorial {k : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hk : x * exp 1 ≤ (k : ℝ)) :
    x ^ k ≤ (k.factorial : ℝ) := by
  have hpos : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have he := (div_le_iff₀ hpos).mp (Real.pow_div_factorial_le_exp k (by positivity) k)
  have h := (pow_le_pow_left₀ (by positivity) hk k).trans he
  rw [mul_pow, ← Real.exp_nat_mul, mul_one, mul_comm (exp _)] at h
  exact (mul_le_mul_iff_left₀ (exp_pos _)).mp h

/-- Sufficient threshold at rate a per remaining coordinate. -/
def threshold (a : ℝ) : ℝ := (12 * exp a) ^ 2 * exp 1

/-- A numerical inequality that does not refer to a particular grid. -/
theorem error_exp {k P : ℕ} {a : ℝ} (hP : k.factorial ≤ P)
    (hk : threshold a ≤ (k : ℝ)) :
    4 * 3 ^ k / √(P : ℝ) ≤ exp (-a * (k : ℝ)) := by
  have ht : 0 < threshold a := by unfold threshold; positivity
  have hpos : 0 < k := Nat.cast_pos.mp (ht.trans_le hk)
  have hp : 0 < (P : ℝ) := Nat.cast_pos.mpr ((Nat.factorial_pos k).trans_le hP)
  have hp' : ((12 * exp a) ^ 2) ^ k ≤ (P : ℝ) :=
    (pow_le_factorial (by positivity) hk).trans (Nat.cast_le.mpr hP)
  rw [pow_right_comm] at hp'
  have he := (Real.le_sqrt (by positivity) hp.le).mpr hp'
  rw [mul_pow, ← Real.exp_nat_mul] at he
  have hmul : (4 : ℝ) * 3 ^ k ≤ 12 ^ k := by
    rw [show (12 : ℝ) = 4 * 3 by norm_num, mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hpos.ne') (by positivity)
  rw [neg_mul, mul_comm a, exp_neg, ← one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact (mul_le_mul_of_nonneg_right hmul (exp_pos _).le).trans he

/-- Comparing the number of remaining coordinates to the original size.
The rate c can also vary with m, provided the displayed threshold holds. -/
theorem error_dense {k m P : ℕ} {δ c : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c)
    (hm : threshold (c / δ) ≤ δ * (m : ℝ)) (hk : δ * (m : ℝ) ≤ (k : ℝ))
    (hP : k.factorial ≤ P) :
    4 * 3 ^ k / √(P : ℝ) ≤ exp (-c * (m : ℝ)) := by
  refine (error_exp hP (hm.trans hk)).trans (exp_le_exp.mpr ?_)
  rw [neg_mul, neg_mul, neg_le_neg_iff]
  calc
    _ = c / δ * (δ * (m : ℝ)) := by rw [← mul_assoc, div_mul_cancel₀ _ hδ.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hk (by positivity)

/-- For any fixed positive density, every fixed exponential rate works
eventually, uniformly in all products and all larger numbers of coordinates. -/
theorem error_eventually_exp {δ c : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c) :
    ∀ᶠ m : ℕ in atTop, ∀ k P : ℕ, δ * (m : ℝ) ≤ (k : ℝ) → k.factorial ≤ P →
      4 * 3 ^ k / √(P : ℝ) ≤ exp (-c * (m : ℝ)) := by
  have h := tendsto_natCast_atTop_atTop.const_mul_atTop hδ
  filter_upwards [h.eventually (eventually_ge_atTop (threshold (c / δ)))] with m hm
  exact fun _ _ hk hP => error_dense hδ hc hm hk hP

private theorem threshold_eq (a : ℝ) :
    threshold a = threshold 0 * exp (2 * a) := by
  simp only [threshold, exp_zero, mul_one, two_mul, exp_add]
  ring

/-- Every coefficient strictly below half the retained density works
on the stronger m log m decay scale. -/
theorem error_eventually_log {δ b : ℝ} (hb : 0 ≤ b) (hb' : 2 * b < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ k P : ℕ, δ * (m : ℝ) ≤ (k : ℝ) → k.factorial ≤ P →
      4 * 3 ^ k / √(P : ℝ) ≤ exp (-b * (m : ℝ) * log m) := by
  have hd : 0 < δ := by linarith
  have ht : 0 < threshold 0 := by unfold threshold; positivity
  have hpos : 0 < 1 - 2 * (b / δ) := by
    rw [sub_pos, ← mul_div_assoc, div_lt_iff₀ hd, one_mul]
    exact hb'
  have h := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hpos
  filter_upwards [h.eventually (eventually_ge_atTop (log (threshold 0) - log δ)),
    eventually_ge_atTop 1] with m hm hm1
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm0 := zero_lt_one.trans_le hm'
  change log (threshold 0) - log δ ≤ (1 - 2 * (b / δ)) * log m at hm
  have hbound : threshold (b * log m / δ) ≤ δ * m := by
    rw [threshold_eq, ← Real.log_le_log_iff (by positivity) (by positivity),
      log_mul ht.ne' (exp_pos _).ne', log_exp, log_mul hd.ne' hm0.ne']
    rw [mul_div_right_comm b]
    linarith
  intro k P hk hP
  rw [show -b * (m : ℝ) * log m = -(b * log m) * m by ring]
  exact error_dense hd (mul_nonneg hb (Real.log_nonneg hm')) hbound hk hP

open MeasureTheory SignFiberArc

universe u

/-- An arc and a section estimate simultaneous in the dimension, orders,
signs, translation, arc height, width parameter and moment order. -/
def UniformBound (m : ℕ) (δ ε : ℝ) : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (N : I → ℕ),
    δ * m ≤ (Fintype.card I : ℝ) → (∀ i, 3 ≤ N i) →
    Pairwise (fun i j => (N i).Coprime (N j)) →
    ∀ (σ : I → Bool) (t : AddCircle (1 : ℝ)) (h : ℝ), h ≤ 1 / 2 →
      ArcBound (sample N) (fun x => ‖total N σ t x‖) h ε ∧
      (0 < h → ∀ (z : ℝ) (r : ℕ), 0 < z → 0 < r →
        |(∫ x, profile z r (‖total N σ t x‖ / h) ∂sample N) -
          h * ∫ y in (-1 : ℝ)..1, profile z r y| ≤ ε)

theorem uniform_of_error {m : ℕ} {δ ε : ℝ}
    (he : ∀ k P : ℕ, δ * (m : ℝ) ≤ (k : ℝ) → k.factorial ≤ P →
      4 * 3 ^ k / √(P : ℝ) ≤ ε) : UniformBound.{u} m δ ε := by
  intro I instI instDec N hk hN hc σ t h hh
  have hfac := factorial_le_product N (fun i => lt_of_lt_of_le (by decide) (hN i)) hc
  have hbound := he _ _ hk hfac
  constructor
  · exact fun a ha => (sample_arcBound N hN hc σ t hh a ha).trans hbound
  · intro hh' z r hz hr
    exact (sample_profile N hN hc σ t hh' hh hz hr).trans hbound

/-- At positive density the arc and section estimates are smaller than
any prescribed exponential, uniformly over all choices of data. -/
theorem sample_eventually_exp {δ c : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c) :
    ∀ᶠ m : ℕ in atTop, UniformBound.{u} m δ (exp (-c * (m : ℝ))) :=
  (error_eventually_exp hδ hc).mono fun _ he => uniform_of_error he

/-- The same two uniform estimates on the m log m scale. -/
theorem sample_eventually_log {δ b : ℝ} (hb : 0 ≤ b) (hb' : 2 * b < δ) :
    ∀ᶠ m : ℕ in atTop, UniformBound.{u} m δ (exp (-b * (m : ℝ) * log m)) :=
  (error_eventually_log hb hb').mono fun _ he => uniform_of_error he

open scoped Topology

/-- Along any growing family of grids, even an exponentially rescaled
error tends to zero. The family need not be parametrized by its size. -/
theorem error_ratio {α : Type*} {l : Filter α} {m k P : α → ℕ} {δ : ℝ}
    (hδ : 0 < δ) (c : ℝ) (hm : Tendsto m l atTop)
    (hk : ∀ᶠ n in l, δ * (m n : ℝ) ≤ (k n : ℝ))
    (hP : ∀ᶠ n in l, (k n).factorial ≤ P n) :
    Tendsto (fun n => (4 * 3 ^ k n / √(P n : ℝ)) / exp (-c * (m n : ℝ))) l (𝓝 0) := by
  have hc : 0 ≤ |c| + 1 := by positivity
  have hlim := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.comp hm)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun n => by positivity
  · filter_upwards [hm.eventually (error_eventually_exp hδ hc), hk, hP] with n hn hn' hp
    refine (div_le_div_of_nonneg_right (hn _ _ hn' hp) (exp_pos _).le).trans ?_
    change _ ≤ exp (-(m n : ℝ))
    rw [← exp_sub, exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_right (le_abs_self c) (Nat.cast_nonneg (α := ℝ) (m n))]

end
end GrossCrossings.Directional.SignFiberVerticalDecay
