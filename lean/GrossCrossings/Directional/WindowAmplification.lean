import GrossCrossings.Directional.WindowMarks

/-!
# Amplification by the product of the smallest odds

Keep the cylinder cancellation from WindowMarks but increase the multiplier
to half the product of the first h odds. In zero-based notation h = d+1.
-/

namespace GrossCrossings.Directional.WindowAmplification

noncomputable section

open Finset Filter Real Topology
open GrossCrossings.Directional.WindowMarks

variable {w : ℕ → ℝ}

def gain (w : ℕ → ℝ) (h : ℕ) : ℝ := base w (range h) / 2

def mass (w : ℕ → ℝ) (d : ℕ) (S : Finset ℕ) : ℝ :=
  base w S + gain w (d+1) * correction d S.card

theorem boost_empty (w : ℕ → ℝ) (d : ℕ) :
    mass w d ∅ = 1 + gain w (d+1) := by
  simp [mass, base, correction]

theorem cylinder_eq (w : ℕ → ℝ) (d : ℕ) {S U : Finset ℕ}
    (hs : Disjoint S U) (hu : d < U.card) :
    ∑ T ∈ U.powerset, mass w d (S ∪ T) = ∑ T ∈ U.powerset, base w (S ∪ T) := by
  simp only [mass, sum_add_distrib, add_eq_left]
  rw [← mul_sum]
  have he : (∑ T ∈ U.powerset, correction d (S ∪ T).card) =
      ∑ T ∈ U.powerset, correction d (S.card + T.card) := by
    refine sum_congr rfl fun T hT => ?_
    rw [card_union_of_disjoint (Disjoint.mono_right (mem_powerset.mp hT) hs)]
  rw [he, cancel U d S.card hu, mul_zero]

theorem total (w : ℕ → ℝ) (d : ℕ) {U : Finset ℕ} (hu : d < U.card) :
    ∑ T ∈ U.powerset, mass w d T = ∏ i ∈ U, (1 + w i) := by
  have he := cylinder_eq w d (S := ∅) (U := U) (by simp) hu
  simp only [empty_union] at he
  rw [he]
  exact (prod_one_add (s := U) (f := w)).symm

variable (hw : ∀ i : ℕ, 2 * ((i:ℝ) + 1) ≤ w i) (hm : Monotone w)

include hw in
theorem base_pos (S : Finset ℕ) : 0 < base w S := by
  exact prod_pos fun i _ => lt_of_lt_of_le (by positivity) (hw i)

include hw in
theorem gain_lower (d : ℕ) :
    2 ^ d * ((d+1).factorial : ℝ) ≤ gain w (d+1) := by
  have h := room hw (range (d+1))
  rw [card_range, pow_succ] at h
  unfold gain base
  linarith

include hw hm in
theorem prefix_le (S : Finset ℕ) : base w (range S.card) ≤ base w S := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have hn : a ∉ S := fun h => (ha a h).false
    have hc : S.card ≤ a :=
      (card_le_card (show S ⊆ range a from fun i hi => mem_range.mpr (ha i hi))).trans_eq
        (card_range a)
    unfold base
    rw [card_insert_of_notMem hn, prod_range_succ, prod_insert hn, mul_comm (w a)]
    exact mul_le_mul ih (hm hc) (le_trans (by positivity) (hw _)) (base_pos hw S).le

include hw in
private theorem prefix_growth {h s : ℕ} (hs : h ≤ s) :
    base w (range h) * 2 ^ (s-h) * (s.factorial : ℝ) ≤
      (h.factorial : ℝ) * base w (range s) := by
  induction s, hs using Nat.le_induction with
  | base => simp [mul_comm]
  | succ s hs ih =>
    have he : base w (range (s+1)) = base w (range s) * w s := prod_range_succ w s
    rw [Nat.succ_sub hs, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, he, ← mul_assoc (h.factorial : ℝ)]
    calc
      _ = (base w (range h) * 2 ^ (s-h) * (s.factorial : ℝ)) *
          (2 * ((s : ℝ) + 1)) := by ring
      _ ≤ _ := mul_le_mul ih (hw s) (by positivity)
        (mul_nonneg (by positivity) (base_pos hw _).le)

include hw hm in
theorem relative (d : ℕ) {S : Finset ℕ} (hs : S.Nonempty) :
    2 ^ (S.card - (d+1) + 1) * |mass w d S - base w S| ≤ base w S := by
  rw [mass, add_sub_cancel_left]
  rcases lt_or_ge S.card (d+1) with hlt | hle
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr hs).ne'
    rw [hk, correction, Nat.choose_eq_zero_of_lt (show k < d by omega)]
    simpa using (base_pos hw S).le
  have hf := factorial_bound S.card d (card_pos.mpr hs)
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (d+1).factorial)] at hf
  have hp := base_pos hw (range (d+1))
  have hq := mul_le_mul_of_nonneg_left hf
    (show 0 ≤ base w (range (d+1)) * 2 ^ (S.card-(d+1)) by positivity)
  have ht := (prefix_growth hw hle).trans
    (mul_le_mul_of_nonneg_left (prefix_le hw hm S) (by positivity))
  rw [gain, abs_mul, abs_of_pos (half_pos hp), pow_succ]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (d+1).factorial by positivity)
  exact le_trans (le_of_eq (by ring)) (hq.trans ht)

include hw hm in
theorem dominates (d : ℕ) (S : Finset ℕ) : base w S / 2 ≤ mass w d S := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · rw [boost_empty, gain, show base w ∅ = 1 by simp [base]]
    linarith [base_pos hw (range (d+1))]
  have hp : (2:ℝ) ≤ 2 ^ (S.card-(d+1)+1) := le_self_pow₀ (by norm_num) (by omega)
  have h := (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans (relative hw hm d hs)
  linarith [neg_le_abs (mass w d S - base w S)]

include hw in
theorem gain_upper (h : ℕ) {q : ℝ} (hq : ∀ j < h, w j ≤ q) : gain w h ≤ q ^ h := by
  have hp := base_pos hw (range h)
  have hb : base w (range h) ≤ ∏ _j ∈ range h, q :=
    prod_le_prod (fun i _ => le_trans (by positivity) (hw i))
      (fun i hi => hq i (mem_range.mp hi))
  rw [prod_const, card_range] at hb
  exact le_trans (half_le_self hp.le) hb

include hw in
/-- The gain has the same exponential rate as h! when the logarithmic upper
bound from the largest prime and the factorial lower bound have the same rate. -/
theorem gain_rate {ι : Type*} {l : Filter ι} {m Q : ι → ℝ} {h : ι → ℕ} {α : ℝ}
    (hm' : Tendsto m l atTop) (hh : ∀ᶠ i in l, 0 < h i)
    (hs : Tendsto (fun i => (h i : ℝ) / m i) l (𝓝 0))
    (ha : Tendsto (fun i => (h i : ℝ) * log (h i) / m i) l (𝓝 α))
    (hQ : ∀ᶠ i in l, ∀ j < h i, w j ≤ Q i)
    (hq : Tendsto (fun i => (h i : ℝ) * log (Q i) / m i) l (𝓝 α)) :
    Tendsto (fun i => log (gain w (h i)) / m i) l (𝓝 α) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (factorial_rate hm' hh hs ha) hq
  · filter_upwards [hh, hm'.eventually (eventually_ge_atTop 0)] with i hi hi'
    apply div_le_div_of_nonneg_right _ hi'
    apply log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos _))
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [hd]
    exact (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
      (n := d))).trans (gain_lower hw d)
  · filter_upwards [hQ, hm'.eventually (eventually_ge_atTop 0)] with i hi hi'
    have hle := log_le_log (half_pos (base_pos hw _)) (gain_upper hw (h i) hi)
    rw [log_pow] at hle
    exact div_le_div_of_nonneg_right hle hi'

end

end GrossCrossings.Directional.WindowAmplification
