import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Central coefficients from two interval probabilities

Two blocks of length `n`, one on either side of a central index, each carrying
mass at least `c > 0`, suffice for local two-sided bounds and a quantitative
adjacent ratio. The input can thus come from an ordinary CLT. No estimates
for individual Fourier coefficients are required.
-/

open Finset Filter

namespace GrossCrossings.Directional.SignFiberDyadicLocal

/-- Cross-multiplied decreasing adjacent ratios. This includes the support
condition needed when internal zeros are possible for a general sequence. -/
def Ordered (q : ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, i ≤ j → q i * q (j+1) ≤ q (i+1) * q j

/-- A bound on every interval suffices, including for subprobabilities. -/
def BoundedMass (q : ℕ → ℝ) : Prop :=
  ∀ a n : ℕ, ∑ i ∈ range n, q (a+i) ≤ 1

/-- Distribution after one more independent Bernoulli trial. -/
def step (p : ℝ) (q : ℕ → ℝ) : ℕ → ℝ
  | 0 => (1-p) * q 0
  | i+1 => (1-p) * q (i+1) + p * q i

def law : List ℝ → ℕ → ℝ
  | [] => fun j => if j = 0 then 1 else 0
  | p :: ps => step p (law ps)

variable {q : ℕ → ℝ}

theorem ordered_step (ho : Ordered q) (hq : ∀ i, 0 ≤ q i)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : Ordered (step p q) := by
  have hc := mul_nonneg (sub_nonneg.mpr hp.2) hp.1
  intro i j hij
  cases i with
  | zero =>
    cases j with
    | zero => exact le_of_eq (mul_comm _ _)
    | succ j =>
      simp only [step]
      nlinarith only [mul_le_mul_of_nonneg_left (ho 0 (j+1) hij) (sq_nonneg (1-p)),
        mul_nonneg hc (mul_nonneg (hq 1) (hq j)),
        mul_nonneg (sq_nonneg p) (mul_nonneg (hq 0) (hq j))]
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      by_cases he : i = j
      · subst j
        exact le_of_eq (mul_comm _ _)
      simp only [step]
      nlinarith only [mul_le_mul_of_nonneg_left (ho (i+1) (j+1) hij) (sq_nonneg (1-p)),
        mul_le_mul_of_nonneg_left (ho i j (by omega)) (sq_nonneg p),
        mul_le_mul_of_nonneg_left (ho i (j+1) (by omega)) hc,
        mul_le_mul_of_nonneg_left (ho (i+1) j (by omega)) hc]

theorem law_props {ps : List ℝ} (hp : ∀ p ∈ ps, p ∈ Set.Icc (0 : ℝ) 1) :
    (∀ i, 0 ≤ law ps i) ∧ Ordered (law ps) ∧ BoundedMass (law ps) := by
  induction ps with
  | nil =>
    refine ⟨fun i => ?_, fun i j _ => ?_, fun a n => ?_⟩
    · simp only [law]
      split <;> norm_num
    · simp [law]
    · cases a <;> simp [law]
      split <;> norm_num
  | cons p ps ih =>
    obtain ⟨hq, ho, hm⟩ := ih (fun t ht => hp t (List.mem_cons_of_mem _ ht))
    have hp' := hp p (by simp)
    have ha := sub_nonneg.mpr hp'.2
    refine ⟨fun i => ?_, ordered_step ho hq hp', fun a n => ?_⟩
    · cases i with
      | zero => exact mul_nonneg ha (hq _)
      | succ j => exact add_nonneg (mul_nonneg ha (hq _)) (mul_nonneg hp'.1 (hq _))
    · cases a with
      | zero =>
        cases n with
        | zero => simp
        | succ n =>
          simp only [Nat.zero_add]
          rw [sum_range_succ']
          simp only [law, step, sum_add_distrib, ← mul_sum]
          have hm' := hm 0 (n+1)
          rw [sum_range_succ'] at hm'
          have hm'' := hm 0 n
          simp only [Nat.zero_add] at hm' hm''
          linarith only [mul_le_mul_of_nonneg_left hm' ha,
            mul_le_mul_of_nonneg_left hm'' hp'.1]
      | succ a =>
        simp only [law, Nat.succ_add, step, sum_add_distrib, ← mul_sum]
        have hm' := hm (a+1) n
        simp only [Nat.succ_add] at hm'
        linarith only [mul_le_mul_of_nonneg_left hm' ha,
          mul_le_mul_of_nonneg_left (hm a n) hp'.1]

/-- Moving both indices inwards can only increase their product. -/
theorem move_in (ho : Ordered q) {a b t : ℕ} (h : a+t+t ≤ b) :
    q a * q b ≤ q (a+t) * q (b-t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    apply (ih (by omega)).trans
    have hh := ho (a+t) (b-(t+1)) (by omega)
    rw [show b-(t+1)+1 = b-t by omega] at hh
    exact hh

/-- The two blocks may be chosen at fixed standardized distances from the
center, with `n` comparable to the standard deviation. -/
structure Blocks (q : ℕ → ℝ) (k n : ℕ) (c : ℝ) : Prop where
  pos : 0 < n
  left : ∃ x, x+3*n ≤ k ∧ c ≤ ∑ i ∈ range n, q (x+i)
  right : ∃ y, k+2*n ≤ y ∧ c ≤ ∑ i ∈ range n, q (y+i)

variable {k n : ℕ} {c : ℝ}

/-- Shift the remote block inwards while transferring the opposite shift to
the test point. Summing over shifts then costs at most one unit of mass. -/
theorem global_upper (hq : ∀ i, 0 ≤ q i) (ho : Ordered q) (hm : BoundedMass q)
    (hb : Blocks q k n c) (j : ℕ) : (n : ℝ) * (q j * c) ≤ 1 := by
  suffices ∃ a, ∀ t ∈ range n, q j * c ≤ q (a+t) by
    obtain ⟨a, ha⟩ := this
    simpa only [sum_const, card_range, nsmul_eq_mul] using
      (sum_le_sum ha).trans (hm a n)
  rcases le_total j k with hj | hj
  · obtain ⟨y, hy, hmy⟩ := hb.right
    refine ⟨j, fun t ht => ?_⟩
    have ht' := mem_range.mp ht
    calc
      _ ≤ q j * ∑ i ∈ range n, q (y+i) := mul_le_mul_of_nonneg_left hmy (hq _)
      _ ≤ q (j+t) * ∑ i ∈ range n, q (y-t+i) := by
        rw [mul_sum, mul_sum]
        apply sum_le_sum
        intro i _
        rw [show y-t+i = y+i-t by omega]
        exact move_in ho (by omega)
      _ ≤ q (j+t) := mul_le_of_le_one_right (hq _) (hm _ _)
  · obtain ⟨x, hx, hmx⟩ := hb.left
    refine ⟨j-n, fun t ht => ?_⟩
    have ht' := mem_range.mp ht
    calc
      _ ≤ (∑ i ∈ range n, q (x+i)) * q j := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hmx (hq _)
      _ ≤ (∑ i ∈ range n, q (x+(n-t)+i)) * q (j-n+t) := by
        rw [sum_mul, sum_mul]
        apply sum_le_sum
        intro i hi
        have hi' := mem_range.mp hi
        rw [show j-n+t = j-(n-t) by omega, show x+(n-t)+i = x+i+(n-t) by omega]
        exact move_in ho (by omega)
      _ ≤ q (j-n+t) := mul_le_of_le_one_left (hq _) (hm _ _)

/-- There are no valleys between two positive entries. -/
theorem no_valley (hq : ∀ i, 0 ≤ q i) (ho : Ordered q)
    {a b : ℕ} (ha : a ≤ k) (hb : k ≤ b) : min (q a) (q b) ≤ q k := by
  induction k, ha using Nat.le_induction with
  | base => exact min_le_left _ _
  | succ i hi ih =>
    by_cases he : q i ≤ q (i+1)
    · exact (ih (by omega)).trans he
    have hpos := (hq (i+1)).trans_lt (lt_of_not_ge he)
    have htail : ∀ j, i+1 ≤ j → q j ≤ q (i+1) := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih' =>
        exact le_trans ((mul_le_mul_iff_right₀ hpos).mp
          ((ho i j (by omega)).trans (mul_le_mul_of_nonneg_right
            (le_of_not_ge he) (hq j)))) ih'
    exact (min_le_right _ _).trans (htail b hb)

theorem central_lower (hq : ∀ i, 0 ≤ q i) (ho : Ordered q) (hb : Blocks q k n c) :
    c ≤ (n : ℝ) * q k := by
  have high : ∀ a, c ≤ ∑ i ∈ range n, q (a+i) → ∃ i ∈ range n, c ≤ n * q (a+i) := by
    intro a ha
    by_contra! hh
    have hs := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hb.pos.ne') hh
    rw [← mul_sum, sum_const, card_range, nsmul_eq_mul] at hs
    exact hs.not_ge (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _))
  obtain ⟨x, hx, hmx⟩ := hb.left
  obtain ⟨y, hy, hmy⟩ := hb.right
  obtain ⟨i, hi, hi'⟩ := high x hmx
  obtain ⟨j, _, hj'⟩ := high y hmy
  have hi'' := mem_range.mp hi
  have ht := no_valley hq ho (a := x+i) (b := y+j) (k := k) (by omega) (by omega)
  rcases le_total (q (x+i)) (q (y+j)) with h | h
  · rw [min_eq_left h] at ht
    exact hi'.trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
  · rw [min_eq_right h] at ht
    exact hj'.trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))

/-- The error is at most `1/(n*c²)` without any rate in the input CLT. -/
theorem adjacent_ratio (hq : ∀ i, 0 ≤ q i) (ho : Ordered q) (hm : BoundedMass q)
    (hb : Blocks q k n c) (hc : 0 < c) :
    |q (k+1) / q k - 1| ≤ 1 / ((n : ℝ) * c^2) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr hb.pos
  have hk : 0 < q k := pos_of_mul_pos_right (hc.trans_le (central_lower hq ho hb)) hn.le
  have hupper (j : ℕ) : q j ≤ 1 / (n * c) := by
    apply (le_div_iff₀ (mul_pos hn hc)).mpr
    rw [show q j * (n * c) = n * (q j * c) by ring]
    exact global_upper hq ho hm hb j
  have hdiff : |q (k+1) - q k| * c ≤ q k * (1 / (n * c)) := by
    rcases le_total (q k) (q (k+1)) with h | h
    · obtain ⟨x, hx, hmx⟩ := hb.left
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      calc
        _ ≤ (q (k+1) - q k) * ∑ i ∈ range n, q (x+i) :=
          mul_le_mul_of_nonneg_left hmx (sub_nonneg.mpr h)
        _ ≤ q k * ∑ i ∈ range n, (q (x+(i+1)) - q (x+i)) := by
          rw [mul_sum, mul_sum]
          apply sum_le_sum
          intro i hi
          have hi' := mem_range.mp hi
          rw [← Nat.add_assoc]
          linarith only [ho (x+i) k (by omega)]
        _ ≤ _ := by
          rw [sum_range_sub (fun i => q (x+i))]
          exact mul_le_mul_of_nonneg_left ((sub_le_self _ (hq _)).trans (hupper _)) hk.le
    · obtain ⟨y, hy, hmy⟩ := hb.right
      rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
      calc
        _ ≤ (q k - q (k+1)) * ∑ i ∈ range n, q (y+i) :=
          mul_le_mul_of_nonneg_left hmy (sub_nonneg.mpr h)
        _ ≤ q k * ∑ i ∈ range n, (q (y+i) - q (y+(i+1))) := by
          rw [mul_sum, mul_sum]
          apply sum_le_sum
          intro i _
          rw [← Nat.add_assoc]
          linarith only [ho k (y+i) (by omega)]
        _ ≤ _ := by
          have hs := sum_range_sub (fun i => q (y+i)) n
          simp only [sum_sub_distrib] at hs ⊢
          rw [show (∑ i ∈ range n, q (y+i)) - ∑ i ∈ range n, q (y+(i+1)) =
            q (y+0) - q (y+n) by linarith only [hs]]
          exact mul_le_mul_of_nonneg_left ((sub_le_self _ (hq _)).trans (hupper _)) hk.le
  rw [div_sub_one hk.ne', abs_div, abs_of_pos hk]
  apply (div_le_iff₀ hk).mpr
  apply (mul_le_mul_iff_left₀ hc).mp
  refine hdiff.trans_eq ?_
  field_simp

/-- A uniform statement for moving central indices and varying laws. -/
theorem ratio_tendsto {Q : ℕ → ℕ → ℝ} {K N : ℕ → ℕ} (hc : 0 < c)
    (hn : Tendsto N atTop atTop)
    (hp : ∀ᶠ m in atTop, (∀ i, 0 ≤ Q m i) ∧ Ordered (Q m) ∧ BoundedMass (Q m) ∧
      Blocks (Q m) (K m) (N m) c) :
    Tendsto (fun m => Q m (K m + 1) / Q m (K m)) atTop (nhds 1) := by
  have hN : Tendsto (fun m => (N m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hlim := (hN.atTop_mul_const (pow_pos hc 2)).const_div_atTop 1
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hp, hlim.eventually (gt_mem_nhds hε)] with m hm hε'
  rw [Real.dist_eq]
  exact (adjacent_ratio hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 hc).trans_lt hε'

end GrossCrossings.Directional.SignFiberDyadicLocal
