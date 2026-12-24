import GrossCrossings.Directional.ThreePrefix
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Perfect scores with limited independence

The sample is finite. Residue points at q_i are numbered from 0 through
q_i³ - 2. Only the product marginal on the last m-h marks is used.
The geometric application supplies a set of shapes with short plane,
its mass bound, and the implication from the chosen event to joint
membership in the short subtorus. The event can be a perfect score
or a strict majority. On rank zero shapes the event is impossible,
so any line of residues may be used.
-/

namespace GrossCrossings.Directional.WindowPerfect

noncomputable section

open Finset Real Filter Topology ThreePrefix
open scoped Classical

def b (i : ℕ) : ℝ := ThreeBudget.factor (oddPrime i)

def retained (h m : ℕ) := ∏ i ∈ Ico h m, b i

def axis (h m : ℕ) := ∏ i ∈ Ico h m, b i / ((oddPrime i : ℝ) + 1)

theorem b_pos (i : ℕ) : 0 < b i :=
  ThreeBudget.factor_pos (by exact_mod_cast oddPrime_ge i)

theorem retained_pos (h m : ℕ) : 0 < retained h m :=
  prod_pos fun i _ => b_pos i

theorem axis_pos (h m : ℕ) : 0 < axis h m :=
  prod_pos fun i _ => div_pos (b_pos i) (by positivity)

/-- The line contribution is suppressed even after discarding the first
h coordinates. Only a linear lower bound on the prime sequence is used. -/
theorem line_saving {h m : ℕ} (hm : 2 * (h+16) ≤ m) :
    axis h m ≤ retained h m / (4:ℝ)^m := by
  let w := fun i => (oddPrime i : ℝ) + 1
  have hw : (4:ℝ)^m ≤ ∏ i ∈ Ico h m, w i := by
    calc
      _ ≤ (4:ℝ) ^ (2 * (m - (h+16))) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      _ = ∏ _i ∈ Ico (h+16) m, (16:ℝ) := by
        rw [pow_mul, prod_const, Nat.card_Ico]
        norm_num
      _ ≤ ∏ i ∈ Ico (h+16) m, w i := by
        apply prod_le_prod (by intros; norm_num)
        intro i hi
        have hh := (mem_Ico.mp hi).1
        have hq := Nat.add_two_le_nth_prime (i+1)
        have hj : 15 ≤ oddPrime i := by unfold oddPrime; omega
        unfold w
        have hj' : (15:ℝ) ≤ oddPrime i := by exact_mod_cast hj
        linarith
      _ ≤ _ := by
        apply prod_le_prod_of_subset_of_one_le
        · intro i hi
          rw [mem_Ico] at hi ⊢
          omega
        · intro i _
          unfold w
          positivity
        · intro i _ _
          exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  unfold axis
  rw [prod_div_distrib]
  exact div_le_div_of_nonneg_left (retained_pos h m).le (by positivity) hw

/-- The first h omitted coordinates cost at most Q^h. -/
theorem omission {h m : ℕ} {Q : ℝ} (hh : h ≤ m)
    (hq : ∀ i < h, (oddPrime i : ℝ) + 1 ≤ Q) :
    retained h m ≤ Q^h * ∏ i ∈ range m, b i := by
  have hb : 1 ≤ ∏ i ∈ range h, Q * b i := by
    apply one_le_prod
    intro i hi
    have h3 : (3:ℝ) ≤ oddPrime i := by exact_mod_cast oddPrime_ge i
    have he : 1 / ((oddPrime i : ℝ) + 1) ≤ 1 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    calc
      _ = ((oddPrime i : ℝ) + 1 / (oddPrime i + 1)) * b i :=
        (ThreeBudget.inverse_factor h3).symm
      _ ≤ Q * b i := mul_le_mul_of_nonneg_right
        ((add_le_add_right he _).trans (hq i (mem_range.mp hi))) (b_pos i).le
  rw [prod_mul_distrib, prod_const, card_range] at hb
  have ht := mul_le_mul_of_nonneg_right hb (retained_pos h m).le
  rw [one_mul, mul_assoc] at ht
  unfold retained at ht ⊢
  rw [prod_range_mul_prod_Ico _ hh] at ht
  exact ht

section Finite

variable {A Ω : Type*} [Fintype A] [Fintype Ω]

def event {X : Type*} [Fintype X] (w : X → ℝ) (P : X → Prop) : ℝ :=
  ∑ x, if P x then w x else 0

theorem event_mono {X : Type*} [Fintype X] {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    {P T : X → Prop} (hp : ∀ x, P x → T x) :
    event w P ≤ event w T := by
  apply sum_le_sum
  intro x _
  by_cases hx : P x
  · simp [hx, hp x hx]
  · simp [hx]
    split <;> simp [hw]

/-- Product boxes on the observed suffix. Conditional (m-h)-wise
uniformity implies this identity without any restrictions on the
unobserved coordinates. -/
def uniformSuffix (h m : ℕ) (v : Ω → ℝ) (mark : ℕ → Ω → ℕ) : Prop :=
  ∀ T : ℕ → Finset ℕ, (∀ i ∈ Ico h m, T i ⊆ range ((oddPrime i)^3 - 1)) →
    event v (fun z => ∀ i ∈ Ico h m, mark i z ∈ T i) =
      ∏ i ∈ Ico h m, ((T i).card : ℝ) / ((oddPrime i : ℝ)^3 - 1)

/-- The plane and line are encoded by the exact cardinalities of their
residue sets. The chosen event must force every observed point into
the appropriate set. -/
structure Sample (A Ω : Type*) [Fintype A] [Fintype Ω] (h m : ℕ) where
  shape : A → ℝ
  shape_nonneg : ∀ a, 0 ≤ shape a
  shape_sum : ∑ a, shape a = 1
  plane : A → Prop
  v : A → Ω → ℝ
  nonneg : ∀ a z, 0 ≤ v a z
  mark : A → ℕ → Ω → ℕ
  uniform : ∀ a, uniformSuffix h m (v a) (mark a)
  T : A → ℕ → Finset ℕ
  sub : ∀ a i, i ∈ Ico h m → T a i ⊆ range ((oddPrime i)^3 - 1)
  size : ∀ a i, i ∈ Ico h m →
    (T a i).card = if plane a then (oddPrime i)^2 - 1 else oddPrime i - 1
  hit : A → Ω → Prop
  inside : ∀ a z, hit a z → ∀ i ∈ Ico h m, mark a i z ∈ T a i

variable {h m : ℕ} (s : Sample A Ω h m)

def Sample.probability := ∑ a, s.shape a * event (s.v a) (s.hit a)

theorem point (a : A) : event (s.v a) (s.hit a) ≤
    if s.plane a then retained h m else axis h m := by
  refine (event_mono (s.nonneg a) (s.inside a)).trans_eq ?_
  rw [s.uniform a (s.T a) (s.sub a)]
  by_cases ha : s.plane a
  · rw [if_pos ha]
    refine prod_congr rfl fun i hi => ?_
    have h := oddPrime_ge i
    have hp : 1 ≤ (oddPrime i)^2 := Nat.one_le_pow 2 _ (by omega)
    rw [s.size a i hi, if_pos ha, Nat.cast_sub hp, Nat.cast_pow, Nat.cast_one]
    rfl
  · rw [if_neg ha]
    refine prod_congr rfl fun i hi => ?_
    have h := oddPrime_ge i
    have h3 : (3:ℝ) ≤ oddPrime i := by exact_mod_cast h
    have hd : (0:ℝ) < (oddPrime i : ℝ)^3 - 1 :=
      sub_pos.mpr (one_lt_pow₀ (by linarith) (by decide))
    rw [s.size a i hi, if_neg ha, Nat.cast_sub (by omega), Nat.cast_one,
      b, ThreeBudget.factor]
    field_simp
    ring

/-- Averaging the pointwise bounds with the original shape weights. -/
theorem split_bound : s.probability ≤
    event s.shape s.plane * retained h m + axis h m := by
  calc
    _ ≤ ∑ a, ((if s.plane a then s.shape a else 0) * retained h m +
          s.shape a * axis h m) := by
      apply sum_le_sum
      intro a _
      refine (mul_le_mul_of_nonneg_left (point s a) (s.shape_nonneg a)).trans ?_
      by_cases ha : s.plane a
      · simp only [if_pos ha]
        exact le_add_of_nonneg_right (mul_nonneg (s.shape_nonneg a) (axis_pos h m).le)
      · simp [ha]
    _ = _ := by rw [sum_add_distrib, ← sum_mul, ← sum_mul, s.shape_sum, one_mul]; rfl

/-- The normalizing mass is exactly the one in ThreePrefix, including
the factor 4 from identifying opposite signs. -/
theorem finite_bound {Q C : ℝ} (hm : 2 * (h+16) ≤ m)
    (hQ : 1 ≤ Q) (hq : ∀ i < h, (oddPrime i : ℝ) + 1 ≤ Q) (hc : 0 ≤ C)
    (he : event s.shape s.plane ≤ C * Q^6 / (4:ℝ)^m) :
    s.probability ≤ mass m * ((C+1) * Q^(h+6)) := by
  have hp : 0 < Q := by linarith
  have ht := omission (m := m) (by omega : h ≤ m) hq
  have h6 : (1:ℝ) ≤ Q^6 := one_le_pow₀ hQ
  have hb : 0 < ∏ i ∈ range m, b i := prod_pos fun i _ => b_pos i
  calc
    _ ≤ _ := split_bound s
    _ ≤ (C * Q^6 / (4:ℝ)^m) * retained h m + retained h m / (4:ℝ)^m :=
      add_le_add (mul_le_mul_of_nonneg_right he (retained_pos _ _).le) (line_saving hm)
    _ = ((C * Q^6 + 1) / 4^m) * retained h m := by ring
    _ ≤ ((C * Q^6 + 1) / 4^m) * (Q^h * ∏ i ∈ range m, b i) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ ((4 * (C+1) * Q^6) / 4^m) * (Q^h * ∏ i ∈ range m, b i) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [mul_nonneg hc (zero_le_one.trans h6)]
    _ = _ := by unfold mass ThreeBudget.a b; rw [pow_add]; ring

end Finite

variable {ι : Type*} {l : Filter ι} {m h : ι → ℕ} {Q : ι → ℝ} {C α : ℝ}

private theorem cast_top (hm : Tendsto m l atTop) :
    Tendsto (fun i => (m i : ℝ)) l atTop :=
  tendsto_natCast_atTop_atTop.comp hm

theorem enough_observed (hm : Tendsto m l atTop)
    (hh : Tendsto (fun i => (h i : ℝ) * log (m i) / m i) l (𝓝 α)) :
    ∀ᶠ i in l, 2 * (h i + 16) ≤ m i := by
  have ht := hh.div_atTop (tendsto_log_atTop.comp (cast_top hm))
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    hm.eventually (eventually_ge_atTop 64)] with i hi hm'
  have hp : (64:ℝ) ≤ m i := by exact_mod_cast hm'
  have hl := log_pos (by linarith : (1:ℝ) < m i)
  have hmpos : (0:ℝ) < m i := by linarith
  have he : (h i : ℝ) / m i < 1 / 4 := by
    change (h i : ℝ) * log (m i) / m i / log (m i) < 1/4 at hi
    rw [div_right_comm, mul_div_cancel_right₀ _ hl.ne'] at hi
    exact hi
  rw [div_lt_iff₀ hmpos] at he
  have hr : 2 * ((h i : ℝ) + 16) ≤ m i := by linarith
  exact_mod_cast hr

/-- One logarithmic prime-size asymptotic suffices. -/
theorem cost_rate (hm : Tendsto m l atTop)
    (hh : Tendsto (fun i => (h i : ℝ) * log (m i) / m i) l (𝓝 α))
    (hQ : ∀ᶠ i in l, 1 ≤ Q i)
    (hq : Tendsto (fun i => log (Q i) / log (m i)) l (𝓝 1)) (hc : 0 ≤ C) :
    Tendsto (fun i => log ((C+1) * Q i ^ (h i + 6)) / m i) l (𝓝 α) := by
  have hl : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h1 := (hh.add ((hl.comp (cast_top hm)).const_mul 6)).mul hq
  have ht := ((tendsto_const_nhds (x := log (C+1))).div_atTop (cast_top hm)).add h1
  simp only [mul_zero, add_zero, mul_one, zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [hm.eventually (eventually_ge_atTop 2), hQ] with i hi hqi
  have hp : (1:ℝ) < m i := by exact_mod_cast (show 1 < m i by omega)
  have hqp : 0 < Q i := by linarith
  have hlog := log_pos hp
  simp only [Function.comp_apply, log_mul (by positivity : C + 1 ≠ 0)
    (pow_pos hqp _).ne', log_pow, Nat.cast_add, Nat.cast_ofNat]
  field_simp

/-- The limsup bound in exponential form, valid also if the event
vanishes on a subsequence. The event is arbitrary subject to the
short-subtorus implication. In the application one may take Q = q_m + 1. -/
theorem perfect_upper {A Ω : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (Ω i)]
    (s : ∀ i, Sample (A i) (Ω i) (h i) (m i))
    (hm : Tendsto m l atTop)
    (hh : Tendsto (fun i => (h i : ℝ) * log (m i) / m i) l (𝓝 α))
    (hQ : ∀ᶠ i in l, 1 ≤ Q i)
    (hq : Tendsto (fun i => log (Q i) / log (m i)) l (𝓝 1))
    (hb : ∀ᶠ i in l, ∀ j < h i, (oddPrime j : ℝ) + 1 ≤ Q i)
    (hc : 0 ≤ C)
    (he : ∀ᶠ i in l, event (s i).shape (s i).plane ≤ C * Q i^6 / (4:ℝ)^m i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, (s i).probability / mass (m i) < exp ((α + ε) * m i) := by
  have ht := cost_rate hm hh hQ hq hc
  filter_upwards [enough_observed hm hh, hQ, hb, he,
    ht.eventually (gt_mem_nhds (lt_add_of_pos_right α hε))] with i hi qi bi ei ui
  have ha : 0 < mass (m i) := ThreeBudget.a_pos oddPrime_ge _
  have hp : (0:ℝ) < m i := by exact_mod_cast (show 0 < m i by omega)
  have hqpos : 0 < Q i := zero_lt_one.trans_le qi
  have hbnd := finite_bound (s i) hi qi bi hc ei
  rw [mul_comm (mass (m i))] at hbnd
  refine ((div_le_iff₀ ha).mpr hbnd).trans_lt ?_
  exact (log_lt_iff_lt_exp (by positivity)).mp ((div_lt_iff₀ hp).mp ui)

end

end GrossCrossings.Directional.WindowPerfect
