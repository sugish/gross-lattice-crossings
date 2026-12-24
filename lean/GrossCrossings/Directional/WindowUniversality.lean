import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A universality bound from the observed marginal

The first coordinate can include the shape as well as the observed
marks. The second ranges over all unobserved tuples. The reference
weight w is constant along each such fibre. Only equality of the
observed marginal is required for the upper bound, independently
of the dimension of the omitted tuple. The rate theorem adds a
subexponential lower density assumption.
-/

namespace GrossCrossings.Directional.WindowUniversality

noncomputable section

open Real Filter Topology Finset

section Finite

variable {A B : Type*} [Fintype A] [Fintype B]

def mean (w f : A → B → ℝ) := ∑ a, ∑ b, w a b * f a b

def reference (w : A → ℝ) (f : A → B → ℝ) := mean (fun a _ => w a) f

omit [Fintype A] in
/-- An arbitrary dependent conditional law on a fibre can increase
the mass of an individual tuple by at most the size of the fibre. -/
theorem mass_bound {w : A → ℝ} {v : A → B → ℝ}
    (hv : ∀ a b, 0 ≤ v a b)
    (hmarg : ∀ a, ∑ b, v a b = Fintype.card B * w a)
    (a : A) (b : B) : v a b ≤ Fintype.card B * w a := by
  rw [← hmarg]
  exact single_le_sum (fun j _ => hv a j) (mem_univ b)

/-- Removing the last coordinate by projection, without losing a factor
for the observed population. -/
theorem upper {w : A → ℝ} {v f : A → B → ℝ}
    (hv : ∀ a b, 0 ≤ v a b)
    (hmarg : ∀ a, ∑ b, v a b = Fintype.card B * w a)
    (hf : ∀ a b, 0 ≤ f a b) :
    mean v f ≤ Fintype.card B * reference w f := by
  unfold reference mean
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mass_bound hv hmarg a b) (hf a b)

/-- A retained independent component gives the complementary lower bound. -/
theorem lower {w : A → ℝ} {v f : A → B → ℝ} {d : ℝ}
    (hd : ∀ a b, d * w a ≤ v a b) (hf : ∀ a b, 0 ≤ f a b) :
    d * reference w f ≤ mean v f := by
  unfold reference mean
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hd a b) (hf a b)

/-- The number of missing triples is at most m^(6h) as soon as
every order is at most m². No primality hypothesis enters this estimate. -/
theorem missing_count {h m : ℕ} (q : Fin h → ℕ) (hq : ∀ j, q j ≤ m^2) :
    Fintype.card (∀ j, Fin (q j ^ 3 - 1)) ≤ m ^ (6*h) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  have hle (j : Fin h) : q j ^ 3 - 1 ≤ m ^ 6 := by
    have hh := Nat.pow_le_pow_left (hq j) 3
    rw [← pow_mul] at hh
    exact (Nat.sub_le _ _).trans hh
  calc
    _ ≤ ∏ _j : Fin h, m ^ 6 := Finset.prod_le_prod' fun j _ => hle j
    _ = _ := by simp [pow_mul]

end Finite

variable {ι : Type*} {l : Filter ι} {g : ℝ} {m h : ι → ℕ}
    {N H F D : ι → ℝ}

theorem small_fibre (hm : Tendsto m l atTop)
    (hh : Tendsto (fun i => (h i : ℝ) * log (m i) / m i) l (𝓝 0))
    (hn : ∀ᶠ i in l, 1 ≤ N i ∧ N i ≤ (m i : ℝ) ^ (6*h i)) :
    Tendsto (fun i => log (N i) / m i) l (𝓝 0) := by
  have ht := hh.const_mul 6
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [hn] with i hi
    exact div_nonneg (log_nonneg hi.1) (by positivity)
  · filter_upwards [hn, hm.eventually (eventually_ge_atTop 1)] with i hi hi'
    have hp : 0 < N i := zero_lt_one.trans_le hi.1
    have hu := log_le_log hp hi.2
    rw [log_pow, Nat.cast_mul, Nat.cast_ofNat] at hu
    exact (div_le_div_of_nonneg_right hu (by positivity : (0:ℝ) ≤ m i)).trans_eq (by ring)

/-- A one-sided exponential upper bound remains meaningful even when
some dependent means vanish. -/
theorem upper_rate (hH : ∀ᶠ i in l, 0 < H i)
    (hn : ∀ᶠ i in l, 0 < N i)
    (hu : ∀ᶠ i in l, F i ≤ N i * H i)
    (hr : Tendsto (fun i => log (H i) / m i) l (𝓝 g))
    (hrn : Tendsto (fun i => log (N i) / m i) l (𝓝 0))
    (hm : Tendsto m l atTop) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, F i < exp ((g + ε) * m i) := by
  have ht := hrn.add hr
  rw [zero_add] at ht
  filter_upwards [hH, hn, hu, hm.eventually (eventually_gt_atTop 0),
    ht.eventually (gt_mem_nhds (lt_add_of_pos_right g he))] with i hi hn' hu' hp hl
  have hpi : (0:ℝ) < m i := by exact_mod_cast hp
  refine hu'.trans_lt ((log_lt_iff_lt_exp (mul_pos hn' hi)).mp ?_)
  rw [log_mul hn'.ne' hi.ne']
  apply (div_lt_iff₀ hpi).mp
  rw [add_div]
  exact hl

/-- A comparison by two subexponential factors preserves the rate. -/
theorem squeeze_rate (hm : Tendsto m l atTop)
    (hH : ∀ᶠ i in l, 0 < H i)
    (hn : ∀ᶠ i in l, 0 < N i) (hd : ∀ᶠ i in l, 0 < D i)
    (hb : ∀ᶠ i in l, D i * H i ≤ F i ∧ F i ≤ N i * H i)
    (hr : Tendsto (fun i => log (H i) / m i) l (𝓝 g))
    (hrn : Tendsto (fun i => log (N i) / m i) l (𝓝 0))
    (hrd : Tendsto (fun i => log (D i) / m i) l (𝓝 0)) :
    (∀ᶠ i in l, 0 < F i) ∧ Tendsto (fun i => log (F i) / m i) l (𝓝 g) := by
  have hlo := hrd.add hr
  have hhi := hrn.add hr
  rw [zero_add] at hlo hhi
  have hp : ∀ᶠ i in l, 0 < F i := by
    filter_upwards [hd, hH, hb] with i hi hj hk
    exact (mul_pos hi hj).trans_le hk.1
  refine ⟨hp, tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_⟩
  · filter_upwards [hd, hH, hb, hm.eventually (eventually_ge_atTop 1)] with i hi hj hk _
    rw [← add_div, ← log_mul hi.ne' hj.ne']
    exact div_le_div_of_nonneg_right (log_le_log (mul_pos hi hj) hk.1) (by positivity)
  · filter_upwards [hn, hH, hp, hb] with i hi hj hk hl
    rw [← add_div, ← log_mul hi.ne' hj.ne']
    exact div_le_div_of_nonneg_right (log_le_log hk hl.2) (by positivity)


/-- A finite sample may vary with the index. The observed index can
contain both the arithmetic shape and the retained marks. No lower
density condition is needed for the first conclusion. -/
theorem universality {A : ι → Type*} [∀ i, Fintype (A i)]
    {q : ∀ i, Fin (h i) → ℕ}
    {w : ∀ i, A i → ℝ}
    {v f : ∀ i, A i → (∀ j, Fin (q i j ^ 3 - 1)) → ℝ}
    (hm : Tendsto m l atTop)
    (hh : Tendsto (fun i => (h i : ℝ) * log (m i) / m i) l (𝓝 0))
    (hq : ∀ᶠ i in l, ∀ j, 2 ≤ q i j ∧ q i j ≤ (m i)^2)
    (hv : ∀ᶠ i in l, ∀ a b, 0 ≤ v i a b)
    (hf : ∀ᶠ i in l, ∀ a b, 0 ≤ f i a b)
    (hmarg : ∀ᶠ i in l, ∀ a,
      ∑ b, v i a b = Fintype.card (∀ j, Fin (q i j ^ 3 - 1)) * w i a)
    (hH : ∀ᶠ i in l, 0 < reference (w i) (f i))
    (hr : Tendsto (fun i => log (reference (w i) (f i)) / m i) l (𝓝 g)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, mean (v i) (f i) < exp ((g + ε) * m i)) ∧
    (∀ d : ι → ℝ, (∀ᶠ i in l, 0 < d i) →
      Tendsto (fun i => log (d i) / m i) l (𝓝 0) →
      (∀ᶠ i in l, ∀ a b, d i * w i a ≤ v i a b) →
      (∀ᶠ i in l, 0 < mean (v i) (f i)) ∧
      Tendsto (fun i => log (mean (v i) (f i)) / m i) l (𝓝 g)) := by
  let N := fun i => (Fintype.card (∀ j, Fin (q i j ^ 3 - 1)) : ℝ)
  have hN : ∀ᶠ i in l, 1 ≤ N i ∧ N i ≤ (m i : ℝ) ^ (6*h i) := by
    filter_upwards [hq] with i hi
    have hp : Nonempty (∀ j, Fin (q i j ^ 3 - 1)) := by
      refine ⟨fun j => ⟨0, ?_⟩⟩
      have hj := Nat.pow_le_pow_left (hi j).1 3
      omega
    have hc : 1 ≤ Fintype.card (∀ j, Fin (q i j ^ 3 - 1)) :=
      Fintype.card_pos_iff.mpr hp
    constructor
    · unfold N
      exact_mod_cast hc
    · unfold N
      exact_mod_cast missing_count (q i) (m := m i) (fun j => (hi j).2)
  have hnp := hN.mono fun _ hi => zero_lt_one.trans_le hi.1
  have hrn := small_fibre hm hh hN
  have hu : ∀ᶠ i in l, mean (v i) (f i) ≤ N i * reference (w i) (f i) := by
    filter_upwards [hv, hmarg, hf] with i hi hj hk
    exact upper hi hj hk
  refine ⟨fun ε he => upper_rate hH hnp hu hr hrn hm he, ?_⟩
  intro d hd hrd hdom
  apply squeeze_rate hm hH hnp hd _ hr hrn hrd
  filter_upwards [hu, hdom, hf] with i hi hj hk
  exact ⟨lower hj hk, hi⟩

end

end GrossCrossings.Directional.WindowUniversality
