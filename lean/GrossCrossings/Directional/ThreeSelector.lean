import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Selecting one outcome for all finite tests

A weighted sum of normalized nonnegative errors has mean at most one.
The selector belongs to the support of the finite probability measure,
so tests whose error budget is zero vanish on it as well.
-/

namespace GrossCrossings.Directional.ThreeSelector

open Finset

noncomputable section

variable {Ω A : Type*} [Fintype Ω] [Fintype A]
  {w : Ω → ℝ} {c : A → Ω → ℝ} {b α : A → ℝ}

/-- An outcome on the positive support does at least as well as the mean bound. -/
theorem support (hw : ∀ ω, 0 ≤ w ω) (hw₁ : ∑ ω, w ω = 1)
    (f : Ω → ℝ) (hf : ∑ ω, w ω * f ω ≤ 1) :
    ∃ ω, 0 < w ω ∧ f ω ≤ 1 := by
  by_contra! h
  obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero (hw₁.trans_ne one_ne_zero)
  have hlt : ∑ ω, w ω < ∑ ω, w ω * f ω := by
    refine sum_lt_sum ?_ ⟨i, hi, ?_⟩
    · intro j _
      rcases (hw j).eq_or_lt with hj | hj
      · simp [← hj]
      · exact (lt_mul_of_one_lt_right hj (h j hj)).le
    · have hp := (hw i).lt_of_ne (Ne.symm hne)
      exact lt_mul_of_one_lt_right hp (h i hp)
  exact hf.not_gt (hw₁ ▸ hlt)

/-- One positive atom satisfies all tests, including zero budgets and
zero selection weights. -/
theorem choose (hw : ∀ ω, 0 ≤ w ω) (hw₁ : ∑ ω, w ω = 1)
    (hc : ∀ i ω, 0 ≤ c i ω) (hb : ∀ i, 0 ≤ b i)
    (ha : ∀ i, 0 ≤ α i) (ha₁ : ∑ i, α i ≤ 1)
    (he : ∀ i, ∑ ω, w ω * c i ω ≤ 16 * b i) :
    ∃ ω, 0 < w ω ∧ ∀ i, α i * c i ω ≤ 16 * b i := by
  let t (i : A) (ω : Ω) := α i * c i ω / (16 * b i)
  have ht (i : A) (ω : Ω) : 0 ≤ t i ω :=
    div_nonneg (mul_nonneg (ha i) (hc i ω)) (mul_nonneg (by norm_num) (hb i))
  have htest (i : A) : ∑ ω, w ω * t i ω ≤ α i := by
    rcases (hb i).eq_or_lt with hz | hp
    · simpa [t, ← hz] using ha i
    have hstep (ω : Ω) : w ω * t i ω = α i * (w ω * c i ω) / (16 * b i) := by
      unfold t
      ring
    simp_rw [hstep]
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul, ← mul_sum, ← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < 16 * b i)]
    exact mul_le_mul_of_nonneg_left (he i) (ha i)
  have hsum : ∑ ω, w ω * (∑ i, t i ω) ≤ 1 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    exact (sum_le_sum fun i _ => htest i).trans ha₁
  obtain ⟨ω, hp, hsmall⟩ := support hw hw₁ (fun ω => ∑ i, t i ω) hsum
  refine ⟨ω, hp, fun i => ?_⟩
  rcases (hb i).eq_or_lt with hz | hpos
  · have hterm : w ω * c i ω ≤ 16 * b i :=
      (single_le_sum (f := fun j => w j * c i j)
        (fun j _ => mul_nonneg (hw j) (hc i j)) (mem_univ ω)).trans (he i)
    have hzero : c i ω = 0 := by
      by_contra hne
      have hlt := mul_pos hp ((hc i ω).lt_of_ne (Ne.symm hne))
      rw [← hz, mul_zero] at hterm
      exact hlt.not_ge hterm
    simp [hzero, ← hz]
  · have hle : t i ω ≤ 1 :=
      (single_le_sum (f := fun j => t j ω) (fun j _ => ht j ω) (mem_univ i)).trans hsmall
    unfold t at hle
    rw [div_le_iff₀ (by positivity : 0 < 16 * b i), one_mul] at hle
    exact hle

/-- Passing from a simultaneous quadratic bound to absolute errors. -/
theorem root {u E v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u * E^2 ≤ 16 * v) :
    Real.sqrt u * |E| ≤ 4 * Real.sqrt v := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hu, sq_abs, mul_pow, Real.sq_sqrt hv]
  norm_num
  exact h

theorem choose_root {E : A → Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (hw₁ : ∑ ω, w ω = 1)
    (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 ≤ α i) (ha₁ : ∑ i, α i ≤ 1)
    (he : ∀ i, ∑ ω, w ω * (E i ω)^2 ≤ 16 * b i) :
    ∃ ω, 0 < w ω ∧ ∀ i, Real.sqrt (α i) * |E i ω| ≤ 4 * Real.sqrt (b i) := by
  obtain ⟨ω, hp, h⟩ := choose (c := fun i ω => (E i ω)^2) hw hw₁
    (fun i ω => sq_nonneg _) hb ha ha₁ he
  exact ⟨ω, hp, fun i => root (ha i) (hb i) (h i)⟩

theorem fourth (d : ℕ) : ((d : ℝ) + 1)^4 ≤ 2 * 12^d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [Nat.cast_succ]
    by_cases hz : d = 0
    · subst d
      norm_num
    have hd : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    calc
      _ ≤ ((3/2 : ℝ) * (d+1))^4 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 4
      _ = (3/2 : ℝ)^4 * (d+1)^4 := mul_pow _ _ _
      _ ≤ (3/2 : ℝ)^4 * (2 * 12^d) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ ≤ _ := by
        rw [pow_succ (12 : ℝ) d]
        nlinarith [show 0 ≤ (12 : ℝ)^d by positivity]

/-- Each step back from the last prefix increases the available mass
by at least a factor of twelve. -/
theorem geometric {K : ℕ} {p : ℝ} {a : ℕ → ℝ}
    (hp : 0 < p) (hstep : ∀ i < K, 12 * a (i+1) ≤ a i)
    (hK : 1 ≤ p * a K) {m : ℕ} (hm : m ≤ K) : 12^(K-m) ≤ p * a m := by
  suffices h : ∀ d i : ℕ, i+d = K → 12^d ≤ p * a i from h (K-m) m (by omega)
  intro d
  induction d with
  | zero =>
    intro i hi
    rw [Nat.add_zero] at hi
    rwa [hi, pow_zero]
  | succ d ih =>
    intro i hi
    have ht := ih (i+1) (by omega)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left (hstep i (by omega)) hp.le]

/-- Cost of choosing a prefix d steps before the last one, relative to
its own mass. The double square root is the fourth root. -/
theorem relative {d : ℕ} {p t : ℝ} (hp : 0 < p) (h : (12:ℝ)^d ≤ p*t) :
    ((d : ℝ)+1) * Real.sqrt (t/p) / t ≤ 2 / Real.sqrt (Real.sqrt (p*t)) := by
  have hpt : 0 < p*t := (show 0 < (12 : ℝ)^d by positivity).trans_le h
  have ht : 0 < t := pos_of_mul_pos_right hpt hp.le
  have hd : ((d : ℝ)+1) ≤ 2 * Real.sqrt (Real.sqrt (p*t)) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [← pow_mul, mul_pow, Real.sq_sqrt hpt.le]
    norm_num
    linarith [fourth d]
  have hs : Real.sqrt (t/p) * Real.sqrt (p*t) = t := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ t/p),
      show t/p * (p*t) = t^2 by field_simp, Real.sqrt_sq ht.le]
  rw [div_le_div_iff₀ ht (by positivity)]
  calc
    _ ≤ (2 * Real.sqrt (Real.sqrt (p*t))) * Real.sqrt (t/p) * Real.sqrt (Real.sqrt (p*t)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    _ = 2 * (Real.sqrt (t/p) * (Real.sqrt (Real.sqrt (p*t)))^2) := by ring
    _ = 2 * t := by rw [Real.sq_sqrt (Real.sqrt_nonneg _), hs]

theorem prefix_relative {K : ℕ} {p : ℝ} {a : ℕ → ℝ}
    (hp : 0 < p) (hstep : ∀ i < K, 12 * a (i+1) ≤ a i)
    (hK : 1 ≤ p * a K) {m : ℕ} (hm : m ≤ K) :
    (((K-m : ℕ) : ℝ)+1) * Real.sqrt (a m / p) / a m ≤
      2 / Real.sqrt (Real.sqrt (p * a m)) :=
  relative hp (geometric hp hstep hK hm)

/-- A summable budget by distance from the last prefix. -/
def budget (d : ℕ) : ℝ := 1 / (2 * ((d:ℝ) + 1)^2)

theorem budget_sum (n : ℕ) :
    ∑ d ∈ range n, budget d ≤ 1 - 1 / ((n : ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : budget n ≤ 1 / ((n:ℝ)+1) - 1 / ((n:ℝ)+1+1) := by
      unfold budget
      field_simp
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [sum_range_succ, Nat.cast_succ]
    linarith

theorem prefix_budget (K : ℕ) :
    ∑ i : Fin (K+1), budget (K-i.val) ≤ 1 := by
  have h := sum_range_reflect budget (K+1)
  rw [Nat.add_sub_cancel] at h
  rw [Fin.sum_univ_eq_sum_range (fun j => budget (K-j)), h]
  exact (budget_sum _).trans (sub_le_self _ (by positivity))

theorem remove_budget {d : ℕ} {E v : ℝ} (hv : 0 ≤ v)
    (h : budget d * E^2 ≤ 16 * v) :
    |E| ≤ 6 * ((d:ℝ)+1) * Real.sqrt v := by
  rw [budget, one_div, inv_mul_le_iff₀ (by positivity)] at h
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt hv]
  nlinarith [mul_nonneg (sq_nonneg ((d:ℝ)+1)) hv]

/-- A single outcome works at every prefix, with relative losses tending
to zero wherever the effective sample size p a_i tends to infinity. -/
theorem choose_prefix {K : ℕ} {p : ℝ} {a : ℕ → ℝ}
    {E : Fin (K+1) → Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw₁ : ∑ ω, w ω = 1)
    (hp : 0 < p) (hstep : ∀ i < K, 12 * a (i+1) ≤ a i) (hK : 1 ≤ p * a K)
    (he : ∀ i, ∑ ω, w ω * (E i ω)^2 ≤ 16 * (a i.val / p)) :
    ∃ ω, 0 < w ω ∧ ∀ i : Fin (K+1),
      |E i ω| ≤ 6 * (((K-i.val : ℕ) : ℝ)+1) * Real.sqrt (a i.val / p) ∧
      |E i ω| / a i.val ≤ 12 / Real.sqrt (Real.sqrt (p * a i.val)) := by
  have ha (i : Fin (K+1)) : 0 < a i.val := by
    have h := geometric hp hstep hK (Nat.le_of_lt_succ i.isLt)
    exact pos_of_mul_pos_right ((show (0:ℝ) < 12^(K-i.val) by positivity).trans_le h) hp.le
  have hv (i : Fin (K+1)) : 0 ≤ a i.val / p := (div_pos (ha i) hp).le
  obtain ⟨ω, hω, h⟩ := choose (c := fun i ω => (E i ω)^2)
    (α := fun i => budget (K-i.val)) (b := fun i => a i.val / p)
    hw hw₁ (fun i ω => sq_nonneg _) hv (fun i => by unfold budget; positivity)
    (prefix_budget K) he
  refine ⟨ω, hω, fun i => ?_⟩
  have hs := remove_budget (hv i) (h i)
  refine ⟨hs, (div_le_div_of_nonneg_right hs (ha i).le).trans ?_⟩
  have hb := prefix_relative hp hstep hK (Nat.le_of_lt_succ i.isLt)
  rw [mul_assoc, mul_div_assoc]
  convert mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 6) using 1
  ring

open Filter Topology

/-- Any sequence of selected prefixes with diverging effective sample
size has vanishing relative error. -/
theorem relative_tendsto {ι : Type*} {l : Filter ι} {p t E : ι → ℝ}
    (hm : Tendsto (fun i => p i * t i) l atTop)
    (ht : ∀ᶠ i in l, 0 < t i)
    (he : ∀ᶠ i in l, |E i| / t i ≤ 12 / Real.sqrt (Real.sqrt (p i * t i))) :
    Tendsto (fun i => |E i| / t i) l (𝓝 0) := by
  have hs := Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hm)
  have hb : Tendsto (fun i => 12 / Real.sqrt (Real.sqrt (p i * t i))) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ he
  filter_upwards [ht] with i hi
  exact div_nonneg (abs_nonneg _) hi.le

end

end GrossCrossings.Directional.ThreeSelector
