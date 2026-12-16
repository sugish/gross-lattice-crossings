import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Transferring prefix bounds to decreasing weights

Indices start at zero and a prefix of length n ends just before n.
The weights can be chosen separately at each length. The finite bounds
are uniform in that choice. A bounded initial prefix deficit costs at
most the same deficit times the first weight.
-/

open Finset Filter

namespace GrossCrossings.Directional.WeightedPrefix

/-- Abel summation with terminal weight m n. -/
theorem abel (m a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, m i * a i =
      m n * (∑ i ∈ range n, a i) +
      ∑ k ∈ range n, (m k - m (k+1)) * ∑ i ∈ range (k+1), a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ,sum_range_succ,sum_range_succ]
    ring

variable {n N : ℕ} {m f g a : ℕ → ℝ} {δ B : ℝ}

/-- A lower bound for signed prefix sums survives a decreasing weight. -/
theorem signed_prefix (hm : 0 ≤ m n) (hd : ∀ i < n, m (i+1) ≤ m i)
    (hp : ∀ k ≤ n, -B ≤ ∑ i ∈ range k, a i) :
    -B * m 0 ≤ ∑ i ∈ range n, m i * a i := by
  have hh := mul_le_mul_of_nonneg_left (hp n le_rfl) hm
  have hs : ∑ k ∈ range n, (m k - m (k+1)) * (-B) ≤
      ∑ k ∈ range n, (m k - m (k+1)) * ∑ i ∈ range (k+1), a i := by
    refine sum_le_sum fun k hk => ?_
    exact mul_le_mul_of_nonneg_left (hp _ (mem_range.mp hk))
      (sub_nonneg.mpr (hd k (mem_range.mp hk)))
  rw [← sum_mul, sum_range_sub' m] at hs
  rw [abel]
  linarith only [hh,hs]

/-- Comparison of any two prefix sums, with an additive deficit B. -/
theorem compare_prefix (hm : 0 ≤ m n) (hd : ∀ i < n, m (i+1) ≤ m i)
    (hp : ∀ k ≤ n, δ * (∑ i ∈ range k, g i) ≤ (∑ i ∈ range k, f i) + B) :
    δ * (∑ i ∈ range n, m i * g i) ≤ (∑ i ∈ range n, m i * f i) + B * m 0 := by
  have h : ∀ k ≤ n, -B ≤ ∑ i ∈ range k, (f i - δ*g i) := by
    intro k hk
    rw [sum_sub_distrib, ← mul_sum]
    linarith only [hp k hk]
  have hs := signed_prefix (a := fun i => f i - δ*g i) hm hd h
  simp_rw [mul_sub, mul_left_comm (m _) δ] at hs
  rw [sum_sub_distrib, ← mul_sum] at hs
  linarith only [hs]

variable (E : ℕ → Prop) [DecidablePred E]

/-- The count of successes up to each k is enough. -/
theorem event_prefix (hm : 0 ≤ m n) (hd : ∀ i < n, m (i+1) ≤ m i)
    (hp : ∀ k ≤ n, δ * k ≤ (((range k).filter E).card : ℝ) + B) :
    δ * (∑ i ∈ range n, m i) ≤ (∑ i ∈ (range n).filter E, m i) + B * m 0 := by
  have hs := compare_prefix (δ := δ) (B := B) (f := fun i => if E i then 1 else 0)
    (g := fun _ => 1) hm hd (by
      intro k hk
      rw [← sum_filter]
      simpa using hp k hk)
  simpa [sum_filter,mul_ite] using hs

/-- Exact preservation of a lower proportion on every prefix. -/
theorem event_exact (hm : 0 ≤ m n) (hd : ∀ i < n, m (i+1) ≤ m i)
    (hp : ∀ k ≤ n, δ * k ≤ (((range k).filter E).card : ℝ)) :
    δ * (∑ i ∈ range n, m i) ≤ ∑ i ∈ (range n).filter E, m i := by
  simpa using event_prefix E (B := 0) hm hd (by simpa using hp)

/-- Missing the first N prefix estimates costs at most δ N m(0). -/
theorem event_after (hδ : 0 ≤ δ) (hm : 0 ≤ m n) (hd : ∀ i < n, m (i+1) ≤ m i)
    (hp : ∀ k ≥ N, δ * k ≤ (((range k).filter E).card : ℝ)) :
    δ * (∑ i ∈ range n, m i) ≤
      (∑ i ∈ (range n).filter E, m i) + δ * N * m 0 := by
  apply event_prefix E hm hd
  intro k _
  rcases le_total N k with hk|hk
  · exact (hp k hk).trans (le_add_of_nonneg_right (by positivity))
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hδ).trans
    (le_add_of_nonneg_left (by positivity))

/-- Even for varying weights and lengths, the lower proportion survives
asymptotically if the first weight is negligible relative to total mass.
The index can be real (a moving cutoff) or discrete. -/
theorem event_asymptotic {ι : Type*} {l : Filter ι} (w : ι → ℕ → ℝ) (len : ι → ℕ)
    (hδ : 0 ≤ δ)
    (hp : ∀ᶠ k in atTop, δ * k ≤ (((range k).filter E).card : ℝ))
    (hm : ∀ᶠ j in l, ∀ i ≤ len j, 0 ≤ w j i)
    (hd : ∀ᶠ j in l, ∀ i < len j, w j (i+1) ≤ w j i)
    (hsmall : ∀ η : ℝ, 0 < η → ∀ᶠ j in l, w j 0 ≤ η * ∑ i ∈ range (len j), w j i) :
    ∀ δ' : ℝ, δ' < δ → ∀ᶠ j in l,
      δ' * (∑ i ∈ range (len j), w j i) ≤ ∑ i ∈ (range (len j)).filter E, w j i := by
  intro δ' h'
  obtain ⟨N,hN⟩ := eventually_atTop.mp hp
  have hden : 0 < δ*N+1 := by positivity
  have hη : 0 < (δ-δ')/(δ*N+1) := div_pos (sub_pos.mpr h') hden
  filter_upwards [hm,hd,hsmall _ hη] with j hpos hdec hfirst
  have hs := event_after E hδ (hpos _ le_rfl) hdec hN
  have hi := mul_le_mul_of_nonneg_left hfirst hden.le
  rw [← mul_assoc, mul_div_cancel₀ _ hden.ne'] at hi
  linarith only [hs,hi,hpos 0 (Nat.zero_le _)]

end GrossCrossings.Directional.WeightedPrefix
