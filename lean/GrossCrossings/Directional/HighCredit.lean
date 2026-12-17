import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three bands for the omitted terms of the signed test

The hypotheses on the ordered logarithms come from the partner count
in high-upper-credit.md. The exceptional set of five-factor repetitions,
the analytic sieve and the asymptotic comparison are paper inputs.
The cost estimate below bounds the real logarithms directly.
-/

namespace GrossCrossings.Directional.HighCredit
noncomputable section

def θ : ℝ := 3759 / 10000
def a : ℝ := 18795 / 100000
def z : ℝ := 194643 / 1000000
def b : ℝ := 200003 / 1000000
def d : ℝ := 208031 / 1000000
def c : ℝ := 250003 / 1000000

def weight (s : ℝ) : ℝ :=
  if a < s ∧ s ≤ z then 5 / 9
  else if z < s ∧ s ≤ b then 2 / 3
  else if d < s ∧ s ≤ c then 1 / 3 else 0

theorem nonneg (s : ℝ) : 0 ≤ weight s := by
  unfold weight
  split_ifs <;> norm_num

theorem low {s : ℝ} (h₁ : a < s) (h₂ : s ≤ b) : 5 / 9 ≤ weight s := by
  unfold weight
  by_cases hz : s ≤ z
  · rw [if_pos ⟨h₁, hz⟩]
  · rw [if_neg (fun h => hz h.2), if_pos ⟨lt_of_not_ge hz, h₂⟩]
    norm_num

theorem mid {s : ℝ} (h₁ : z < s) (h₂ : s ≤ b) : weight s = 2 / 3 := by
  unfold weight
  rw [if_neg (fun h => h₁.not_ge h.2), if_pos ⟨h₁, h₂⟩]

theorem high {s : ℝ} (h₁ : d < s) (h₂ : s ≤ c) : weight s = 1 / 3 := by
  have hzd : z ≤ d := by norm_num [z, d]
  have hbd : b ≤ d := by norm_num [b, d]
  unfold weight
  rw [if_neg (fun h => h₁.not_ge (h.2.trans hzd)),
      if_neg (fun h => h₁.not_ge (h.2.trans hbd)), if_pos ⟨h₁, h₂⟩]

/-- The deletion using the largest prime forces the lower endpoint. -/
theorem four_cut {s₁ s₂ s₃ s₄ h t : ℝ}
    (hh : h ≤ 1 / 1000000) (ht : 1 ≤ t) (he : t ≤ 1 + 1 / 1000000)
    (h12 : s₁ ≤ s₂) (h23 : s₂ ≤ s₃) (h34 : s₃ ≤ s₄)
    (hs : s₁ + s₂ + s₃ + s₄ = t)
    (hnear : s₃ ≤ s₁ + 2 * h) (hmax : s₄ ≤ θ * t) :
    d < s₁ ∧ s₃ ≤ c := by
  unfold θ at hmax
  unfold d c
  constructor <;> linarith

/-- At five distinct factors the two close factors lie in the first
two bands. At four losses the same calculation applies to the third. -/
theorem close_cut {u s₁ h t : ℝ}
    (hh : h ≤ 1 / 1000000) (he : t ≤ 1 + 1 / 1000000)
    (hmin : 5 * s₁ ≤ t) (hnear : u ≤ s₁ + 2 * h) : u ≤ b := by
  unfold b
  linarith

/-- If the last factor were also at most d, the sum would be below one. -/
theorem five_cut {s₁ s₂ s₃ s₄ s₅ h t : ℝ}
    (hh : h ≤ 1 / 1000000) (ht : 1 ≤ t) (he : t ≤ 1 + 1 / 1000000)
    (ha : a < s₁) (h12 : s₁ ≤ s₂) (h23 : s₂ ≤ s₃)
    (h34 : s₃ ≤ s₄) (h45 : s₄ ≤ s₅)
    (hs : s₁ + s₂ + s₃ + s₄ + s₅ = t)
    (hnear : s₃ ≤ s₁ + 2 * h) (hz : s₁ ≤ z) :
    d < s₅ ∧ s₅ ≤ c := by
  unfold a at ha
  unfold z at hz
  unfold d c
  constructor <;> linarith

/-- Ordered logarithms of the distinct primes on the costly faces.
The assumptions only encode the available deletions, not their price. -/
inductive Face (h t : ℝ) : ℕ → List ℝ → Prop
  | four {s₁ s₂ s₃ s₄ : ℝ}
      (h12 : s₁ ≤ s₂) (h23 : s₂ ≤ s₃) (h34 : s₃ ≤ s₄)
      (hs : s₁ + s₂ + s₃ + s₄ = t)
      (hnear : s₃ ≤ s₁ + 2 * h) (hmax : s₄ ≤ θ * t) :
      Face h t 3 [s₁, s₂, s₃, s₄]
  | five {D : ℕ} {s₁ s₂ s₃ s₄ s₅ : ℝ}
      (hD : D = 3 ∨ D = 4) (ha : a < s₁)
      (h12 : s₁ ≤ s₂) (h23 : s₂ ≤ s₃) (h34 : s₃ ≤ s₄) (h45 : s₄ ≤ s₅)
      (hs : s₁ + s₂ + s₃ + s₄ + s₅ = t)
      (hnear : s₂ ≤ s₁ + 2 * h) (hall : D = 4 → s₃ ≤ s₁ + 2 * h) :
      Face h t D [s₁, s₂, s₃, s₄, s₅]

theorem face_credit {D : ℕ} {h t : ℝ} {s : List ℝ}
    (hh : h ≤ 1 / 1000000) (ht : 1 ≤ t) (he : t ≤ 1 + 1 / 1000000)
    (hf : Face h t D s) : (D : ℝ) ≤ 2 + (s.map weight).sum := by
  cases hf with
  | @four s₁ s₂ s₃ s₄ h12 h23 h34 hs hnear hmax =>
    obtain ⟨hd, hc⟩ := four_cut hh ht he h12 h23 h34 hs hnear hmax
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, high hd ((h12.trans h23).trans hc),
      high (hd.trans_le h12) (h23.trans hc), high (hd.trans_le (h12.trans h23)) hc]
    linarith only [nonneg s₄]
  | @five D s₁ s₂ s₃ s₄ s₅ hD ha h12 h23 h34 h45 hs hnear hall =>
    have hmin : 5 * s₁ ≤ t := by linarith
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rcases hD with hD | hD
    · have hb := close_cut hh he hmin hnear
      rw [hD, Nat.cast_ofNat]
      linarith only [low ha (h12.trans hb), low (ha.trans_le h12) hb,
        nonneg s₃, nonneg s₄, nonneg s₅]
    · have h3 := hall hD
      have hb := close_cut hh he hmin h3
      rw [hD, Nat.cast_ofNat]
      by_cases hz : s₁ ≤ z
      · obtain ⟨hd, hc⟩ := five_cut hh ht he ha h12 h23 h34 h45 hs h3 hz
        linarith only [low ha ((h12.trans h23).trans hb),
          low (ha.trans_le h12) (h23.trans hb), low (ha.trans_le (h12.trans h23)) hb,
          nonneg s₄, high hd hc]
      · have hz' := lt_of_not_ge hz
        linarith only [mid hz' ((h12.trans h23).trans hb),
          mid (hz'.trans_le h12) (h23.trans hb), mid (hz'.trans_le (h12.trans h23)) hb,
          nonneg s₄, nonneg s₅]

/-- Inequality (1). T is the triple cost, D counts omissions and s
lists the distinct prime logarithms. The face hypothesis is needed
only off the negligible exceptional set established on paper. -/
theorem combined_credit {D T : ℕ} {h t : ℝ} {s : List ℝ}
    (hh : h ≤ 1 / 1000000) (ht : 1 ≤ t) (he : t ≤ 1 + 1 / 1000000)
    (hT : T ≤ 2) (hdisjoint : D ≠ 0 → T = 0)
    (hrough : 0 < T + D → ∀ u ∈ s, a < u)
    (hface : 3 ≤ D → Face h t D s) :
    ((T + D : ℕ) : ℝ) ≤ if ∀ u ∈ s, a < u then 2 + (s.map weight).sum else 0 := by
  split
  · by_cases h : 3 ≤ D
    · rw [hdisjoint (by omega), zero_add]
      exact face_credit hh ht he (hface h)
    · have htd : T + D ≤ 2 := by
        by_cases hz : D = 0
        · omega
        · have hzero := hdisjoint hz
          omega
      have hw : 0 ≤ (s.map weight).sum := by
        induction s with
        | nil => simp
        | cons x xs ih =>
          rw [List.map_cons, List.sum_cons]
          exact add_nonneg (nonneg x) (by apply ih <;> grind)
      exact le_trans (show ((T + D : ℕ) : ℝ) ≤ 2 by exact_mod_cast htd)
        (le_add_of_nonneg_right hw)
  · next h =>
      have hz : T + D = 0 := Nat.eq_zero_of_not_pos (fun hp => h (hrough hp))
      rw [hz, Nat.cast_zero]

def ratio (u v : ℝ) : ℝ := v * (θ - u) / (u * (θ - v))
def band (u v : ℝ) : ℝ := 2 / θ * Real.log (ratio u v)

/-- The three real logarithms are bounded by explicit finite lower
sums for the exponential function. -/
theorem log_bounds :
    Real.log (ratio a z) ≤ 712512 / 10000000 ∧
    Real.log (ratio z b) ≤ 571826 / 10000000 ∧
    Real.log (ratio d c) ≤ 4715057 / 10000000 := by
  refine ⟨?_, ?_, ?_⟩
  · apply (Real.log_le_iff_le_exp (by norm_num [ratio, θ, a, z])).mpr
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num) 6)
    norm_num [ratio, θ, a, z, Finset.sum_range_succ, Nat.factorial]
  · apply (Real.log_le_iff_le_exp (by norm_num [ratio, θ, z, b])).mpr
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num) 5)
    norm_num [ratio, θ, z, b, Finset.sum_range_succ, Nat.factorial]
  · apply (Real.log_le_iff_le_exp (by norm_num [ratio, θ, d, c])).mpr
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
    norm_num [ratio, θ, d, c, Finset.sum_range_succ, Nat.factorial]

def cost : ℝ := 2 / a + 5 / 9 * band a z + 2 / 3 * band z b + 1 / 3 * band d c

theorem selberg_cost : cost < 118908 / 10000 := by
  obtain ⟨h₁, h₂, h₃⟩ := log_bounds
  unfold cost band θ
  change 2 / (18795 / 100000 : ℝ) + _ + _ + _ < _
  linarith only [h₁, h₂, h₃]

/-- The sieve and the signed comparison each have an additional
allowance of 1/20000 of B for their respective o(B) terms. -/
theorem transfer {A B C F I : ℝ} (hb : 0 < B) (ha : 0 ≤ A)
    (hc : C ≤ (cost + 1 / 20000) * B) (hi : 7432 / 100000 ≤ 2 * I)
    (herr : F ≥ A - C - (1 - 2 * I) * B - (1 / 20000 + 1 / 20000) * B) :
    -(12817 / 1000) * B ≤ F := by
  have hcost := mul_le_mul_of_nonneg_right selberg_cost.le hb.le
  have hcredit := mul_le_mul_of_nonneg_right hi hb.le
  linarith only [hb, ha, hc, herr, hcost, hcredit]

end
end GrossCrossings.Directional.HighCredit
