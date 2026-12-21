import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Two subsequences at the same factorial-moment threshold

The functions X and Y can be the normalized order and the moment
for one fixed family of input orders. Existence of good pairs in
arbitrarily late neighborhoods on each side is an input.
-/

open Filter Topology

namespace GrossCrossings.Directional.SignDiagonal

private theorem select (P : ℕ → ℕ → ℕ → Prop)
    (h : ∀ n N : ℕ, ∃ m r : ℕ, N ≤ m ∧ 0 < r ∧ P n m r) :
    ∃ m r : ℕ → ℕ, StrictMono m ∧ (∀ n, 0 < r n) ∧ ∀ n, P n (m n) (r n) := by
  choose M R hM using h
  let a : ℕ → ℕ := Nat.rec 0 fun n t ↦ M n (t+1)
  refine ⟨fun n ↦ a (n+1), fun n ↦ R n (a n + 1), strictMono_nat_of_lt_succ ?_,
    fun n ↦ (hM n (a n + 1)).2.1, fun n ↦ (hM n (a n + 1)).2.2⟩
  intro n
  exact (hM (n+1) (a (n+1) + 1)).1

private theorem limit {z : ℕ → ℝ} {c : ℝ}
    (h : ∀ n, |z n - c| < 1 / ((n : ℝ) + 1)) : Tendsto z atTop (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  have hu : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hu.eventually (gt_mem_nhds he)] with n hn
  rw [Real.dist_eq]
  exact (h n).trans hn

/-- The two subsequences use exactly the same X and Y. The normalized orders
stay strictly on the indicated sides of c and tend to c. -/
theorem two_sides (X Y : ℕ → ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (lower : ∀ d : ℝ, 0 < d → d < c → ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
      ∃ m r : ℕ, N ≤ m ∧ 0 < r ∧ |X m r - d| < ε ∧ |Y m r - 1| < ε)
    (upper : ∀ d : ℝ, c < d → ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
      ∃ m r : ℕ, N ≤ m ∧ 0 < r ∧ |X m r - d| < ε ∧ (N : ℝ) ≤ Y m r) :
    (∃ m r : ℕ → ℕ, StrictMono m ∧ (∀ n, 0 < r n) ∧ (∀ n, X (m n) (r n) < c) ∧
      Tendsto (fun n ↦ X (m n) (r n)) atTop (𝓝 c) ∧
      Tendsto (fun n ↦ Y (m n) (r n)) atTop (𝓝 1)) ∧
    (∃ m r : ℕ → ℕ, StrictMono m ∧ (∀ n, 0 < r n) ∧ (∀ n, c < X (m n) (r n)) ∧
      Tendsto (fun n ↦ X (m n) (r n)) atTop (𝓝 c) ∧
      Tendsto (fun n ↦ Y (m n) (r n)) atTop atTop) := by
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ep (n : ℕ) : 0 < e n := by unfold e; positivity
  constructor
  · have h (n N : ℕ) : ∃ m r : ℕ, N ≤ m ∧ 0 < r ∧ X m r < c ∧
        |X m r - c| < e n ∧ |Y m r - 1| < e n := by
      obtain ⟨d, hd, hdc⟩ := exists_between
        (show max 0 (c - e n / 2) < c from max_lt hc (by linarith [ep n]))
      obtain ⟨hp, hnear⟩ := max_lt_iff.mp hd
      obtain ⟨m, r, hm, hr, hx, hy⟩ :=
        lower d hp hdc (c-d) (by linarith) N
      obtain ⟨ha, hb⟩ := abs_lt.mp hx
      exact ⟨m, r, hm, hr, by linarith, abs_lt.mpr ⟨by linarith, by linarith [ep n]⟩,
        by linarith [ep n]⟩
    obtain ⟨m, r, hm, hr, hmr⟩ := select _ h
    exact ⟨m, r, hm, hr, fun n ↦ (hmr n).1, limit (fun n ↦ (hmr n).2.1),
      limit (fun n ↦ (hmr n).2.2)⟩
  · have h (n N : ℕ) : ∃ m r : ℕ, N ≤ m ∧ 0 < r ∧ c < X m r ∧
        |X m r - c| < e n ∧ (n : ℝ) ≤ Y m r := by
      obtain ⟨m, r, hm, hr, hx, hy⟩ :=
        upper (c+e n/2) (by linarith [ep n]) (e n/2) (by linarith [ep n]) (max n N)
      obtain ⟨ha, hb⟩ := abs_lt.mp hx
      exact ⟨m, r, (le_max_right _ _).trans hm, hr, by linarith,
        abs_lt.mpr ⟨by linarith [ep n], by linarith⟩,
        (Nat.cast_le.mpr (le_max_left n N)).trans hy⟩
    obtain ⟨m, r, hm, hr, hmr⟩ := select _ h
    exact ⟨m, r, hm, hr, fun n ↦ (hmr n).1, limit (fun n ↦ (hmr n).2.1),
      tendsto_atTop_mono (fun n ↦ (hmr n).2.2) tendsto_natCast_atTop_atTop⟩

end GrossCrossings.Directional.SignDiagonal
