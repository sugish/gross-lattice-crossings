import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The interval property for a normalized logarithmic count

A is any nondecreasing natural count with 1 ≤ A n ≤ n eventually.
Neither a bound on its jumps nor a bound on the downward steps of countU
is needed. All statements concern subsequences of integers tending to infinity.
-/

open Filter Topology Real

namespace GrossCrossings.Directional

noncomputable def countU (A : ℕ → ℕ) (n : ℕ) : ℝ :=
  log ((n:ℝ) / A n) * log (log n) / log n

/-- A ratio inequality used twice, once for each logarithm. -/
private theorem count_log_diff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log y - log x ≤ (y-x)/x := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  rwa [sub_div, div_self hx.ne']

/-- The weight log(log n)/log n is eventually nonincreasing.
We prove the underlying real inequality without differentiation. -/
theorem count_weight_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hh : 1 ≤ log x) :
    log y/y ≤ log x/x := by
  have hy := hx.trans_le hxy
  have h := (le_div_iff₀ hx).mp (count_log_diff hx hy)
  rw [div_le_div_iff₀ hy hx]
  linarith only [h, mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hh)]

variable {A : ℕ → ℕ}

/-- Explicit one-sided step estimate. -/
theorem countU_step (mono : Monotone A) {n : ℕ}
    (hA : 1 ≤ A n ∧ A n ≤ n)
    (hx : 0 < log n) (hh : 1 ≤ log (log n)) :
    countU A (n+1) - countU A n ≤ 1/(n:ℝ) := by
  have hn : (0:ℝ) < n := by
    exact_mod_cast (show 0 < n by omega)
  have hp : (0:ℝ) < (n:ℝ)+1 := by linarith
  have h₀ : (0:ℝ) < A n := by exact_mod_cast (show 0 < A n by omega)
  have h₁ : (A n : ℝ) ≤ n := by exact_mod_cast hA.2
  have hm : (A n : ℝ) ≤ A (n+1) := by exact_mod_cast mono (Nat.le_succ _)
  have hnl := log_le_log hn (show (n:ℝ) ≤ (n:ℝ)+1 by linarith)
  have hy := hx.trans_le hnl
  have hw := count_weight_anti hx hnl hh
  have hpos : 0 ≤ log (log ((n:ℝ)+1)) / log ((n:ℝ)+1) :=
    div_nonneg (by linarith only [hh, log_le_log hx hnl]) hy.le
  have hub : log (log n) / log n ≤ 1 := by
    rw [div_le_iff₀ hx]
    linarith only [log_le_sub_one_of_pos hx]
  have htop : log (((n:ℝ)+1)/A (n+1)) ≤ log ((n:ℝ)/A n) + 1/(n:ℝ) := by
    rw [log_div hp.ne' (h₀.trans_le hm).ne', log_div hn.ne' h₀.ne']
    have h := count_log_diff hn hp
    rw [add_sub_cancel_left] at h
    linarith only [h,log_le_log h₀ hm]
  have hbot : 0 ≤ log ((n:ℝ)/A n) := log_nonneg ((one_le_div h₀).mpr h₁)
  have hfrac : 0 ≤ 1/(n:ℝ) := by positivity
  unfold countU
  rw [Nat.cast_succ, mul_div_assoc, mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_right htop hpos,
    mul_le_mul_of_nonneg_left hw (add_nonneg hbot hfrac),
    mul_le_mul_of_nonneg_left hub hfrac]

theorem countU_eventually_step (mono : Monotone A)
    (bounds : ∀ᶠ n in atTop, 1 ≤ A n ∧ A n ≤ n) :
    ∀ᶠ n in atTop, countU A (n+1) - countU A n ≤ 1/(n:ℝ) := by
  have h : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h' : Tendsto (fun n : ℕ => log (log n)) atTop atTop := tendsto_log_atTop.comp h
  filter_upwards [bounds, h.eventually (eventually_gt_atTop 0),
    h'.eventually (eventually_ge_atTop 1)] with n hn h₀ h₁
  exact countU_step mono hn h₀ h₁

/-- Discrete intermediate values with only an upper bound on upward steps.
If the sequence avoids a ball around x, a sufficiently late term below
x+ε forces every subsequent term to stay at or below x−ε. -/
theorem cluster_between_steps {u : ℕ → ℝ} {a b x : ℝ}
    (step : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, u (n+1) - u n < ε)
    (small : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, u n < a + ε)
    (large : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, b - ε < u n)
    (hx : x ∈ Set.Icc a b) : MapClusterPt x atTop u := by
  rw [mapClusterPt_iff_frequently]
  intro s hs
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hs
  by_contra no
  have avoid : ∀ᶠ n in atTop, u n ∉ s := not_frequently.mp no
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((step ε hε).and avoid)
  obtain ⟨m,hm,hl⟩ := frequently_atTop.mp (small ε hε) N
  have jump (n : ℕ) (hn : N ≤ n) (h : u n < x+ε) : u n ≤ x-ε := by
    by_contra! hbad
    apply (hN n hn).2
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have stays : ∀ n ≥ m, u n ≤ x-ε := by
    intro n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact jump m hm (by linarith only [hl,hx.1])
    | succ n hn ih =>
      exact jump (n+1) (by omega) (by linarith only [ih, (hN n (hm.trans hn)).1,hε])
  obtain ⟨n,hn,hh⟩ := frequently_atTop.mp (large ε hε) m
  linarith only [hx.2,hh,stays n hn]

theorem countU_interval (mono : Monotone A)
    (bounds : ∀ᶠ n in atTop, 1 ≤ A n ∧ A n ≤ n)
    {a b : ℝ}
    (small : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, countU A n < a + ε)
    (large : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, b - ε < countU A n) :
    Set.Icc a b ⊆ {x | MapClusterPt x atTop (countU A)} := by
  intro x hx
  refine cluster_between_steps ?_ small large hx
  intro ε hε
  have ht : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [countU_eventually_step mono bounds, ht.eventually (gt_mem_nhds hε)]
    with n hs he
  exact hs.trans_lt he

theorem countU_bounded_below (bounds : ∀ᶠ n in atTop, 1 ≤ A n ∧ A n ≤ n) :
    IsBoundedUnder (· ≥ ·) atTop (countU A) := by
  have h : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply isBoundedUnder_of_eventually_ge (a := 0)
  filter_upwards [bounds, h.eventually (eventually_ge_atTop 1)] with n hn h₁
  have hpos : (0:ℝ) < A n := by exact_mod_cast (show 0 < A n by omega)
  have hn' : (1:ℝ) ≤ (n:ℝ)/A n := (one_le_div hpos).mpr (by exact_mod_cast hn.2)
  exact div_nonneg (mul_nonneg (log_nonneg hn') (log_nonneg h₁))
    (zero_le_one.trans h₁)

/-- A bound on countU from above suffices for a finite closed interval. -/
theorem countU_liminf_limsup (mono : Monotone A)
    (bounds : ∀ᶠ n in atTop, 1 ≤ A n ∧ A n ≤ n)
    (upper : IsBoundedUnder (· ≤ ·) atTop (countU A)) :
    {x | MapClusterPt x atTop (countU A)} =
      Set.Icc (liminf (countU A) atTop) (limsup (countU A) atTop) := by
  have lower := countU_bounded_below bounds
  apply Set.Subset.antisymm
  · intro x hx
    exact ⟨MapClusterPt.liminf_le hx lower,MapClusterPt.le_limsup hx upper⟩
  · apply countU_interval mono bounds
    · intro ε hε
      exact frequently_lt_of_liminf_lt upper.isCoboundedUnder_ge (lt_add_of_pos_right _ hε)
    · intro ε hε
      exact frequently_lt_of_lt_limsup lower.isCoboundedUnder_le (sub_lt_self _ hε)

/-- If the sequence returns below a fixed height arbitrarily late but
has no eventual upper bound, every real value above its liminf occurs
as a subsequential limit, including the liminf itself. -/
theorem countU_ray (mono : Monotone A)
    (bounds : ∀ᶠ n in atTop, 1 ≤ A n ∧ A n ≤ n)
    (returns : ∃ C : ℝ, ∃ᶠ n in atTop, countU A n ≤ C)
    (unbounded : ¬ IsBoundedUnder (· ≤ ·) atTop (countU A)) :
    {x | MapClusterPt x atTop (countU A)} = Set.Ici (liminf (countU A) atTop) := by
  obtain ⟨_,hret⟩ := returns
  apply Set.Subset.antisymm
  · exact fun _ hx => MapClusterPt.liminf_le hx (countU_bounded_below bounds)
  intro x hx
  refine countU_interval mono bounds ?_ ?_ (show x ∈
    Set.Icc (liminf (countU A) atTop) x from ⟨hx,le_rfl⟩)
  · intro ε hε
    exact frequently_lt_of_liminf_lt (IsCoboundedUnder.of_frequently_le hret)
      (lt_add_of_pos_right _ hε)
  · intro ε _
    exact fun h => unbounded (isBoundedUnder_of_eventually_le (a := x-ε)
      (h.mono fun _ hn => le_of_not_gt hn))

/-- This last alternative is necessary for counts which grow too slowly. -/
theorem countU_no_returns
    (escape : ¬ ∃ C : ℝ, ∃ᶠ n in atTop, countU A n ≤ C) :
    Tendsto (countU A) atTop atTop := by
  rw [tendsto_atTop]
  intro C
  have h : ¬ ∃ᶠ n in atTop, countU A n ≤ C := fun h => escape ⟨C,h⟩
  exact (not_frequently.mp h).mono fun _ hn => le_of_not_ge hn

end GrossCrossings.Directional
