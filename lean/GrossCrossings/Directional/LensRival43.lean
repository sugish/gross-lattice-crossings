import GrossCrossings.Directional.LensOrbitCap40

/-! # A pointwise clock for relative separation

The clock runs until time one whenever a competing weight is at least
the current weight. At a point with zero weight every time gives the
same value. Thus the clock itself need not be continuous there. -/

noncomputable section
namespace GrossCrossings.Directional.LensRival43

open LensSphere31 LensNormalize39

variable {n : ℕ}

def weight (z : E n × ℝ) : ℝ := min 1 (max 0 (1 + z.2))

theorem weight_nonneg (z : E n × ℝ) : 0 ≤ weight z :=
  le_min zero_le_one (le_max_left _ _)

theorem weight_le (z : E n × ℝ) : weight z ≤ 1 := min_le_left _ _

theorem continuous_weight : Continuous (weight (n := n)) :=
  continuous_const.min (continuous_const.max (continuous_const.add continuous_snd))

@[simp] theorem weight_south : weight ((0 : E n),-1) = 0 := by
  simp [weight]

theorem weight_pos {z : E n × ℝ} (hz : normSq z = 1) (hne : z ≠ (0,-1)) :
    0 < weight z := by
  unfold normSq at hz
  refine lt_min zero_lt_one (lt_max_of_lt_right ?_)
  by_contra! h
  have he : z.2 = -1 := by nlinarith [sq_nonneg ‖z.1‖]
  exact hne (Prod.ext (norm_eq_zero.mp (by rw [he] at hz; nlinarith)) he)

theorem low {z : E n × ℝ} (h : weight z < 1) : z.2 ≤ 0 := by
  by_contra! he
  exact h.not_ge (le_min le_rfl ((show 1 ≤ 1 + z.2 by linarith).trans (le_max_right _ _)))

def tick (w d : ℝ) : unitInterval :=
  ⟨min 1 (max 0 (d / w)), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

@[simp] theorem tick_zero (w : ℝ) : tick w 0 = 0 := by
  apply Subtype.ext
  simp [tick]

theorem tick_one {w d : ℝ} (hw : 0 < w) (hd : w ≤ d) : tick w d = 1 := by
  apply Subtype.ext
  exact min_eq_left (((one_le_div hw).2 hd).trans (le_max_right _ _))

theorem tick_at {Z : Type*} [TopologicalSpace Z] {w d : Z → ℝ}
    (hw : Continuous w) (hd : Continuous d) {z : Z} (h : 0 < w z) :
    ContinuousAt (fun x => tick (w x) (d x)) z :=
  tendsto_subtype_rng.mpr (continuousAt_const.min (continuousAt_const.max
    (hd.continuousAt.div hw.continuousAt h.ne')))

/-- If one clock has not finished, its rival has finished and had low
initial height, so the latter has reached the south pole. -/
theorem duel (u v : E n × ℝ) (d c : ℝ) (A B : unitInterval → E n × ℝ)
    (hu : normSq u = 1) (hv : normSq v = 1)
    (hd : weight v ≤ d) (hc : weight u ≤ c)
    (hA : u = (0,-1) → ∀ t, A t = (0,-1))
    (hB : v = (0,-1) → ∀ t, B t = (0,-1))
    (ha : u.2 ≤ 0 → A 1 = (0,-1)) (hb : v.2 ≤ 0 → B 1 = (0,-1))
    (he : A 1 = (0,-1) ∨ B 1 = (0,-1)) :
    A (tick (weight u) d) = (0,-1) ∨ B (tick (weight v) c) = (0,-1) := by
  by_cases hx : u = (0,-1)
  · exact .inl (hA hx _)
  by_cases hy : v = (0,-1)
  · exact .inr (hB hy _)
  have h₁ := weight_pos hu hx
  have h₂ := weight_pos hv hy
  rcases le_or_gt (weight u) d with hl | hl
  · rw [tick_one h₁ hl]
    rcases le_or_gt (weight v) c with hr | hr
    · rw [tick_one h₂ hr]
      exact he
    · exact .inl (ha (low ((hc.trans_lt hr).trans_le (weight_le _))))
  · have hvu := hd.trans_lt hl
    rw [tick_one h₂ (hvu.le.trans hc)]
    exact .inr (hb (low (hvu.trans_le (weight_le _))))

#print axioms weight_pos
#print axioms tick_at
#print axioms duel
end GrossCrossings.Directional.LensRival43
