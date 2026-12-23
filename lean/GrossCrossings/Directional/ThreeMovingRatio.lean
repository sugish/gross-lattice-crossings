import GrossCrossings.Directional.ThreeShrinking

/-!
# Conditional laws in a shrinking window

The arithmetic inputs are two relative asymptotics. The conditioning
event is the diagonal rectangle since the minima are ordered. All
variables below range over lengths, not squared lengths.
-/

noncomputable section

namespace GrossCrossings.Directional.ThreeMovingRatio

open Filter GrossCrossings.Directional.ThreeShrinking
open scoped Topology

def rect (x y : ℝ) : ℝ := x ^ 4 * (3 * y ^ 2 - 2 * x ^ 2)

variable {ι : Type*} {l : Filter ι} {A B b : ι → ℝ} {x y z : ℝ}

theorem joint_scale (z b x y : ℝ) :
    joint z (x * b) (y * b) = rect x y * joint z b b := by
  unfold joint rect
  ring

theorem rect_pos (hx : 0 < x) (hxy : x ≤ y) : 0 < rect x y := by
  unfold rect
  exact mul_pos (by positivity) (by nlinarith)

theorem conditioning_pos (hz : 0 < z) (hb : ∀ᶠ i in l, 0 < b i)
    (hB : Tendsto (fun i => B i / joint z (b i) (b i)) l (𝓝 1)) :
    ∀ᶠ i in l, 0 < B i := by
  filter_upwards [hb, hB.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with i hi hbi
  have hj : 0 < joint z (b i) (b i) := by
    unfold joint
    exact div_pos (mul_pos (by positivity) (by nlinarith)) (by positivity)
  change 0 < B i / joint z (b i) (b i) at hbi
  simpa using (lt_div_iff₀ hj).mp hbi

/-- Rectangle law. The identity itself needs no upper restriction on y.
For the conditional probability interpretation take y ≤ 1. -/
theorem rectangle_limit (hx : 0 < x) (hxy : x ≤ y)
    (hz : 0 < z) (hb : ∀ᶠ i in l, 0 < b i)
    (hA : Tendsto (fun i => A i / joint z (x * b i) (y * b i)) l (𝓝 1))
    (hB : Tendsto (fun i => B i / joint z (b i) (b i)) l (𝓝 1)) :
    Tendsto (fun i => A i / B i) l (𝓝 (rect x y)) := by
  have h := (hA.div hB (by norm_num)).mul_const (rect x y)
  rw [div_one, one_mul] at h
  refine h.congr' ?_
  filter_upwards [hb, conditioning_pos hz hb hB] with i hi hbi
  have hj : 0 < joint z (b i) (b i) := by
    unfold joint
    exact div_pos (mul_pos (by positivity) (by nlinarith)) (by positivity)
  have hr := rect_pos hx hxy
  dsimp only [Pi.div_apply]
  rw [joint_scale]
  field_simp

theorem diagonal_limit (hy : 0 < y)
    (hz : 0 < z) (hb : ∀ᶠ i in l, 0 < b i)
    (hA : Tendsto (fun i => A i / joint z (y * b i) (y * b i)) l (𝓝 1))
    (hB : Tendsto (fun i => B i / joint z (b i) (b i)) l (𝓝 1)) :
    Tendsto (fun i => A i / B i) l (𝓝 (y ^ 6)) := by
  rw [show y ^ 6 = rect y y by unfold rect; ring]
  exact rectangle_limit hy le_rfl hz hb hA hB

/-- The limiting area of a strip is bracketed by the two rectangle
differences. The upper rectangle uses the diagonal when x*b exceeds a. -/
theorem strip (x a c : ℝ) :
    rect (x * a) c - rect (x * a) a ≤ x ^ 4 * (c ^ 6 - a ^ 6) ∧
    x ^ 4 * (c ^ 6 - a ^ 6) ≤ rect (x * c) c - rect (x * c) a := by
  have h1 : 0 ≤ x ^ 4 * (c ^ 2 - a ^ 2) ^ 2 * (c ^ 2 + 2 * a ^ 2) := by positivity
  have h2 : 0 ≤ x ^ 4 * (c ^ 2 - a ^ 2) ^ 2 * (2 * c ^ 2 + a ^ 2) := by positivity
  unfold rect
  constructor <;> linarith

theorem beyond_diagonal (u a : ℝ) : rect u a ≤ rect (min u a) a := by
  rcases le_total u a with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    have h1 : 0 ≤ (u ^ 2 - a ^ 2) ^ 2 * (2 * u ^ 2 + a ^ 2) := by positivity
    unfold rect
    linarith

variable {G : ℝ → ι → ℝ}

/-- The rectangle differences sandwich the conditional probability
of a < t/b ≤ c and s/t ≤ x. -/
def Strips (l : Filter ι) (G : ℝ → ι → ℝ) (x : ℝ) : Prop :=
  ∀ a c : ℝ, 0 ≤ a → a < c → c ≤ 1 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in l, rect (x * a) c - rect (x * a) a - ε ≤ G c i - G a i ∧
      G c i - G a i ≤ rect (x * c) c - rect (x * c) a + ε

theorem refine_strips (hs : Strips l G x) (n : ℕ) (a c : ℝ)
    (ha : 0 ≤ a) (hac : a < c) (hc : c ≤ 1) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in l, |G c i - G a i - x ^ 4 * (c ^ 6 - a ^ 6)| ≤
      (1 / 2 : ℝ) ^ n * (6 * x ^ 4 * (c - a) * (c ^ 4 - a ^ 4)) + ε := by
  induction n generalizing a c ε with
  | zero =>
    filter_upwards [hs a c ha hac hc ε he] with i hi
    have hdiff : rect (x*c) c - rect (x*c) a - (rect (x*a) c - rect (x*a) a)
        ≤ 6 * x ^ 4 * (c - a) * (c ^ 4 - a ^ 4) := by
      have hn := mul_nonneg (show 0 ≤ 3 * x ^ 4 * (c - a) * (c ^ 4 - a ^ 4) from
        mul_nonneg (mul_nonneg (by positivity) (by linarith))
          (sub_nonneg.mpr (pow_le_pow_left₀ ha hac.le _))) (show 0 ≤ 2 - (a + c) by linarith)
      unfold rect
      linarith
    rw [pow_zero, one_mul, abs_le]
    obtain ⟨hl, hu⟩ := strip x a c
    constructor <;> linarith
  | succ n ih =>
    have h1 := ih a ((a+c)/2) ha (by linarith) (by linarith) (ε/2) (by linarith)
    have h2 := ih ((a+c)/2) c (by linarith) (by linarith) hc (ε/2) (by linarith)
    filter_upwards [h1, h2] with i hi hj
    rw [abs_le] at hi hj
    rw [abs_le, pow_succ]
    constructor <;> linarith

theorem wedge_limit (hs : Strips l G x) (h0 : ∀ᶠ i in l, G 0 i = 0)
    (hy : 0 < y) (hy' : y ≤ 1) : Tendsto (G y) l (𝓝 (x ^ 4 * y ^ 6)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_const (6 * x ^ 4 * y * y ^ 4)
  rw [zero_mul] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const (show 0 < ε / 2 by linarith)).exists
  filter_upwards [h0, refine_strips hs n 0 y le_rfl hy hy' (ε/2) (by linarith)] with i hi hj
  norm_num [hi] at hj
  rw [Real.dist_eq]
  linarith

/-- F is the conditional rectangle CDF of (s/b,t/b). G is the conditional
probability of s/t ≤ x and t/b ≤ y, with x fixed and y varying.
The two inequalities in hcut are elementary inclusions on the strip
a < t/b ≤ c. On its upper side, ordering s ≤ t clips the corner at a. -/
theorem conditional_ratio_limit {F : ℝ → ℝ → ι → ℝ} (hx : 0 < x) (hx' : x ≤ 1)
    (hy : 0 < y) (hy' : y ≤ 1) (h0 : ∀ᶠ i in l, G 0 i = 0)
    (hrect : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      Tendsto (F u v) l (𝓝 (rect u v)))
    (hcut : ∀ a c : ℝ, 0 ≤ a → a < c → c ≤ 1 →
      ∀ᶠ i in l, F (x * a) c i - F (x * a) a i ≤ G c i - G a i ∧
        G c i - G a i ≤ F (x * c) c i - F (min (x * c) a) a i) :
    Tendsto (G y) l (𝓝 (x ^ 4 * y ^ 6)) := by
  refine wedge_limit ?_ h0 hy hy'
  intro a c ha hac hc ε he
  have hc' := ha.trans hac.le
  have hxa : x * a ≤ a := mul_le_of_le_one_left ha hx'
  have hxc : x * c ≤ c := mul_le_of_le_one_left hc' hx'
  have hl := (hrect (x*a) c (by positivity) (hxa.trans hac.le) hc).sub
    (hrect (x*a) a (by positivity) hxa (hac.le.trans hc))
  have hu := (hrect (x*c) c (by positivity) hxc hc).sub
    (hrect (min (x*c) a) a (le_min (by positivity) ha) (min_le_right ..) (hac.le.trans hc))
  filter_upwards [hcut a c ha hac hc, hl.eventually_const_le (sub_lt_self _ he),
    hu.eventually_le_const (lt_add_of_pos_right _ he)] with i hi hli hui
  exact ⟨hli.trans hi.1, hi.2.trans (hui.trans
    (add_le_add_left (sub_le_sub_left (beyond_diagonal (x*c) a) _) _))⟩

/-- Joint conditional limit directly from the shrinking probabilities.
R u v i is the unconditioned probability of s ≤ u*b and t ≤ v*b.
G v i is already normalized by B i. The edge hypotheses apply to
strictly positive minima. No uniform convergence in u or v is required. -/
theorem ratio_from_relative {R : ℝ → ℝ → ι → ℝ}
    (hx : 0 < x) (hx' : x ≤ 1) (hy : 0 < y) (hy' : y ≤ 1)
    (hz : 0 < z) (hb : ∀ᶠ i in l, 0 < b i)
    (hB : Tendsto (fun i => B i / joint z (b i) (b i)) l (𝓝 1))
    (hR : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ 1 →
      Tendsto (fun i => R u v i / joint z (u * b i) (v * b i)) l (𝓝 1))
    (hR0 : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → ∀ᶠ i in l, R 0 v i = 0)
    (h0 : ∀ᶠ i in l, G 0 i = 0)
    (hcut : ∀ a c : ℝ, 0 ≤ a → a < c → c ≤ 1 →
      ∀ᶠ i in l, R (x*a) c i / B i - R (x*a) a i / B i ≤ G c i - G a i ∧
        G c i - G a i ≤ R (x*c) c i / B i - R (min (x*c) a) a i / B i) :
    Tendsto (G y) l (𝓝 (x ^ 4 * y ^ 6)) := by
  refine conditional_ratio_limit (F := fun u v i => R u v i / B i) hx hx' hy hy' h0 ?_ hcut
  intro u v hu huv hv
  rcases hu.eq_or_lt with h | h
  · subst u
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hR0 v huv hv] with i hi
    simp [rect, hi]
  · exact rectangle_limit h huv hz hb (hR u v h huv hv) hB

end GrossCrossings.Directional.ThreeMovingRatio
