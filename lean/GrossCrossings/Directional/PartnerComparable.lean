import GrossCrossings.Directional.PartnerScaleProbability
import GrossCrossings.Directional.PartnerIncidence

/-!
# Stability of the partner transition under comparable scale changes

Multiplicative constants need not converge. We prove uniform control over
the entire compact interval of scale factors by a finite induction. The
assumption on the canonical scale is pointwise in the fixed endpoints.
-/

open Filter Finset
open scoped Topology

namespace GrossCrossings.Directional.PartnerComparable
open PartnerScale PartnerIncidence

/-- Interval inclusion is enough, with the same strict left endpoint
and closed right endpoint in both counts. -/
theorem count_mono {a b A B x y : ℝ} (hl : A*y ≤ a*x) (hu : b*x ≤ B*y)
    (s : Finset ℕ) (m : ℕ → ℕ) {D j : ℕ} (hD : 0 < D) :
    K s m a b x D j ≤ K s m A B y D j := by
  refine sum_le_sum fun E _ => Nat.mul_le_mul_left _ (card_le_card ?_)
  intro n hn
  obtain ⟨hc,hn₁,hn₂⟩ := (mem_numerators hD).mp hn
  exact (mem_numerators hD).mpr ⟨hc,hl.trans_lt hn₁,hn₂.trans hu⟩

theorem probability_mono {a b A B x y : ℝ} (hl : A*y ≤ a*x) (hu : b*x ≤ B*y)
    (s : Finset ℕ) (m : ℕ → ℕ) (w : ℕ → ℕ → ℝ)
    (hw : ∀ D ∈ s, ∀ j ∈ range D, 0 ≤ w D j) :
    probability s (K s m a b x) w ≤ probability s (K s m A B y) w := by
  have ht : 0 ≤ total s w := sum_nonneg fun D hD => sum_nonneg (hw D hD)
  refine div_le_div_of_nonneg_right (sum_le_sum fun D hD => sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left ?_ (hw D hD j hj)) ht
  have hd : 0 < D := (Nat.zero_le _).trans_lt (mem_range.mp hj)
  have hk := count_mono hl hu s m (j := j) hd
  split_ifs <;> first | exact le_rfl | exact zero_le_one | omega

variable (s : ℝ → Finset ℕ) (m : ℝ → ℕ → ℕ) (w : ℝ → ℕ → ℕ → ℝ)
    {η p c C a b : ℝ}

/-- With fixed endpoints u,v the limiting statement need only be known
separately for each u,v. The conclusion is uniform in the scale x. -/
theorem eventually_lower (hc : 0 < c) (ha : 0 < a) (hab : a < b)
    (hw : ∀ᶠ R in atTop, ∀ D ∈ s R, ∀ j ∈ range D, 0 ≤ w R D j)
    (hfixed : ∀ u v : ℝ, 0 < u → u < v →
      Tendsto (fun R => probability (s R) (K (s R) (m R) u v (X η R)) (w R)) atTop (𝓝 p))
    (C : ℝ) {z : ℝ} (hz : z < p) :
    ∀ᶠ R in atTop, ∀ x : ℝ, c * X η R ≤ x → x ≤ C * X η R →
      z < probability (s R) (K (s R) (m R) a b x) (w R) := by
  let δ := (b-a)*c/(2*a)
  have hd : 0 < δ := div_pos (mul_pos (sub_pos.mpr hab) hc) (by positivity)
  have he : 2*a*δ = (b-a)*c := by unfold δ; field_simp
  have hb := ha.trans hab
  let t (n : ℕ) := c + n*δ
  have steps (n : ℕ) : ∀ᶠ R in atTop, ∀ x : ℝ, c * X η R ≤ x → x ≤ t n * X η R →
      z < probability (s R) (K (s R) (m R) a b x) (w R) := by
    induction n with
    | zero =>
      have hh := (hfixed (a*c) (b*c) (mul_pos ha hc)
        (mul_lt_mul_of_pos_right hab hc)).eventually (lt_mem_nhds hz)
      filter_upwards [hw,hh] with R hwr hr
      intro x hx hu
      have htx : x ≤ c * X η R := by simpa [t] using hu
      refine lt_of_lt_of_le hr (probability_mono ?_ ?_ _ _ _ hwr)
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left htx ha.le
      · rw [mul_assoc b]
        exact mul_le_mul_of_nonneg_left hx hb.le
    | succ n ih =>
      have hstep : t (n+1) = t n + δ := by unfold t; push_cast; ring
      have htc : c ≤ t n := le_add_of_nonneg_right (by positivity)
      have hlt : a*t (n+1) < b*t n := by
        rw [hstep]
        linarith only [he, mul_le_mul_of_nonneg_left htc (sub_pos.mpr hab).le,
          mul_pos (sub_pos.mpr hab) hc]
      have ht' : 0 < t (n+1) := by rw [hstep]; exact add_pos (hc.trans_le htc) hd
      have hh := (hfixed _ _ (mul_pos ha ht') hlt).eventually (lt_mem_nhds hz)
      filter_upwards [hw,ih,hh] with R hwr hprev hr
      intro x hx hu
      rcases le_total x (t n * X η R) with h|h
      · exact hprev x hx h
      refine lt_of_lt_of_le hr (probability_mono ?_ ?_ _ _ _ hwr)
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hu ha.le
      · rw [mul_assoc b]
        exact mul_le_mul_of_nonneg_left h hb.le
  obtain ⟨n,hn⟩ := exists_nat_gt ((C-c)/δ)
  have hct : C ≤ t n := by
    unfold t
    linarith only [(div_lt_iff₀ hd).mp hn]
  filter_upwards [steps n, eventually_gt_atTop (0:ℝ)] with R hr hR
  intro x hx hu
  exact hr x hx (hu.trans (mul_le_mul_of_nonneg_right hct (by unfold X; positivity)))

/-- Comparable-window transfer for every common limit p. In particular this
applies to both p = 0 and p = 1, with no hypothesis that x/X converges. -/
theorem comparable (hc : 0 < c) (ha : 0 < a) (hab : a < b)
    (hw : ∀ᶠ R in atTop, ∀ D ∈ s R, ∀ j ∈ range D, 0 ≤ w R D j)
    (hfixed : ∀ u v : ℝ, 0 < u → u < v →
      Tendsto (fun R => probability (s R) (K (s R) (m R) u v (X η R)) (w R)) atTop (𝓝 p))
    {x : ℝ → ℝ} (hx : ∀ᶠ R in atTop, c * X η R ≤ x R ∧ x R ≤ C * X η R) :
    Tendsto (fun R => probability (s R) (K (s R) (m R) a b (x R)) (w R)) atTop (𝓝 p) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro z hz
    filter_upwards [eventually_lower s m w hc ha hab hw hfixed C hz,hx] with R hr h
    exact hr _ h.1 h.2
  · intro z hz
    have hb := ha.trans hab
    have hu : a*c < b*max c C := (mul_lt_mul_of_pos_right hab hc).trans_le
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb.le)
    have hh := (hfixed _ _ (mul_pos ha hc) hu).eventually (gt_mem_nhds hz)
    filter_upwards [hw,hh,hx,eventually_gt_atTop (0:ℝ)] with R hwr hr h hR
    refine lt_of_le_of_lt (probability_mono ?_ ?_ _ _ _ hwr) hr
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h.1 ha.le
    · rw [mul_assoc b]
      exact mul_le_mul_of_nonneg_left (h.2.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by unfold X; positivity))) hb.le

end GrossCrossings.Directional.PartnerComparable
