import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform sampling and conditioning on an atom

Finite probability and limit arguments for Sections 1, 5, 6 and 8 of
`paper/directional/pairs/multiple-atoms.md`. The sample space may
change with the index. The lattice counts and their asymptotics remain
inputs. No assertion about a particular lattice follows without them.
-/

open Filter Topology Finset

namespace GrossCrossings.Directional.MultipleTypical

noncomputable section

section Finite

variable {α : Type*} [Fintype α]

/-- Uniform average over one finite sample. -/
def avg (X : α → ℝ) : ℝ := (∑ a, X a) / (Fintype.card α : ℝ)

/-- Fraction outside the closed ε-neighborhood of u. -/
def exceptional (X : α → ℝ) (u ε : ℝ) : ℝ :=
  avg fun a => if ε < |X a - u| then 1 else 0

/-- The numerator of the total variation distance from uniform. -/
def deficit (X : α → ℝ) : ℝ := avg fun a => max (avg X - X a) 0

/-- For nonnegative X of positive mean this compares the X-weighted law
to the uniform law. See `tv_eq_half_sum_abs` for the probability formula. -/
def tv (X : α → ℝ) : ℝ := deficit X / avg X

theorem exceptional_eq_card (X : α → ℝ) (u ε : ℝ) :
    exceptional X u ε =
      ((univ.filter fun a => ε < |X a - u|).card : ℝ) / (Fintype.card α : ℝ) := by
  simp only [exceptional, avg, sum_boole]

theorem avg_add (X Y : α → ℝ) :
    avg (fun a => X a + Y a) = avg X + avg Y := by
  simp only [avg, sum_add_distrib, add_div]

theorem avg_sub (X Y : α → ℝ) :
    avg (fun a => X a - Y a) = avg X - avg Y := by
  simp only [avg, sum_sub_distrib, sub_div]

theorem avg_mul (t : ℝ) (X : α → ℝ) :
    avg (fun a => t * X a) = t * avg X := by
  simp only [avg, ← mul_sum, mul_div_assoc]

theorem avg_mono {X Y : α → ℝ} (h : ∀ a, X a ≤ Y a) : avg X ≤ avg Y :=
  div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (by positivity)

theorem avg_nonneg {X : α → ℝ} (h : ∀ a, 0 ≤ X a) : 0 ≤ avg X :=
  div_nonneg (sum_nonneg fun a _ => h a) (by positivity)

theorem abs_avg_le (X : α → ℝ) : |avg X| ≤ avg (fun a => |X a|) := by
  rw [avg, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ Fintype.card α from Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

theorem exceptional_nonneg (X : α → ℝ) (u ε : ℝ) : 0 ≤ exceptional X u ε := by
  rw [exceptional_eq_card]
  positivity

/-- Rescaling all weights in a sample leaves its conditional law unchanged. -/
theorem tv_mul {s : ℝ} (hs : 0 < s) (X : α → ℝ) :
    tv (fun a => s * X a) = tv X := by
  have h : ∀ a, max (s * avg X - s * X a) 0 = s * max (avg X - X a) 0 := by
    intro a
    rw [mul_max_of_nonneg _ _ hs.le, mul_sub, mul_zero]
  rw [tv, deficit, avg_mul]
  simp_rw [h]
  rw [avg_mul, mul_div_mul_left _ _ hs.ne']
  rfl

section NonemptySample

variable [Nonempty α]

theorem avg_const (x : ℝ) : avg (fun _ : α => x) = x := by
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [avg, sum_const, card_univ, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hn.ne']

theorem two_deficit (X : α → ℝ) :
    2 * deficit X = avg (fun a => |X a - avg X|) := by
  have h : ∀ a, 2 * max (avg X - X a) 0 =
      |X a - avg X| + (avg X - X a) := by
    intro a
    rcases le_total (X a) (avg X) with ha | ha
    · rw [max_eq_left (sub_nonneg.mpr ha), abs_of_nonpos (sub_nonpos.mpr ha)]
      ring
    · rw [max_eq_right (sub_nonpos.mpr ha), abs_of_nonneg (sub_nonneg.mpr ha)]
      ring
  rw [deficit, ← avg_mul]
  simp_rw [h]
  rw [avg_add, avg_sub, avg_const, sub_self, add_zero]

/-- With nonnegative masses and positive mean, TV is half the sum of
the absolute differences of the two probability vectors. -/
theorem tv_eq_half_sum_abs {X : α → ℝ} (hm : 0 < avg X) :
    tv X = (∑ a, |X a / (∑ b, X b) - 1 / (Fintype.card α : ℝ)|) / 2 := by
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hs : (∑ b, X b) = avg X * (Fintype.card α : ℝ) := by
    rw [avg, div_mul_cancel₀ _ hn.ne']
  have h : ∀ a, |X a / (∑ b, X b) - 1 / (Fintype.card α : ℝ)| =
      |X a - avg X| * (avg X * (Fintype.card α : ℝ))⁻¹ := by
    intro a
    rw [hs, show X a / (avg X * (Fintype.card α : ℝ)) - 1 / (Fintype.card α : ℝ) =
        (X a - avg X) / (avg X * (Fintype.card α : ℝ)) by field_simp,
      abs_div, abs_of_pos (mul_pos hm hn), div_eq_mul_inv]
  simp_rw [h]
  rw [← sum_mul, tv, show deficit X = avg (fun a => |X a - avg X|) / 2 by
    linarith only [two_deficit X]]
  rw [show avg (fun a => |X a - avg X|) =
      (∑ a, |X a - avg X|) / (Fintype.card α : ℝ) from rfl]
  ring

/-- Ratios of uniform expectations give the actual shares of total mass. -/
theorem share_eq_sum (V X : α → ℝ) :
    avg V / avg X = (∑ a, V a) / (∑ a, X a) := by
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  exact div_div_div_cancel_right₀ hn.ne' _ _

/-- The quantitative estimate for the nonshortest branch in (3). -/
theorem tv_le_avg_deviation {V : α → ℝ} (hm : 0 < avg V) (c : ℝ) :
    tv V ≤ avg (fun a => |V a - c|) / avg V := by
  have h₁ := abs_avg_le (fun a => V a - c)
  rw [avg_sub, avg_const] at h₁
  have h₂ := avg_mono fun a => abs_sub_le (V a) c (avg V)
  rw [avg_add, avg_const, abs_sub_comm c (avg V), ← two_deficit] at h₂
  exact div_le_div_of_nonneg_right (by linarith only [h₁, h₂]) hm.le

private theorem clipped_diff {m x u ε : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x)
    (hu : 0 ≤ u) (he : 0 ≤ ε) :
    |max (m - x) 0 - max (m - u) 0| ≤ ε + m * (if ε < |x - u| then 1 else 0) := by
  split_ifs with h
  · rw [mul_one]
    have hx' := max_le (sub_le_self m hx) hm
    have hu' := max_le (sub_le_self m hu) hm
    have hx₀ := le_max_right (m - x) 0
    have hu₀ := le_max_right (m - u) 0
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [mul_zero, add_zero]
    obtain ⟨h₁, h₂⟩ := abs_le.mp (not_lt.mp h)
    have hx' := le_max_left (m - x) 0
    have hu' := le_max_left (m - u) 0
    have hx₀ := le_max_right (m - x) 0
    have hu₀ := le_max_right (m - u) 0
    apply abs_le.mpr
    constructor
    · have : max (m - u) 0 ≤ ε + max (m - x) 0 := max_le (by linarith) (by linarith)
      linarith
    · have : max (m - x) 0 ≤ ε + max (m - u) 0 := max_le (by linarith) (by linarith)
      linarith

/-- Multiply TV by the mean before taking limits. Only an exceptional
probability, never an exceptional first moment, is needed on the right. -/
theorem deficit_error {X : α → ℝ} {u ε : ℝ}
    (hX : ∀ a, 0 ≤ X a) (hu : 0 ≤ u) (he : 0 ≤ ε) :
    |deficit X - max (avg X - u) 0| ≤ ε + avg X * exceptional X u ε := by
  calc
    _ = |avg fun a => max (avg X - X a) 0 - max (avg X - u) 0| := by
          rw [avg_sub, avg_const, deficit]
    _ ≤ _ := abs_avg_le _
    _ ≤ avg (fun a => ε + avg X * (if ε < |X a - u| then 1 else 0)) :=
          avg_mono fun a => clipped_diff (avg_nonneg hX) (hX a) hu he
    _ = _ := by rw [avg_add, avg_const, avg_mul, exceptional]

end NonemptySample

/-- A finite Markov bound for the remainder in the critical decomposition. -/
theorem exceptional_le_avg {X : α → ℝ} {u ε : ℝ} (he : 0 < ε) :
    exceptional X u ε ≤ avg (fun a => |X a - u|) / ε := by
  rw [le_div_iff₀ he, mul_comm, exceptional, ← avg_mul]
  apply avg_mono
  intro a
  split_ifs with h
  · simpa using h.le
  · simp

/-- Subtracting a concentrated remainder leaves a term vanishing in
probability, even if its mean has a strictly positive limit. -/
theorem exceptional_sub (X V : α → ℝ) (x v ε : ℝ) :
    exceptional (fun a => X a - V a) (x - v) ε ≤
      exceptional X x (ε/2) + exceptional V v (ε/2) := by
  rw [exceptional, exceptional, exceptional, ← avg_add]
  apply avg_mono
  intro a
  by_cases hx : ε / 2 < |X a - x|
  · rw [if_pos hx]
    split_ifs <;> norm_num
  by_cases hv : ε / 2 < |V a - v|
  · rw [if_pos hv]
    split_ifs <;> norm_num
  have h : |X a - V a - (x - v)| ≤ ε := by
    rw [show X a - V a - (x - v) = (X a - x) - (V a - v) by ring]
    exact (abs_sub _ _).trans (by linarith only [not_lt.mp hx, not_lt.mp hv])
  rw [if_neg (not_lt.mpr h), if_neg hx, if_neg hv, zero_add]

end Finite

section Limits

variable {ι : Type*} {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
  {l : Filter ι} {X V : ∀ i, Ω i → ℝ} {u v : ℝ}

/-- Convergence in probability on varying finite uniform spaces. The
filter can restrict the index to odd primes. -/
def InProbability (l : Filter ι) (X : ∀ i, Ω i → ℝ) (u : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun i => exceptional (X i) u ε) l (𝓝 0)

theorem InProbability.sub (hX : InProbability l X u) (hV : InProbability l V v) :
    InProbability l (fun i a => X i a - V i a) (u - v) := by
  intro ε he
  have h := (hX _ (half_pos he)).add (hV _ (half_pos he))
  rw [zero_add] at h
  exact squeeze_zero' (Eventually.of_forall fun _ => exceptional_nonneg _ _ _)
    (Eventually.of_forall fun i => exceptional_sub (X i) (V i) u v ε) h

theorem inProbability_of_L1
    (h : Tendsto (fun i => avg (fun a => |V i a - v|)) l (𝓝 0)) :
    InProbability l V v := by
  intro ε he
  have h' := h.div_const ε
  rw [zero_div] at h'
  exact squeeze_zero' (Eventually.of_forall fun _ => exceptional_nonneg _ _ _)
    (Eventually.of_forall fun _ => exceptional_le_avg he) h'

variable [∀ i, Nonempty (Ω i)]

theorem avg_tendsto_of_L1
    (h : Tendsto (fun i => avg (fun a => |V i a - v|)) l (𝓝 0)) :
    Tendsto (fun i => avg (V i)) l (𝓝 v) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ h
  filter_upwards with i
  rw [Real.dist_eq]
  have hi := abs_avg_le (fun a => V i a - v)
  rwa [avg_sub, avg_const] at hi

/-- A typical value may lie strictly below the limiting mean. -/
theorem deficit_tendsto (hx : ∀ i a, 0 ≤ X i a) (hu : 0 ≤ u)
    (hm : Tendsto (fun i => avg (X i)) l (𝓝 v)) (hp : InProbability l X u) :
    Tendsto (fun i => deficit (X i)) l (𝓝 (max (v - u) 0)) := by
  have hc : Tendsto (fun i => max (avg (X i) - u) 0) l (𝓝 (max (v-u) 0)) :=
    (hm.sub tendsto_const_nhds).max tendsto_const_nhds
  rw [Metric.tendsto_nhds]
  intro ε he
  have he' : 0 < ε/3 := by positivity
  have ht := hm.mul (hp _ he')
  rw [mul_zero] at ht
  filter_upwards [Metric.tendsto_nhds.mp hc _ he',
    Metric.tendsto_nhds.mp ht _ he'] with i hi hj
  rw [Real.dist_eq] at hi hj ⊢
  rw [sub_zero] at hj
  have htail := (le_abs_self _).trans_lt hj
  have hb := deficit_error (hx i) hu he'.le
  apply lt_of_le_of_lt (abs_sub_le _ (max (avg (X i) - u) 0) _)
  linarith only [hi, htail, hb]

/-- The total variation limit in Section 8. Only the mean and typical
limits are assumed. No uniform integrability hypothesis is used. -/
theorem tv_tendsto (hx : ∀ i a, 0 ≤ X i a) (hu : 0 ≤ u) (hv : 0 < v)
    (hm : Tendsto (fun i => avg (X i)) l (𝓝 v)) (hp : InProbability l X u) :
    Tendsto (fun i => tv (X i)) l (𝓝 (max (v-u) 0 / v)) :=
  (deficit_tendsto hx hu hm hp).div hm hv.ne'

/-- Use X = L A / log P and V = L (A - w(M)) / log P from the paper.
The assumptions give the two mean shares conditional on sampling an atom
and the total variation limits for all three laws of the multiplier. -/
theorem critical_split {r : ℕ} (hr : 2 ≤ r) (hu : 0 < u)
    (hn : ∀ i a, 0 ≤ V i a) (hsub : ∀ i a, V i a ≤ X i a)
    (hm : Tendsto (fun i => avg (X i)) l (𝓝 ((r : ℝ) * u)))
    (hp : InProbability l X u)
    (hrem : Tendsto (fun i => avg (fun a => |V i a - u|)) l (𝓝 0)) :
    Tendsto (fun i => avg (V i) / avg (X i)) l (𝓝 (1 / (r : ℝ))) ∧
    Tendsto (fun i => avg (fun a => X i a - V i a) / avg (X i)) l
      (𝓝 (1 - 1 / (r : ℝ))) ∧
    Tendsto (fun i => tv (X i)) l (𝓝 (1 - 1 / (r : ℝ))) ∧
    Tendsto (fun i => tv (V i)) l (𝓝 0) ∧
    Tendsto (fun i => tv (fun a => X i a - V i a)) l (𝓝 1) := by
  have hr' : (1 : ℝ) < r := by exact_mod_cast (show 1 < r from hr)
  have hr₀ : 0 < (r : ℝ) := zero_lt_one.trans hr'
  have hc := mul_pos hr₀ hu
  have hw : 0 < (r : ℝ) * u - u := by
    rw [← sub_one_mul]
    exact mul_pos (sub_pos.mpr hr') hu
  have hshare : u / ((r : ℝ) * u) = 1 / (r : ℝ) := by field_simp
  have hrest : ((r : ℝ) * u - u) / ((r : ℝ) * u) = 1 - 1 / (r : ℝ) := by
    rw [sub_div, div_self hc.ne', hshare]
  have hV := avg_tendsto_of_L1 hrem
  have hPV := inProbability_of_L1 hrem
  have hW : Tendsto (fun i => avg (fun a => X i a - V i a)) l
      (𝓝 ((r : ℝ) * u - u)) := by
    simp only [avg_sub]
    exact hm.sub hV
  have hPW : InProbability l (fun i a => X i a - V i a) 0 := by
    simpa only [sub_self] using hp.sub hPV
  have tX := tv_tendsto (fun i a => (hn i a).trans (hsub i a)) hu.le hc hm hp
  have tV := tv_tendsto hn hu.le hu hV hPV
  have tW := tv_tendsto (fun i a => sub_nonneg.mpr (hsub i a)) le_rfl hw hW hPW
  rw [max_eq_left hw.le, hrest] at tX
  rw [sub_self, max_self, zero_div] at tV
  rw [sub_zero, max_eq_left hw.le, div_self hw.ne'] at tW
  refine ⟨?_, ?_, tX, tV, tW⟩
  · rw [← hshare]
    exact hV.div hm hc.ne'
  · rw [← hrest]
    exact hW.div hm hc.ne'

/-- Paper normalization. H = log P, L = P^(r-1), A is the full mass,
W is its selected shortest-label contribution, and c is c_r. The mean
error is from (10)-(11), concentration from Section 4, and the residual
mean absolute error from (2). Both bounds need only hold eventually.
The conclusion uses the original, unscaled masses. -/
theorem critical_from_estimates {r : ℕ} {c K : ℝ} {L H : ι → ℝ}
    {A W : ∀ i, Ω i → ℝ} (hr : 2 ≤ r) (hc : 0 < c)
    (hL : ∀ i, 0 < L i) (hH : ∀ i, 0 < H i) (ht : Tendsto H l atTop)
    (hn : ∀ i a, 0 ≤ W i a) (hw : ∀ i a, W i a ≤ A i a)
    (hm : ∀ᶠ i in l, |L i * avg (A i) - (r : ℝ) * c * H i| ≤ K)
    (hp : InProbability l (fun i a => L i / H i * A i a) c)
    (he : ∀ᶠ i in l, avg (fun a => |L i * (A i a - W i a) - c * H i|) ≤ K) :
    Tendsto (fun i => avg (fun a => A i a - W i a) / avg (A i)) l (𝓝 (1 / (r : ℝ))) ∧
    Tendsto (fun i => avg (W i) / avg (A i)) l (𝓝 (1 - 1 / (r : ℝ))) ∧
    Tendsto (fun i => tv (A i)) l (𝓝 (1 - 1 / (r : ℝ))) ∧
    Tendsto (fun i => tv (fun a => A i a - W i a)) l (𝓝 0) ∧
    Tendsto (fun i => tv (W i)) l (𝓝 1) := by
  have hs (i : ι) := div_pos (hL i) (hH i)
  have hz : Tendsto (fun i => K / H i) l (𝓝 0) := tendsto_const_nhds.div_atTop ht
  have hscale (i : ι) (x y : ℝ) :
      |L i / H i * x - y| = (H i)⁻¹ * |L i * x - y * H i| := by
    have hi := hH i
    rw [show L i / H i * x - y = (L i * x - y * H i) / H i by field_simp,
      abs_div, abs_of_pos hi, div_eq_inv_mul]
  have hm' : Tendsto (fun i => avg (fun a => L i / H i * A i a)) l (𝓝 ((r : ℝ) * c)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hz
    filter_upwards [hm] with i hi
    rw [Real.dist_eq, avg_mul, hscale, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right hi (hH i).le
  have he' : Tendsto
      (fun i => avg (fun a => |L i / H i * (A i a - W i a) - c|)) l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun i => avg_nonneg fun _ => abs_nonneg _) _ hz
    filter_upwards [he] with i hi
    simp_rw [hscale i]
    rw [avg_mul, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right hi (hH i).le
  have h := critical_split hr hc
    (fun i a => mul_nonneg (hs i).le (sub_nonneg.mpr (hw i a)))
    (fun i a => mul_le_mul_of_nonneg_left (sub_le_self _ (hn i a)) (hs i).le) hm' hp he'
  have hd (i : ι) (a : Ω i) :
      L i / H i * A i a - L i / H i * (A i a - W i a) = L i / H i * W i a := by ring
  simp only [hd, fun i => tv_mul (hs i), avg_mul, fun i x y => mul_div_mul_left x y (hs i).ne'] at h
  exact h

end Limits

section Clipped

variable {α : Type*} [Fintype α]

/-- Uniform expectation of a weight truncated at a deterministic height. -/
def clipped (X : α → ℝ) (B : ℝ) : ℝ := avg fun a => min (X a) B

/-- Exceptional probability from a truncated first moment. The short term
W can have a large untruncated mean. -/
theorem exceptional_le_clipped {X W : α → ℝ} {b H ε : ℝ}
    (hn : ∀ a, 0 ≤ W a) (c : ℝ) (hb : 0 < b) (hH : 0 < H) (he : 0 < ε) :
    exceptional (fun a => X a / H) c ε ≤
      (clipped W (b * H) + avg (fun a => |X a - W a - c * H|)) / (min b ε * H) := by
  rw [le_div_iff₀ (mul_pos (lt_min hb he) hH), mul_comm, exceptional, ← avg_mul,
    clipped, ← avg_add]
  apply avg_mono
  intro a
  have hw := hn a
  split_ifs with h
  · rw [mul_one]
    by_cases hwb : b * H ≤ W a
    · rw [min_eq_right hwb]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hH.le).trans
        (le_add_of_nonneg_right (abs_nonneg _))
    · rw [min_eq_left (le_of_not_ge hwb)]
      rw [show X a / H - c = (X a - c * H) / H by field_simp,
        abs_div, abs_of_pos hH, lt_div_iff₀ hH] at h
      have hu : |X a - c * H| ≤ W a + |X a - W a - c * H| := by
        nth_rw 1 [show X a - c * H = W a + (X a - W a - c * H) by ring]
        simpa only [abs_of_nonneg hw] using abs_add_le (W a) (X a - W a - c * H)
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hH.le).trans (h.le.trans hu)
  · rw [mul_zero]
    exact add_nonneg (le_min hw (mul_pos hb hH).le) (abs_nonneg _)

variable [Nonempty α]

theorem tv_overlap {X : α → ℝ} (hm : 0 < avg X) :
    avg X * (1 - tv X) = clipped X (avg X) := by
  have heq (a : α) : min (X a) (avg X) = avg X - max (avg X - X a) 0 := by
    rcases le_total (X a) (avg X) with h | h
    · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h), sub_sub_cancel]
    · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), sub_zero]
  rw [mul_sub, mul_one, tv, ← mul_div_assoc, mul_div_cancel_left₀ _ hm.ne', clipped]
  simp_rw [heq]
  rw [avg_sub, avg_const, deficit]

private theorem min_change (x y a b : ℝ) :
    |min x a - min y b| ≤ |x - y| + |a - b| := by
  have h := abs_le.mp (le_refl |x - y|)
  have k := abs_le.mp (le_refl |a - b|)
  have hx := abs_nonneg (x - y)
  have ha := abs_nonneg (a - b)
  have h₁ : min x a ≤ |x - y| + |a - b| + min y b := by
    rw [add_min]
    exact le_min ((min_le_left _ _).trans (by linarith))
      ((min_le_right _ _).trans (by linarith))
  have h₂ : min y b ≤ |x - y| + |a - b| + min x a := by
    rw [add_min]
    exact le_min ((min_le_left _ _).trans (by linarith))
      ((min_le_right _ _).trans (by linarith))
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

theorem clipped_shift (X W : α → ℝ) (M T B : ℝ) :
    |clipped X M - (T + clipped W B)| ≤
      avg (fun a => |X a - W a - T|) + |M - (T + B)| := by
  calc
    _ = |avg fun a => min (X a) M - (T + min (W a) B)| := by
          rw [avg_sub, avg_add, avg_const, clipped, clipped]
    _ ≤ _ := abs_avg_le _
    _ ≤ avg (fun a => |X a - W a - T| + |M - (T + B)|) := by
          apply avg_mono
          intro a
          rw [add_min, show X a - W a - T = X a - (T + W a) by ring]
          exact min_change _ _ _ _
    _ = _ := by rw [avg_add, avg_const]

theorem tv_clipped_error {X : α → ℝ} (hx : ∀ a, 0 ≤ X a) (hm : 0 < avg X) (M : ℝ) :
    |M * (1 - tv X) - clipped X M| ≤ 2 * |avg X - M| := by
  have hv : 0 ≤ tv X :=
    div_nonneg (avg_nonneg fun _ => le_max_right _ _) hm.le
  have hv' : 0 ≤ 1 - tv X := by
    have hz : 0 ≤ avg X * (1 - tv X) :=
      (tv_overlap hm).symm ▸ (show 0 ≤ clipped X (avg X) from
        avg_nonneg fun a => le_min (hx a) hm.le)
    exact nonneg_of_mul_nonneg_right hz hm
  have h₁ : |M * (1 - tv X) - clipped X (avg X)| ≤ |avg X - M| := by
    rw [← tv_overlap hm, ← sub_mul, abs_mul, abs_of_nonneg hv', abs_sub_comm M (avg X)]
    exact mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ hv)
  have h₂ := clipped_shift X X (avg X) 0 M
  simp only [sub_self, abs_zero, avg_const, zero_add] at h₂
  exact (abs_sub_le _ (clipped X (avg X)) _).trans (by linarith only [h₁, h₂])

/-- The two overlap expansions at criticality, with explicit finite errors.
Use X = L A, W = L w(M), T = c log P, B = (r-1) T, C = c log log P.
It suffices to control the clipped shortest weight at the single height B. -/
theorem critical_overlap_error {X W : α → ℝ} {T B C K : ℝ}
    (hn : ∀ a, 0 ≤ W a) (hw : ∀ a, W a ≤ X a) (hmw : 0 < avg W)
    (hm : |avg X - (T + B)| ≤ K)
    (hclip : |clipped W B - C| ≤ K)
    (he : avg (fun a => |X a - W a - T|) ≤ K) :
    |(T+B) * (1 - tv X) - (T+C)| ≤ 4*K ∧
    |B * (1 - tv W) - C| ≤ 5*K := by
  have hm' : |avg W - B| ≤ 2*K := by
    have h₁ := (abs_avg_le (fun a => X a - W a - T)).trans he
    rw [avg_sub, avg_const, avg_sub] at h₁
    obtain ⟨h₂, h₃⟩ := abs_le.mp h₁
    obtain ⟨h₄, h₅⟩ := abs_le.mp hm
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h₁ := tv_clipped_error (fun a => (hn a).trans (hw a))
    (hmw.trans_le (avg_mono hw)) (T+B)
  have h₂ := clipped_shift X W (T+B) T B
  rw [sub_self, abs_zero, add_zero] at h₂
  have h₃ := tv_clipped_error hn hmw B
  have h₄ := abs_le.mp h₁
  have h₅ := abs_le.mp (h₂.trans he)
  have h₆ := abs_le.mp h₃
  have h₇ := abs_le.mp hclip
  constructor
  · apply abs_le.mpr
    constructor <;> linarith only [hm, h₄, h₅, h₇]
  · apply abs_le.mpr
    constructor <;> linarith only [hm', h₆, h₇]

/-- Finite version of the correction of order log H / H in Section 8.
The inputs are the three bounded errors for the scaled weights. -/
theorem critical_tv_error {X W : α → ℝ} {r : ℕ} {H c K : ℝ}
    (hr : 2 ≤ r) (hc : 0 < c) (hH : 0 < H)
    (hn : ∀ a, 0 ≤ W a) (hw : ∀ a, W a ≤ X a) (hmw : 0 < avg W)
    (hm : |avg X - (r : ℝ) * c * H| ≤ K)
    (hclip : |clipped W (((r : ℝ) - 1) * c * H) - c * Real.log H| ≤ K)
    (he : avg (fun a => |X a - W a - c * H|) ≤ K) :
    |tv X - (1 - 1 / (r : ℝ) - Real.log H / ((r : ℝ) * H))| ≤ 4*K / ((r : ℝ) * c * H) ∧
    |tv W - (1 - Real.log H / (((r : ℝ) - 1) * H))| ≤ 5*K / (((r : ℝ) - 1) * c * H) := by
  have hr' : (1 : ℝ) < r := by exact_mod_cast (show 1 < r from hr)
  have hr₀ := zero_lt_one.trans hr'
  have hr₁ := sub_pos.mpr hr'
  have hadd : c * H + ((r : ℝ) - 1) * c * H = (r : ℝ) * c * H := by ring
  obtain ⟨h₁, h₂⟩ := critical_overlap_error hn hw hmw (by rw [hadd]; exact hm) hclip he
  rw [hadd] at h₁
  constructor
  · rw [show tv X - (1 - 1 / (r : ℝ) - Real.log H / ((r : ℝ) * H)) =
        -((r : ℝ) * c * H * (1 - tv X) - (c * H + c * Real.log H)) / ((r : ℝ) * c * H)
        by field_simp; ring,
      abs_div, abs_neg, abs_of_pos (mul_pos (mul_pos hr₀ hc) hH)]
    exact div_le_div_of_nonneg_right h₁ (by positivity)
  · rw [show tv W - (1 - Real.log H / (((r : ℝ) - 1) * H)) =
        -(((r : ℝ) - 1) * c * H * (1 - tv W) - c * Real.log H) / (((r : ℝ) - 1) * c * H)
        by field_simp; ring,
      abs_div, abs_neg, abs_of_pos (mul_pos (mul_pos hr₁ hc) hH)]
    exact div_le_div_of_nonneg_right h₂ (by positivity)

end Clipped

section ClippedLimits

variable {ι : Type*} {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
  {l : Filter ι} {A W : ∀ i, Ω i → ℝ} {L H : ι → ℝ} {b c K : ℝ}

/-- An alternative to the concentration input of critical_from_estimates.
A single clipped upper bound at b H, with b fixed and positive, suffices.
In particular the full distribution of the shortest label is not needed. -/
theorem typical_of_clipping (hb : 0 < b) (hL : ∀ i, 0 < L i) (hH : ∀ i, 0 < H i)
    (ht : Tendsto H l atTop) (hn : ∀ i a, 0 ≤ W i a)
    (hclip : ∀ᶠ i in l, clipped (fun a => L i * W i a) (b * H i) ≤ c * Real.log (H i) + K)
    (he : ∀ᶠ i in l, avg (fun a => |L i * (A i a - W i a) - c * H i|) ≤ K) :
    InProbability l (fun i a => L i / H i * A i a) c := by
  intro ε hε
  have hd := lt_min hb hε
  have hlog : Tendsto (fun i => Real.log (H i) / H i) l (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have hk : Tendsto (fun i => 2 * K / H i) l (𝓝 0) := tendsto_const_nhds.div_atTop ht
  have hz : Tendsto
      (fun i => (c * Real.log (H i) + 2 * K) / (min b ε * H i)) l (𝓝 0) := by
    have h := ((hlog.const_mul c).add hk).div_const (min b ε)
    rw [mul_zero, zero_add, zero_div] at h
    refine h.congr' ?_
    filter_upwards with i
    ring
  apply squeeze_zero' (Eventually.of_forall fun _ => exceptional_nonneg _ _ _) _ hz
  filter_upwards [hclip, he] with i hi hj
  have hscale (a : Ω i) : L i / H i * A i a = L i * A i a / H i := by ring
  simp_rw [hscale]
  refine (exceptional_le_clipped (fun a => mul_nonneg (hL i).le (hn i a))
    c hb (hH i) hε).trans ?_
  apply div_le_div_of_nonneg_right _ (mul_pos hd (hH i)).le
  rw [show c * Real.log (H i) + 2 * K = c * Real.log (H i) + K + K by ring]
  exact add_le_add hi (by simpa only [mul_sub] using hj)

variable [∀ i, Nonempty (Ω i)]

/-- The full multiplier decomposition from three arithmetic estimates.
No separate convergence-in-probability assumption remains. -/
theorem critical_from_clipping {r : ℕ} (hr : 2 ≤ r) (hc : 0 < c) (hb : 0 < b)
    (hL : ∀ i, 0 < L i) (hH : ∀ i, 0 < H i) (ht : Tendsto H l atTop)
    (hn : ∀ i a, 0 ≤ W i a) (hw : ∀ i a, W i a ≤ A i a)
    (hm : ∀ᶠ i in l, |L i * avg (A i) - (r : ℝ) * c * H i| ≤ K)
    (hclip : ∀ᶠ i in l, clipped (fun a => L i * W i a) (b * H i) ≤ c * Real.log (H i) + K)
    (he : ∀ᶠ i in l, avg (fun a => |L i * (A i a - W i a) - c * H i|) ≤ K) :
    Tendsto (fun i => avg (fun a => A i a - W i a) / avg (A i)) l (𝓝 (1 / (r : ℝ))) ∧
    Tendsto (fun i => avg (W i) / avg (A i)) l (𝓝 (1 - 1 / (r : ℝ))) ∧
    Tendsto (fun i => tv (A i)) l (𝓝 (1 - 1 / (r : ℝ))) ∧
    Tendsto (fun i => tv (fun a => A i a - W i a)) l (𝓝 0) ∧
    Tendsto (fun i => tv (W i)) l (𝓝 1) :=
  critical_from_estimates hr hc hL hH ht hn hw hm
    (typical_of_clipping hb hL hH ht hn hclip he) he

end ClippedLimits

end

end GrossCrossings.Directional.MultipleTypical
