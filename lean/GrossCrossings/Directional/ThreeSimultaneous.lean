import GrossCrossings.Directional.ThreeDelta
import GrossCrossings.Directional.ThreeWeights
import GrossCrossings.Directional.ThreePrefix

/-!
# One assignment for both laws and every prefix, test curve and radius

The reference measure is the product of the menu laws. The two sampling
laws on sites may assign different weights to the same curves. The proof
uses the centered maximal theorem on the whole real interval for each test.
-/

namespace GrossCrossings.Directional.ThreeSimultaneous

open Finset ThreeSymm ThreeDelta ThreeWeights

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)]

/-- The error on the entire interval, before sampling an assignment. -/
def errorSq (j : ℝ) (p : ∀ i, Ω i → ℝ) (w : ι → ℝ)
    (f : ∀ i, Ω i → ℝ → ℝ) (x : ∀ i, Ω i) : ℝ :=
  sSup ((fun t => |delta p w f x t| ^ 2) '' Set.Icc 0 j)

omit [DecidableEq ι] in
/-- Every time in the interval is covered by the same squared error. -/
theorem time_le {j t : ℝ} (ht : t ∈ Set.Icc 0 j)
    (p : ∀ i, Ω i → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (f : ∀ i, Ω i → ℝ → ℝ)
    (hf : ∀ i a, MonotoneOn (f i a) (Set.Icc 0 j))
    (h0 : ∀ i a s, s ∈ Set.Icc 0 j → 0 ≤ f i a s) (x : ∀ i, Ω i) :
    (delta p w f x t) ^ 2 ≤ errorSq j p w f x := by
  let J := Set.Icc 0 j
  let b : ↥J := ⟨j, ht.1.trans ht.2, le_rfl⟩
  let g (i : ι) (a : Ω i) (s : ↥J) := f i a s.val
  have hb := endpoint_bound (Set.univ : Set ↥J) b p hp w hw g
    (fun s _ => s.property.2) (fun i a s u hsu => hf i a s.property u.property hsu)
    (fun i a s => h0 i a s.val s.property) x
  have h : BddAbove ((fun s => |delta p w f x s| ^ 2) '' J) := by
    apply hb.mono
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨⟨s, hs⟩, Set.mem_univ _, rfl⟩
  apply le_csSup h
  exact ⟨t, ht, sq_abs _⟩

variable {K : ℕ} {S : Finset (Fin (K + 1))} {R : Fin (K + 1) → ℕ}

/-- A curve at a given prefix uses the same menu under both site laws,
regardless of how many endpoints are tested. -/
abbrev Curves (S : Finset (Fin (K + 1))) (R : Fin (K + 1) → ℕ) (Ω : ι → Type*) :=
  ∀ m : ↥S, Curve (R m.val) → ∀ i, Ω i → ℝ → ℝ

def radius (t : Test S R) : ℝ := (t.2.2.1.val : ℝ) + 1

theorem radius_nonneg (t : Test S R) : 0 ≤ radius t := by
  unfold radius
  positivity

theorem radius_le (t : Test S R) : radius t ≤ K := by
  unfold radius
  exact_mod_cast Nat.succ_le_of_lt t.2.2.1.isLt

/-- Largest allowed site weight times the weighted endpoint second moment. -/
def variance (p : ∀ i, Ω i → ℝ) (w : Fin 2 → ι → ℝ) (W : Fin 2 → ℝ)
    (f : Curves S R Ω) (t : Test S R) : ℝ :=
  W t.1 * ∑ i, w t.1 i * ∑ a, p i a * f t.2.1 t.2.2.2 i a (radius t) ^ 2

def peak (p : ∀ i, Ω i → ℝ) (w : Fin 2 → ι → ℝ)
    (f : Curves S R Ω) (t : Test S R) (x : ∀ i, Ω i) : ℝ :=
  Real.sqrt (errorSq (radius t) p (w t.1) (f t.2.1 t.2.2.2) x)

variable {p : ∀ i, Ω i → ℝ} {w : Fin 2 → ι → ℝ} {W : Fin 2 → ℝ}
    {f : Curves S R Ω}
    (hp : ∀ i a, 0 ≤ p i a) (h1 : ∀ i, ∑ a, p i a = 1)
    (hw : ∀ l i, 0 ≤ w l i) (hW : ∀ l i, w l i ≤ W l)
    (hW0 : ∀ l, 0 ≤ W l)
    (hf : ∀ m u i a, MonotoneOn (f m u i a) (Set.Icc 0 (K : ℝ)))
    (h0 : ∀ m u i a s, s ∈ Set.Icc 0 (K : ℝ) → 0 ≤ f m u i a s)

omit [DecidableEq ι] in
include hp hw hW0 in
theorem variance_nonneg (t : Test S R) : 0 ≤ variance p w W f t :=
  mul_nonneg (hW0 _) (sum_nonneg fun i _ => mul_nonneg (hw _ i)
    (sum_nonneg fun a _ => mul_nonneg (hp i a) (sq_nonneg _)))

omit [DecidableEq ι] in
include hp hw hf h0 in
theorem pointwise (t : Test S R) (x : ∀ i, Ω i) {s : ℝ} (hs : s ∈ Set.Icc 0 (radius t)) :
    (delta p (w t.1) (f t.2.1 t.2.2.2) x s) ^ 2 ≤
      errorSq (radius t) p (w t.1) (f t.2.1 t.2.2.2) x := by
  have hsub : Set.Icc 0 (radius t) ⊆ Set.Icc 0 (K : ℝ) := fun _ hs =>
    ⟨hs.1, hs.2.trans (radius_le t)⟩
  exact time_le hs p hp (w t.1) (hw t.1) (f t.2.1 t.2.2.2)
    (fun i a => (hf _ _ i a).mono hsub) (fun i a y hy => h0 _ _ i a y (hsub hy)) x

omit [DecidableEq ι] in
include hp hw hf h0 in
theorem peak_sq (t : Test S R) (x : ∀ i, Ω i) :
    peak p w f t x ^ 2 = errorSq (radius t) p (w t.1) (f t.2.1 t.2.2.2) x := by
  apply Real.sq_sqrt
  exact le_trans (sq_nonneg _) (pointwise hp hw hf h0 t x
    (s := 0) ⟨le_rfl, radius_nonneg t⟩)

include hp h1 hw hW hf h0 in
/-- The mean bound is a conclusion for every test, including zero budgets. -/
theorem mean_peak (t : Test S R) :
    (∑ x, mass p x * (peak p w f t x) ^ 2) ≤ 16 * variance p w W f t := by
  simp_rw [peak_sq hp hw hf h0]
  have hsub : Set.Icc 0 (radius t) ⊆ Set.Icc 0 (K : ℝ) := fun _ hs =>
    ⟨hs.1, hs.2.trans (radius_le t)⟩
  rw [variance, ← mul_assoc]
  exact maximal_Icc _ (radius_nonneg t) p hp h1 (w t.1) (W t.1) (hw t.1) (hW t.1)
    (f t.2.1 t.2.2.2) (fun i a => (hf _ _ i a).mono hsub)
    (fun i a y hy => h0 _ _ i a y (hsub hy))

/-- A single assignment covers every real argument of every test. -/
def Good (p : ∀ i, Ω i → ℝ) (w : Fin 2 → ι → ℝ) (W : Fin 2 → ℝ)
    (f : Curves S R Ω) (x : ∀ i, Ω i) : Prop :=
  ∀ t : Test S R, ∀ s ∈ Set.Icc 0 (radius t),
    |delta p (w t.1) (f t.2.1 t.2.2.2) x s| ≤ 28 * cost t * Real.sqrt (variance p w W f t)

omit [DecidableEq ι] in
include hp hw hf h0 in
private theorem good_of_peak {x : ∀ i, Ω i}
    (h : ∀ t : Test S R, |peak p w f t x| ≤ 28 * cost t * Real.sqrt (variance p w W f t)) :
    Good p w W f x := by
  intro t s hs
  apply le_trans _ (h t)
  exact sq_le_sq.mp ((pointwise hp hw hf h0 t x hs).trans_eq (peak_sq hp hw hf h0 t x).symm)

include hp h1 hw hW hW0 hf h0 in
/-- Equation (6) simultaneously for both laws, every retained prefix,
each low or distinguished curve and all radii in each interval. -/
theorem choose : ∃ x, 0 < mass p x ∧ Good p w W f x := by
  obtain ⟨x, hx, h⟩ := choose_all (w := mass p) (E := peak p w f) (v := variance p w W f)
    (fun x => prod_nonneg (fun i _ => hp i (x i))) (mass_sum p h1)
    (variance_nonneg hp hw hW0) (mean_peak hp h1 hw hW hf h0)
  exact ⟨x, hx, good_of_peak hp hw hf h0 h⟩

/-- The joint objective on assignments. Zero budgets give zero summands. -/
def objective (p : ∀ i, Ω i → ℝ) (w : Fin 2 → ι → ℝ) (W : Fin 2 → ℝ)
    (f : Curves S R Ω) : (∀ i, Ω i) → ℝ :=
  ThreePrefix.objective normalized (variance p w W f) (peak p w f)

include hp h1 hw hW hW0 hf h0 in
/-- Any minimizer on the positive support works. The same holds with
arbitrary tie breaking, even when some endpoint moments are zero. -/
theorem of_minimum {x : ∀ i, Ω i} (hx : 0 < mass p x)
    (hmin : ∀ y, 0 < mass p y → objective p w W f x ≤ objective p w W f y) :
    Good p w W f x := by
  have h := ThreePrefix.bounds_of_minimum (w := mass p) (E := peak p w f)
    (b := variance p w W f) (α := normalized)
    (fun y => prod_nonneg (fun i _ => hp i (y i))) (mass_sum p h1)
    (variance_nonneg hp hw hW0) (fun t => mul_nonneg (weight_pos t).le (by norm_num))
    (normalized_sum S R) (mean_peak hp h1 hw hW hf h0) hx hmin
  apply good_of_peak hp hw hf h0
  intro t
  have hv := variance_nonneg (f := f) hp hw hW0 t
  have hc := cost_pos t
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt hv]
  have he : weight t * (peak p w f t x)^2 ≤ 768 * variance p w W f t := by
    have ht := h t
    unfold normalized at ht
    linarith only [ht]
  calc
    _ = cost t ^ 2 * (weight t * (peak p w f t x)^2) := by
      rw [← mul_assoc, mul_comm (cost t ^ 2), weight_cost, one_mul]
    _ ≤ cost t ^ 2 * (768 * variance p w W f t) := mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg (cost t)) hv]

include hp h1 hw hW hW0 hf h0 in
/-- Existence together with the exact deterministic minimization rule. -/
theorem choose_minimum :
    ∃ x, 0 < mass p x ∧
      (∀ y, 0 < mass p y → objective p w W f x ≤ objective p w W f y) ∧
      Good p w W f x := by
  obtain ⟨x, hx, hm⟩ := ThreePrefix.exists_minimum (w := mass p)
    (fun y => prod_nonneg (fun i _ => hp i (y i))) (mass_sum p h1) (objective p w W f)
  exact ⟨x, hx, hm, of_minimum hp h1 hw hW hW0 hf h0 hx hm⟩

end

end GrossCrossings.Directional.ThreeSimultaneous
