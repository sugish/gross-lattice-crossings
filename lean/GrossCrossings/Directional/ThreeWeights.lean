import GrossCrossings.Directional.ThreeSelector

/-!
# The full finite family of tests in the selection rule

Both sampling laws, all retained prefixes, all integer endpoints and
all curves are present in the same finite sum. The second-moment
estimate (5) of three-selection.md remains an input to the selector.
-/

namespace GrossCrossings.Directional.ThreeWeights

open Finset ThreeSelector

noncomputable section

variable {K r : ℕ}

/-- Index n denotes the positive integer n + 1. -/
def factor (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)^2

theorem factor_pos (n : ℕ) : 0 < factor n := by
  unfold factor
  positivity

theorem factor_eq (n : ℕ) : factor n = 2 * budget n := by
  unfold factor budget
  field_simp

theorem factor_sum (n : ℕ) : ∑ i : Fin n, factor i.val ≤ 2 := by
  rw [Fin.sum_univ_eq_sum_range factor]
  simp_rw [factor_eq]
  rw [← mul_sum]
  have h : ∑ i ∈ range n, budget i ≤ 1 :=
    (budget_sum n).trans (sub_le_self _ (by positivity))
  linarith

/-- The set S may omit any initial or unused prefixes. -/
theorem prefix_sum (S : Finset (Fin (K+1))) :
    ∑ m : ↥S, factor (K - m.val.val) ≤ 2 := by
  rw [sum_coe_sort S (fun m => factor (K - m.val))]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun m _ _ => (factor_pos (K - m.val)).le)).trans ?_
  simp_rw [factor_eq]
  rw [← mul_sum]
  linarith [prefix_budget K]

/-- The left summand represents k = 1,...,r-1. The four right
indices are the two normalized pivots, perfection and strict majority. -/
abbrev Curve (r : ℕ) := Fin (r-1) ⊕ Fin 4

def curveIndex : Curve r → ℕ
  | .inl k => k.val
  | .inr _ => 0

theorem curve_sum (r : ℕ) :
    ∑ u : Curve r, factor (curveIndex u) ≤ 6 := by
  rw [Fintype.sum_sum_type]
  change (∑ k : Fin (r-1), factor k.val) + (∑ _ : Fin 4, factor 0) ≤ 6
  have ht : ∑ _ : Fin 4, factor 0 = 4 := by
    norm_num [sum_const, factor]
  rw [ht]
  linarith [factor_sum (r-1)]

theorem endpoint_sum (K r : ℕ) :
    ∑ t : Fin K × Curve r, factor t.1.val * factor (curveIndex t.2) ≤ 12 := by
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum]
  rw [← sum_mul]
  have h := mul_le_mul (factor_sum K) (curve_sum r)
    (sum_nonneg (fun i _ => (factor_pos (curveIndex i)).le)) (by norm_num)
  exact h.trans (by norm_num)

/-- Two laws, a retained prefix m, an endpoint j = 1,...,K, and
a curve with pivot R(m). Both laws share the same choice of outcome. -/
abbrev Test (S : Finset (Fin (K+1))) (R : Fin (K+1) → ℕ) :=
  Fin 2 × (Σ m : ↥S, Fin K × Curve (R m.val))

variable {S : Finset (Fin (K+1))} {R : Fin (K+1) → ℕ}

/-- The weight in the paper is 1 / ((K-m+1)^2 j^2 b(f)^2). -/
def weight (t : Test S R) : ℝ :=
  factor (K - t.2.1.val.val) *
    (factor t.2.2.1.val * factor (curveIndex t.2.2.2))

theorem weight_pos (t : Test S R) : 0 < weight t :=
  mul_pos (factor_pos _) (mul_pos (factor_pos _) (factor_pos _))

theorem weight_sum (S : Finset (Fin (K+1))) (R : Fin (K+1) → ℕ) :
    ∑ t : Test S R, weight t ≤ 48 := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _ : Fin 2, (24 : ℝ) := by
      refine sum_le_sum fun i _ => ?_
      rw [Fintype.sum_sigma]
      calc
        _ ≤ ∑ m : ↥S, factor (K - m.val.val) * 12 := by
          refine sum_le_sum fun m _ => ?_
          change (∑ y : Fin K × Curve (R m.val), factor (K - m.val.val) *
            (factor y.1.val * factor (curveIndex y.2))) ≤ _
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (endpoint_sum K (R m.val)) (factor_pos _).le
        _ ≤ 24 := by
          rw [← sum_mul]
          linarith [prefix_sum S]
    _ = 48 := by norm_num [sum_const]

def normalized (t : Test S R) : ℝ := weight t * (1 / 48)

theorem normalized_sum (S : Finset (Fin (K+1))) (R : Fin (K+1) → ℕ) :
    ∑ t : Test S R, normalized t ≤ 1 := by
  unfold normalized
  rw [← sum_mul]
  linarith [weight_sum S R]

/-- The factor j (K-m+1) b(f) in (6). -/
def cost (t : Test S R) : ℝ :=
  (((K - t.2.1.val.val : ℕ) : ℝ) + 1) *
  ((t.2.2.1.val : ℝ) + 1) * ((curveIndex t.2.2.2 : ℝ) + 1)

theorem cost_pos (t : Test S R) : 0 < cost t := by
  unfold cost
  positivity

theorem weight_cost (t : Test S R) : weight t * cost t ^ 2 = 1 := by
  unfold weight factor cost
  field_simp

/-- After (5) there is a *single* supported assignment bounding the
error for every law, prefix, endpoint and curve. The parameter v is
the endpoint second moment times the largest site weight. -/
theorem choose_all {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    {E : Test S R → Ω → ℝ} {v : Test S R → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (hw₁ : ∑ ω, w ω = 1)
    (hv : ∀ t, 0 ≤ v t)
    (he : ∀ t, ∑ ω, w ω * (E t ω)^2 ≤ 16 * v t) :
    ∃ ω, 0 < w ω ∧ ∀ t, |E t ω| ≤ 28 * cost t * Real.sqrt (v t) := by
  have hn (t : Test S R) : 0 ≤ normalized t :=
    mul_nonneg (weight_pos t).le (by norm_num)
  obtain ⟨ω, hp, h⟩ := ThreeSelector.choose (c := fun t i => (E t i)^2)
    hw hw₁ (fun t i => sq_nonneg _) hv hn (normalized_sum S R) he
  refine ⟨ω, hp, fun t => ?_⟩
  have hcost := cost_pos t
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (hv t)]
  have he' : weight t * (E t ω)^2 ≤ 768 * v t := by
    have ht := h t
    unfold normalized at ht
    linarith only [ht]
  calc
    _ = cost t ^ 2 * (weight t * (E t ω)^2) := by
      rw [← mul_assoc, mul_comm (cost t ^ 2), weight_cost, one_mul]
    _ ≤ cost t ^ 2 * (768 * v t) := mul_le_mul_of_nonneg_left he' (sq_nonneg _)
    _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg (cost t)) (hv t)]

end

end GrossCrossings.Directional.ThreeWeights
