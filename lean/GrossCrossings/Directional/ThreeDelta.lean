import GrossCrossings.Directional.ThreeSymm
import GrossCrossings.Directional.ThreeCurves

/-!
# Centered maximal second moments for independent finite menus

The symmetrization estimate contributes a factor of four and the signed
maximal estimate contributes another four. We retain the endpoint second
moments of the individual curves, even if the endpoint is usually zero.
-/

namespace GrossCrossings.Directional.ThreeDelta

open Finset ThreeSymm ThreeCurves

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] {α : Type*}

/-- Centering at each site gives the same curve as centering the whole total. -/
def delta (p : ∀ i, Ω i → ℝ) (w : ι → ℝ) (f : ∀ i, Ω i → α → ℝ)
    (x : ∀ i, Ω i) (t : α) : ℝ :=
  ∑ i, w i * (f i (x i) t - ∑ a, p i a * f i a t)

private theorem center (p : ∀ i, Ω i → ℝ) (h1 : ∀ i, ∑ a, p i a = 1)
    (w : ι → ℝ) (f : ∀ i, Ω i → α → ℝ) (T : Finset α) (x : ∀ i, Ω i) :
    let F : ∀ i, Ω i → ↥T → ℝ := fun i a t => w i * f i a t.val
    total F x - ∑ y, mass p y • total F y = fun t : ↥T => delta p w f x t.val := by
  intro F
  rw [mean_total p h1 F]
  funext t
  simp only [total, F, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, delta,
    mul_sub, sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intros
  ring

omit [DecidableEq ι] [∀ i, Fintype (Ω i)] in
private theorem sign_curve (w : ι → ℝ) (f : ∀ i, Ω i → α → ℝ)
    (T : Finset α) (σ : ι → Bool) (x : ∀ i, Ω i) :
    signed (fun i a (t : ↥T) => w i * f i a t.val) σ x =
      fun t : ↥T => ∑ i, (if σ i then w i else -w i) * f i (x i) t.val := by
  funext t
  rw [signed, Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  cases σ i <;> simp

private theorem endpoint (p : ∀ i, Ω i → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (h1 : ∀ i, ∑ a, p i a = 1) (w : ι → ℝ) (v : ∀ i, Ω i → ℝ)
    (A : (ι → Bool) → (∀ i, Ω i) → ℝ)
    (h : ∀ x, ((∑ σ, A σ x) / Fintype.card (ι → Bool)) ≤
      4 * ∑ i, w i ^ 2 * v i (x i) ^ 2) :
    4 * ((∑ σ, ∑ x, mass p x * A σ x) / Fintype.card (ι → Bool)) ≤
      16 * ∑ i, w i ^ 2 * ∑ a, p i a * v i a ^ 2 := by
  have hex : ((∑ σ, ∑ x, mass p x * A σ x) / Fintype.card (ι → Bool)) =
      ∑ x, mass p x * ((∑ σ, A σ x) / Fintype.card (ι → Bool)) := by
    rw [sum_comm, div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro x _
    rw [← mul_sum, div_eq_mul_inv, mul_assoc]
  have hm := mean_total p h1 (fun i a => w i ^ 2 * v i a ^ 2)
  simp only [total, smul_eq_mul] at hm
  rw [hex]
  calc
    _ ≤ 4 * ∑ x, mass p x * (4 * ∑ i, w i ^ 2 * v i (x i) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (h x) (prod_nonneg (fun i _ => hp i (x i)))
    _ = 16 * ∑ x, mass p x * ∑ i, w i ^ 2 * v i (x i) ^ 2 := by
      rw [mul_sum, mul_sum (a := (16 : ℝ))]
      apply sum_congr rfl
      intros
      ring
    _ = _ := by
      rw [hm]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intros
      ring

private theorem norm_maxAbs (T : Finset α) (g : α → ℝ) :
    ‖fun t : ↥T => g t.val‖ = maxAbs T g := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (maxAbs_nonneg T g)]
    intro t
    rw [Real.norm_eq_abs]
    exact (maxAbs_le_iff (maxAbs_nonneg T g)).mp le_rfl t.val t.property
  · rw [maxAbs_le_iff (norm_nonneg _)]
    intro t ht
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fun s : ↥T => g s.val) (⟨t, ht⟩ : ↥T)

variable [LinearOrder α]

/-- Keep the exact squares of the weights before extracting their maximum. -/
theorem maximal_sq (T : Finset α) (j : α)
    (p : ∀ i, Ω i → ℝ) (hp : ∀ i a, 0 ≤ p i a) (h1 : ∀ i, ∑ a, p i a = 1)
    (w : ι → ℝ) (f : ∀ i, Ω i → α → ℝ) (hj : ∀ t ∈ T, t ≤ j)
    (hf : ∀ i a, Monotone (f i a)) (h0 : ∀ i a t, 0 ≤ f i a t) :
    (∑ x, mass p x * maxAbs T (delta p w f x) ^ 2) ≤
      16 * ∑ i, w i ^ 2 * ∑ a, p i a * f i a j ^ 2 := by
  have hs := symmetrization_sup p hp h1 (fun i a (t : ↥T) => w i * f i a t.val)
  have hc (x : ∀ i, Ω i) := congrArg norm (center p h1 w f T x)
  have hc' (x : ∀ i, Ω i) := (hc x).trans (norm_maxAbs T (delta p w f x))
  have hs' (σ : ι → Bool) (x : ∀ i, Ω i) :=
    (congrArg norm (sign_curve w f T σ x)).trans
      (norm_maxAbs T (fun t => ∑ i, (if σ i then w i else -w i) * f i (x i) t))
  simp only [hc', hs'] at hs
  refine hs.trans (endpoint p hp h1 w (fun i a => f i a j)
    (fun σ x => maxAbs T (fun t => ∑ i, (if σ i then w i else -w i) * f i (x i) t) ^ 2) ?_)
  intro x
  have hcurve := signed_maximal T j w (fun i => f i (x i)) hj (fun i => hf i (x i))
    (fun i => h0 i (x i))
  have hinst : (fun a b : ι => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq ι) := Subsingleton.elim _ _
  rw [hinst] at hcurve
  exact hcurve

/-- Equation (5) on any finite set of observation times, including the empty set. -/
theorem maximal (T : Finset α) (j : α)
    (p : ∀ i, Ω i → ℝ) (hp : ∀ i a, 0 ≤ p i a) (h1 : ∀ i, ∑ a, p i a = 1)
    (w : ι → ℝ) (W : ℝ) (hw : ∀ i, 0 ≤ w i) (hW : ∀ i, w i ≤ W)
    (f : ∀ i, Ω i → α → ℝ) (hj : ∀ t ∈ T, t ≤ j)
    (hf : ∀ i a, Monotone (f i a)) (h0 : ∀ i a t, 0 ≤ f i a t) :
    (∑ x, mass p x * maxAbs T (delta p w f x) ^ 2) ≤
      16 * W * ∑ i, w i * ∑ a, p i a * f i a j ^ 2 := by
  refine (maximal_sq T j p hp h1 w f hj hf h0).trans ?_
  rw [mul_assoc, mul_sum (a := W)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro i _
  rw [← mul_assoc, pow_two]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hW i) (hw i))
    (sum_nonneg fun a _ => mul_nonneg (hp i a) (sq_nonneg _))

omit [DecidableEq ι] in
/-- The set used in the real supremum is bounded by an explicit endpoint sum. -/
theorem endpoint_bound (S : Set α) (j : α)
    (p : ∀ i, Ω i → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (f : ∀ i, Ω i → α → ℝ)
    (hj : ∀ t ∈ S, t ≤ j) (hf : ∀ i a, Monotone (f i a)) (h0 : ∀ i a t, 0 ≤ f i a t)
    (x : ∀ i, Ω i) :
    BddAbove ((fun t => |delta p w f x t| ^ 2) '' S) := by
  refine ⟨(∑ i, w i * (f i (x i) j + ∑ a, p i a * f i a j)) ^ 2, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  unfold delta
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [abs_mul, abs_of_nonneg (hw i)]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  have hnt : 0 ≤ ∑ a, p i a * f i a t :=
    sum_nonneg (fun a _ => mul_nonneg (hp i a) (h0 i a t))
  have hmean : (∑ a, p i a * f i a t) ≤ ∑ a, p i a * f i a j :=
    sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hf i a (hj t ht)) (hp i a)
  rw [abs_le]
  constructor <;> linarith [h0 i (x i) t, hf i (x i) (hj t ht)]

/-- Equation (5) for any nonempty set of times bounded above by the endpoint.
Choose one near-maximizer per assignment and apply the finite theorem to their
union. Neither continuity nor a bound on the number of jumps is needed. -/
theorem maximal_set (S : Set α) (hne : S.Nonempty) (j : α)
    (p : ∀ i, Ω i → ℝ) (hp : ∀ i a, 0 ≤ p i a) (h1 : ∀ i, ∑ a, p i a = 1)
    (w : ι → ℝ) (W : ℝ) (hw : ∀ i, 0 ≤ w i) (hW : ∀ i, w i ≤ W)
    (f : ∀ i, Ω i → α → ℝ) (hj : ∀ t ∈ S, t ≤ j)
    (hf : ∀ i a, Monotone (f i a)) (h0 : ∀ i a t, 0 ≤ f i a t) :
    (∑ x, mass p x * sSup ((fun t => |delta p w f x t| ^ 2) '' S)) ≤
      16 * W * ∑ i, w i * ∑ a, p i a * f i a j ^ 2 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let g (x : ∀ i, Ω i) (t : α) := |delta p w f x t| ^ 2
  have ha (x : ∀ i, Ω i) : ∃ t ∈ S, sSup (g x '' S) ≤ g x t + ε := by
    by_contra! bad
    have hu : sSup (g x '' S) ≤ sSup (g x '' S) - ε := by
      apply csSup_le (hne.image _)
      rintro _ ⟨t, ht, rfl⟩
      exact le_of_lt (lt_sub_iff_add_lt.mpr (bad t ht))
    exact (not_le_of_gt (sub_lt_self _ hε)) hu
  choose t ht ht' using ha
  let T := univ.image t
  have hT : ∀ a ∈ T, a ≤ j := by
    intro a ha'
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha'
    exact hj _ (ht x)
  calc
    _ ≤ ∑ x, mass p x * (maxAbs T (delta p w f x) ^ 2 + ε) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun i _ => hp i (x i)))
      refine (ht' x).trans (add_le_add_left ?_ _)
      apply pow_le_pow_left₀ (abs_nonneg _)
      exact (maxAbs_le_iff (maxAbs_nonneg T _)).mp le_rfl (t x)
        (mem_image_of_mem t (mem_univ x))
    _ ≤ _ := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, mass_sum p h1, one_mul]
      exact add_le_add_left (maximal T j p hp h1 w W hw hW f hT hf h0) _

/-- The real interval formulation uses only the restrictions to `[0,j]`. -/
theorem maximal_Icc (j : ℝ) (hj : 0 ≤ j)
    (p : ∀ i, Ω i → ℝ) (hp : ∀ i a, 0 ≤ p i a) (h1 : ∀ i, ∑ a, p i a = 1)
    (w : ι → ℝ) (W : ℝ) (hw : ∀ i, 0 ≤ w i) (hW : ∀ i, w i ≤ W)
    (f : ∀ i, Ω i → ℝ → ℝ)
    (hf : ∀ i a, MonotoneOn (f i a) (Set.Icc 0 j))
    (h0 : ∀ i a t, t ∈ Set.Icc 0 j → 0 ≤ f i a t) :
    (∑ x, mass p x * sSup ((fun t => |delta p w f x t| ^ 2) '' Set.Icc 0 j)) ≤
      16 * W * ∑ i, w i * ∑ a, p i a * f i a j ^ 2 := by
  let J := Set.Icc 0 j
  let b : ↥J := ⟨j, hj, le_rfl⟩
  let g (i : ι) (a : Ω i) (t : ↥J) := f i a t.val
  have h := maximal_set (Set.univ : Set ↥J) ⟨b, Set.mem_univ _⟩ b p hp h1 w W hw hW g
    (fun t _ => t.property.2) (fun i a t u htu => hf i a t.property u.property htu) (fun i a t => h0 i a t.val t.property)
  have heq (x : ∀ i, Ω i) :
      (fun t => |delta p w f x t| ^ 2) '' J =
        (fun t => |delta p w g x t| ^ 2) '' Set.univ := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, Set.mem_univ _, rfl⟩
    · rintro ⟨t, _, rfl⟩
      exact ⟨t.val, t.property, rfl⟩
  simp_rw [← heq] at h
  exact h

end

end GrossCrossings.Directional.ThreeDelta
