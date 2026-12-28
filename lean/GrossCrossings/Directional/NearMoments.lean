import GrossCrossings.Directional.FourthWeight

/-!
# Two second moments for close fractions

The simultaneous pair count supplies a row sum for the overlap
matrix. The per-block fourth moment is a separate input.
-/

namespace GrossCrossings.Directional.Near
open Finset

variable {ι κ : Type*}

private theorem symmetric_charge (s : Finset ι) (f : ι → ℝ) (w : ι → ι → ℝ)
    (hw : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i j)
    (hs : ∀ i ∈ s, ∀ j ∈ s, w i j = w j i) :
    ∑ i ∈ s, ∑ j ∈ s, w i j * (f i * f j) ≤
      ∑ i ∈ s, f i ^ 2 * ∑ j ∈ s, w i j := by
  have h₁ : (∑ i ∈ s, ∑ j ∈ s, w i j * f i ^ 2) =
      ∑ i ∈ s, f i ^ 2 * ∑ j ∈ s, w i j := by
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul,mul_comm]
  have h₂ : (∑ i ∈ s, ∑ j ∈ s, w i j * f j ^ 2) =
      ∑ i ∈ s, f i ^ 2 * ∑ j ∈ s, w i j := by
    rw [sum_comm,← h₁]
    exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [hs i hi j hj]
  have h : ∑ i ∈ s, ∑ j ∈ s, 2 * (w i j * (f i * f j)) ≤
      ∑ i ∈ s, ∑ j ∈ s, w i j * (f i ^ 2 + f j ^ 2) := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    rw [mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (f i-f j)]) (hw i hi j hj)
  simp only [← mul_sum,mul_add,sum_add_distrib,h₁,h₂] at h
  linarith

/-- A row sum bound on pair intersections gives the weighted degree
second moment. In (9) the entries of I are zero or one. -/
theorem degree (s : Finset ι) (t : Finset κ) (m : ι → ℝ) (I : ι → κ → ℝ)
    {B : ℝ} (hi : ∀ x ∈ s, ∀ j ∈ t, 0 ≤ I x j)
    (hrow : ∀ x ∈ s, ∑ y ∈ s, ∑ j ∈ t, I x j * I y j ≤ B) :
    ∑ j ∈ t, (∑ x ∈ s, m x * I x j)^2 ≤ B * ∑ x ∈ s, m x ^ 2 := by
  let w (x y : ι) := ∑ j ∈ t, I x j * I y j
  have hw : ∀ x ∈ s, ∀ y ∈ s, 0 ≤ w x y := fun x hx y hy =>
    sum_nonneg fun j hj => mul_nonneg (hi x hx j hj) (hi y hy j hj)
  have hs : ∀ x ∈ s, ∀ y ∈ s, w x y = w y x := fun x _ y _ =>
    sum_congr rfl fun j _ => mul_comm _ _
  calc
    _ = ∑ x ∈ s, ∑ y ∈ s, w x y * (m x * m y) := by
      simp only [w,sq,sum_mul,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun j _ => by ring
    _ ≤ ∑ x ∈ s, m x ^ 2 * ∑ y ∈ s, w x y := symmetric_charge s m w hw hs
    _ ≤ _ := by
      rw [mul_comm B, sum_mul]
      exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hrow x hx) (sq_nonneg _)

/-- The dyadic edge estimate in §4. Grid sizes D may vary by label. -/
theorem edge (s : Finset ι) (f m D K : ι → ℝ) (w : ι → ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hm : ∀ i ∈ s, 0 ≤ m i)
    (hd : ∀ i ∈ s, 0 < D i)
    (hw : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i j)
    (hs : ∀ i ∈ s, ∀ j ∈ s, w i j = w j i)
    (hk : ∀ i ∈ s, ∑ j ∈ s, m j * w i j ≤ K i) :
    (∑ i ∈ s, ∑ j ∈ s, (m i * m j * w i j) * (f i * f j)) ^ 2 ≤
      (∑ i ∈ s, D i * m i ^ 2 * f i ^ 4) * ∑ i ∈ s, K i ^ 2 / D i := by
  let v (i j : ι) := m i * m j * w i j
  have hv : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ v i j := fun i hi j hj =>
    mul_nonneg (mul_nonneg (hm i hi) (hm j hj)) (hw i hi j hj)
  have hv' : ∀ i ∈ s, ∀ j ∈ s, v i j = v j i := by
    intro i hi j hj
    unfold v
    rw [hs i hi j hj,mul_comm (m i)]
  let u (i : ι) := Real.sqrt (D i) * (m i * f i ^ 2)
  let a (i : ι) := K i / Real.sqrt (D i)
  have h₁ : (∑ i ∈ s, u i ^ 2) = ∑ i ∈ s, D i * m i ^ 2 * f i ^ 4 := by
    refine sum_congr rfl fun i hi => ?_
    unfold u
    rw [mul_pow,Real.sq_sqrt (hd i hi).le]
    ring
  have h₂ : (∑ i ∈ s, a i ^ 2) = ∑ i ∈ s, K i ^ 2 / D i := by
    refine sum_congr rfl fun i hi => ?_
    unfold a
    rw [div_pow,Real.sq_sqrt (hd i hi).le]
  rw [← h₁,← h₂]
  apply le_trans _ (sum_mul_sq_le_sq_mul_sq s u a)
  apply pow_le_pow_left₀ (sum_nonneg fun i hi => sum_nonneg fun j hj =>
    mul_nonneg (hv i hi j hj) (mul_nonneg (hf i hi) (hf j hj)))
  apply (symmetric_charge s f v hv hv').trans
  refine sum_le_sum fun i hi => ?_
  calc
    _ = f i ^ 2 * (m i * ∑ j ∈ s, m j * w i j) := by simp only [v,mul_assoc,mul_sum]
    _ ≤ f i ^ 2 * (m i * K i) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hk i hi) (hm i hi)) (sq_nonneg _)
    _ = u i * a i := by
      have hn := (Real.sqrt_pos.2 (hd i hi)).ne'
      unfold u a
      rw [mul_comm (Real.sqrt _),mul_assoc,mul_div_cancel₀ _ hn]
      ring

end GrossCrossings.Directional.Near
