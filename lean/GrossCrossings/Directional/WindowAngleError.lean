import GrossCrossings.Directional.WindowAngleLimit

/-! # A uniform error bound for ordinary angles

The signed log coordinates lie on a fixed domain. Replacing them by
rescaled cosines moves each entry by at most h + √(2h)/2, independently
of the dimension. This estimate uses the full off-diagonal energy budget.
-/

namespace GrossCrossings.Directional.WindowAngle

open Real

noncomputable section

variable {n : ℕ} {w : Pair n → ℝ} {h : ℝ}

private def before (i j : Fin n) : Finset (Pair n) :=
  Finset.univ.filter (fun q => q.val.2 = j ∧ q.val.1 < i)

private theorem nonneg (w : Pair n → ℝ) (i j : Fin n) :
    0 ≤ prior w i j := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The direct entry and its two prefixes use disjoint coordinates. -/
theorem prior_energy (hw : ∑ q, w q ^ 2 ≤ 1) (p : Pair n) :
    prior w p.val.1 p.val.1 + prior w p.val.1 p.val.2 + w p ^ 2 ≤ 1 := by
  let A := before p.val.1 p.val.1
  let B := before p.val.1 p.val.2
  have hd : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun q ha hb => ?_
    exact p.property.ne ((Finset.mem_filter.mp ha).2.1.symm.trans
      (Finset.mem_filter.mp hb).2.1)
  have hp : p ∉ A ∪ B := by simp [A, B, before]
  change (∑ q ∈ A, w q ^ 2) + (∑ q ∈ B, w q ^ 2) + w p ^ 2 ≤ 1
  rw [← Finset.sum_union hd, add_comm, ← Finset.sum_insert (f := fun q => w q ^ 2) hp]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => sq_nonneg _)).trans hw

private theorem abs_entry (hh : 0 ≤ h) (w : Pair n → ℝ) (p : Pair n) :
    |entry h w p| ≤ |w p| := by
  have hpos := mul_nonneg hh (sq_nonneg (w p))
  have h₁ : exp (-(h * prior w p.val.1 p.val.2)) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hh (nonneg w _ _)))
  rw [entry, abs_mul, abs_of_pos (mul_pos (exp_pos _) (psi_pos hpos))]
  exact mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ h₁ (psi_pos hpos).le (psi_bounds hpos).2)

private theorem cross_prop {p : Pair n} {q : Pair n × Pair n} (hq : q ∈ cross p) :
    q.1.val.1 = q.2.val.1 ∧ q.1.val.2 = p.val.1 ∧ q.2.val.2 = p.val.2 :=
  (Finset.mem_filter.mp hq).2

private theorem cross_left (w : Pair n → ℝ) (p : Pair n) :
    ∑ q ∈ cross p, w q.1 ^ 2 ≤ prior w p.val.1 p.val.1 := by
  have hi : Set.InjOn (Prod.fst : Pair n × Pair n → Pair n)
      (cross p : Set (Pair n × Pair n)) := by
    intro a ha b hb h
    have ha' := cross_prop ha
    have hb' := cross_prop hb
    change a.1 = b.1 at h
    exact Prod.ext h (Subtype.ext (Prod.ext (by rw [← ha'.1, ← hb'.1, h])
      (ha'.2.2.trans hb'.2.2.symm)))
  change _ ≤ ∑ q ∈ before p.val.1 p.val.1, w q ^ 2
  rw [← Finset.sum_image (f := fun q => w q ^ 2) hi]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro a ha
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ha
  have e := (cross_prop hq).2.1
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, q.1.property.trans_eq e⟩

private theorem cross_right (w : Pair n → ℝ) (p : Pair n) :
    ∑ q ∈ cross p, w q.2 ^ 2 ≤ prior w p.val.1 p.val.2 := by
  have hi : Set.InjOn (Prod.snd : Pair n × Pair n → Pair n)
      (cross p : Set (Pair n × Pair n)) := by
    intro a ha b hb h
    have ha' := cross_prop ha
    have hb' := cross_prop hb
    change a.2 = b.2 at h
    exact Prod.ext (Subtype.ext (Prod.ext (by rw [ha'.1, hb'.1, h])
      (ha'.2.1.trans hb'.2.1.symm))) h
  change _ ≤ ∑ q ∈ before p.val.1 p.val.2, w q ^ 2
  rw [← Finset.sum_image (f := fun q => w q ^ 2) hi]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro a ha
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨hrow, h₁, h₂⟩ := cross_prop hq
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂, by rw [← hrow, ← h₁]; exact q.1.property⟩

theorem cross_bound (hh : 0 ≤ h) (hw : ∑ q, w q ^ 2 ≤ 1) (p : Pair n) :
    |∑ q ∈ cross p, entry h w q.1 * entry h w q.2| ≤ 1 / 2 := by
  calc
    _ ≤ ∑ q ∈ cross p, |entry h w q.1 * entry h w q.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ cross p, (w q.1 ^ 2 + w q.2 ^ 2) / 2 := by
      refine Finset.sum_le_sum fun q _ => ?_
      rw [abs_mul]
      refine le_trans (mul_le_mul (abs_entry hh w _) (abs_entry hh w _) (abs_nonneg _)
        (abs_nonneg _)) ?_
      nlinarith [sq_nonneg (|w q.1| - |w q.2|), sq_abs (w q.1), sq_abs (w q.2)]
    _ ≤ 1 / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      linarith [cross_left w p, cross_right w p, prior_energy hw p, sq_nonneg (w p)]

theorem direct_bound (hh : 0 ≤ h) (hw : ∑ q, w q ^ 2 ≤ 1) (p : Pair n) :
    |exp (-(h * prior w p.val.1 p.val.1)) * entry h w p - w p| ≤ h := by
  let s := prior w p.val.1 p.val.1
  let t := prior w p.val.1 p.val.2
  have hs : 0 ≤ s := nonneg _ _ _
  have ht : 0 ≤ t := nonneg _ _ _
  have he : s + t + w p ^ 2 ≤ 1 := prior_energy hw p
  have hx : |w p| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hp := psi_bounds (mul_nonneg hh (sq_nonneg (w p)))
  let a := exp (-(h * s) + -(h * t)) * psi (h * w p ^ 2)
  have ha : a ≤ 1 := by
    exact mul_le_one₀ (exp_le_one_iff.mpr (add_nonpos
      (neg_nonpos.mpr (mul_nonneg hh hs)) (neg_nonpos.mpr (mul_nonneg hh ht))))
      ((exp_pos _).le.trans hp.1) hp.2
  have hb : 1 - h ≤ a := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hp.1 (exp_pos (-(h*s) + -(h*t))).le)
    rw [← exp_add]
    exact le_trans (by nlinarith [mul_le_of_le_one_right hh he]) (Real.add_one_le_exp _)
  have eq : exp (-(h * prior w p.val.1 p.val.1)) * entry h w p - w p = (a - 1) * w p := by
    dsimp [entry, a, s, t]
    rw [exp_add]
    ring
  rw [eq, abs_mul]
  have hu : |a - 1| ≤ h := abs_le.mpr ⟨by linarith, by linarith⟩
  exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans hu

/-- The estimate is uniform over all signed log angular coordinates of
energy at most one, and the constant is independent of n. -/
theorem cosine_error (hh : 0 ≤ h) (hw : ∑ q, w q ^ 2 ≤ 1) (p : Pair n) :
    |cosine h w p - w p| ≤ h + √(2*h) / 2 := by
  rw [cosine, add_sub_right_comm]
  refine le_trans (abs_add_le _ _) (add_le_add (direct_bound hh hw p) ?_)
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (cross_bound hh hw p) (Real.sqrt_nonneg _)

end

end GrossCrossings.Directional.WindowAngle
