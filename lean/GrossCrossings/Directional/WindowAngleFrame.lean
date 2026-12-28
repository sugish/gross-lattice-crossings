import GrossCrossings.Directional.WindowAngleProduct
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Matrix.Block

/-! # The triangular realization of the angular chart

The columns of the reconstructed triangular matrix are unit vectors.
Their off-diagonal Gram entries are exactly the rescaled observables
used for weak convergence, multiplied by √(2h).
-/

namespace GrossCrossings.Directional.WindowAngle

open Real

noncomputable section

variable {n : ℕ} {h : ℝ}

/-- The i-th coordinate of the j-th direction in the adapted frame. -/
def component (h : ℝ) (w : Pair n → ℝ) (i j : Fin n) : ℝ :=
  if hlt : i < j then √(2*h) * entry h w ⟨(i,j), hlt⟩
  else if i = j then exp (-(h * prior w i i)) else 0

private theorem split (h : ℝ) (w : Pair n → ℝ) (i : Fin n) (f : Fin n → ℝ) :
    (∑ k, component h w k i * f k) =
      exp (-(h * prior w i i)) * f i + ∑ k ∈ Finset.Iio i, component h w k i * f k := by
  let S := insert i (Finset.Iio i)
  have he : ∑ k ∈ S, component h w k i * f k = ∑ k, component h w k i * f k := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro k _ hk
    simp only [S, Finset.mem_insert, Finset.mem_Iio, not_or] at hk
    simp [component, hk.1, hk.2]
  rw [← he, Finset.sum_insert (by simp : i ∉ Finset.Iio i)]
  simp [component]

private theorem paired (h : ℝ) (w : Pair n → ℝ) (p : Pair n) :
    (∑ k ∈ Finset.Iio p.val.1, component h w k p.val.1 * component h w k p.val.2) =
      ∑ q ∈ cross p, (√(2*h) * entry h w q.1) * (√(2*h) * entry h w q.2) := by
  refine Finset.sum_bij (fun k hk =>
    (⟨(k,p.val.1), Finset.mem_Iio.mp hk⟩, ⟨(k,p.val.2), (Finset.mem_Iio.mp hk).trans p.property⟩)
      : ∀ k ∈ Finset.Iio p.val.1, Pair n × Pair n) ?_ ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl, rfl⟩
  · intro k hk l hl he
    exact congrArg (fun q : Pair n × Pair n => q.1.val.1) he
  · intro q hq
    obtain ⟨ha, hb, hc⟩ := (Finset.mem_filter.mp hq).2
    refine ⟨q.1.val.1, Finset.mem_Iio.mpr (q.1.property.trans_eq hb), ?_⟩
    exact Prod.ext (Subtype.ext (Prod.ext rfl hb.symm)) (Subtype.ext (Prod.ext ha hc.symm))
  · intro k hk
    have hi := Finset.mem_Iio.mp hk
    simp [component, hi, hi.trans p.property]

theorem gram (h : ℝ) (w : Pair n → ℝ) (p : Pair n) :
    (∑ k, component h w k p.val.1 * component h w k p.val.2) = √(2*h) * cosine h w p := by
  have hm : component h w p.val.1 p.val.2 = √(2*h) * entry h w p := by
    rw [component, dif_pos p.property]
  rw [split h w p.val.1 (fun k => component h w k p.val.2), paired, cosine, hm]
  rw [mul_add, ← mul_assoc (√(2*h)) (√(2*h)), Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun q _ => by ring

private theorem square_step (hh : 0 < h) (w : Pair n → ℝ) (p : Pair n) :
    (√(2*h) * entry h w p)^2 =
      exp (-(2*h) * prior w p.val.1 p.val.2) -
      exp (-(2*h) * (w p ^ 2 + prior w p.val.1 p.val.2)) := by
  have he : √(2*h) * entry h w p =
      exp (-(h * prior w p.val.1 p.val.2)) * partialCos h (w p) := by
    rw [entry, partialCos]
    ring
  rw [he, mul_pow, partialCos_sq hh.le, sq, ← exp_add,
    show -(h * prior w p.val.1 p.val.2) + -(h * prior w p.val.1 p.val.2) =
      -(2*h) * prior w p.val.1 p.val.2 by ring]
  rw [mul_sub, mul_one, ← exp_add]
  congr 2
  ring

private theorem telescope (hh : 0 < h) (w : Pair n → ℝ) (j : Fin n)
    (S : Finset (Pair n)) (hS : ∀ p ∈ S, p.val.2 = j)
    (hc : ∀ p ∈ S, ∀ q : Pair n, q.val.2 = j → q.val.1 < p.val.1 → q ∈ S) :
    (∑ p ∈ S, (√(2*h) * entry h w p)^2) =
      1 - exp (-(2*h) * ∑ p ∈ S, w p ^ 2) := by
  induction S using Finset.induction_on_max_value (fun p : Pair n => p.val.1) with
  | empty => simp
  | insert a S hnot hmax ih =>
    have hA := hS a (Finset.mem_insert_self _ _)
    have hB (p) (hp : p ∈ S) := hS p (Finset.mem_insert_of_mem hp)
    have hlt (p) (hp : p ∈ S) : p.val.1 < a.val.1 := by
      refine lt_of_le_of_ne (hmax p hp) fun he => hnot ?_
      have hpa : p = a := Subtype.ext (Prod.ext he ((hB p hp).trans hA.symm))
      exact hpa ▸ hp
    have heq : Finset.univ.filter (fun q : Pair n =>
        q.val.2 = a.val.2 ∧ q.val.1 < a.val.1) = S := by
      ext q
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨_, hq, hqa⟩
        have hv := hc a (Finset.mem_insert_self _ _) q (hq.trans hA) hqa
        exact (Finset.mem_insert.mp hv).resolve_left fun he => hqa.ne (by rw [he])
      · exact fun hq => ⟨Finset.mem_univ _, (hB q hq).trans hA.symm, hlt q hq⟩
    have hd : ∀ p ∈ S, ∀ q : Pair n, q.val.2 = j → q.val.1 < p.val.1 → q ∈ S := by
      intro p hp q hq hqp
      rw [← heq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.trans hA.symm, hqp.trans (hlt p hp)⟩
    rw [Finset.sum_insert (f := fun p => (√(2*h) * entry h w p)^2) hnot,
        Finset.sum_insert (f := fun p => w p ^ 2) hnot, ih hB hd,
        square_step hh, prior, heq]
    ring

theorem unit_column (hh : 0 < h) (w : Pair n → ℝ) (j : Fin n) :
    (∑ k, component h w k j * component h w k j) = 1 := by
  let S := Finset.univ.filter fun p : Pair n => p.val.2 = j ∧ p.val.1 < j
  have hs : (∑ k ∈ Finset.Iio j, component h w k j * component h w k j) =
      ∑ p ∈ S, (√(2*h) * entry h w p)^2 := by
    refine Finset.sum_bij (fun k hk => (⟨(k,j), Finset.mem_Iio.mp hk⟩ : Pair n)) ?_ ?_ ?_ ?_
    · exact fun _ hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Finset.mem_Iio.mp hk⟩
    · exact fun _ _ _ _ he => congrArg (fun p : Pair n => p.val.1) he
    · intro p hp
      obtain ⟨he, hlt⟩ := (Finset.mem_filter.mp hp).2
      exact ⟨p.val.1, Finset.mem_Iio.mpr hlt, Subtype.ext (Prod.ext rfl he.symm)⟩
    · intro k hk
      simp [component, Finset.mem_Iio.mp hk, sq]
  have hS : ∀ p ∈ S, p.val.2 = j := fun _ hp => (Finset.mem_filter.mp hp).2.1
  have hc : ∀ p ∈ S, ∀ q : Pair n, q.val.2 = j → q.val.1 < p.val.1 → q ∈ S := by
    intro p hp q hq _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq, q.property.trans_eq hq⟩
  rw [split h w j (fun k => component h w k j), hs, telescope hh w j S hS hc]
  have hdiag : component h w j j = exp (-(h * prior w j j)) := by simp [component]
  rw [hdiag, ← exp_add, show -(h * prior w j j) + -(h * prior w j j) =
    -(2*h) * prior w j j by ring]
  change exp (-(2*h) * prior w j j) + (1 - exp (-(2*h) * prior w j j)) = 1
  ring

/-- Lengths are recovered by undoing the log deficit. -/
def frame (b h : ℝ) (x : Fin n → ℝ) (w : Pair n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (b * exp (-h * x j)) * component h w i j

theorem frame_length (hh : 0 < h) (b : ℝ) (x : Fin n → ℝ) (w : Pair n → ℝ)
    (j : Fin n) :
    ∑ i, (frame b h x w i j)^2 = (b * exp (-h * x j))^2 := by
  simp only [frame, Matrix.of_apply, mul_pow, ← Finset.mul_sum]
  have hu := unit_column hh w j
  simp only [← sq] at hu
  rw [hu, mul_one]

theorem frame_gram (b h : ℝ) (x : Fin n → ℝ) (w : Pair n → ℝ) (p : Pair n) :
    ∑ k, frame b h x w k p.val.1 * frame b h x w k p.val.2 =
      (b * exp (-h * x p.val.1)) * (b * exp (-h * x p.val.2)) * (√(2*h) * cosine h w p) := by
  rw [← gram, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [frame, Matrix.of_apply]
  ring

private theorem prior_total (w : Pair n → ℝ) :
    ∑ i, prior w i i = ∑ p, w p ^ 2 := by
  rw [← Finset.sum_fiberwise Finset.univ (fun p : Pair n => p.val.2) (fun p => w p ^ 2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold prior
  have he : Finset.univ.filter (fun p : Pair n => p.val.2 = j ∧ p.val.1 < j) =
      Finset.univ.filter (fun p : Pair n => p.val.2 = j) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.left, fun hp => ⟨hp, p.property.trans_eq hp⟩⟩
  rw [he]

/-- The full chart yields determinant-one matrices, with no assumption
on the distribution of the coordinates. -/
theorem frame_det {b : ℝ} (hb : b ^ n = exp h) (x : Fin n → ℝ) (w : Pair n → ℝ)
    (hx : (∑ i, x i) + (∑ p, w p ^ 2) = 1) :
    (frame b h x w).det = 1 := by
  have hu : (frame b h x w).IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    simp [frame, component, hji.not_gt, hji.ne']
  rw [Matrix.det_of_isUpperTriangular hu]
  simp only [frame, Matrix.of_apply, component, lt_self_iff_false, ↓reduceDIte,
    ↓reduceIte, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, hb, ← Real.exp_sum, ← Real.exp_add]
  rw [← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, prior_total]
  rw [Real.exp_eq_one_iff]
  nlinarith [congrArg (fun t : ℝ => h * t) hx]

end

end GrossCrossings.Directional.WindowAngle
