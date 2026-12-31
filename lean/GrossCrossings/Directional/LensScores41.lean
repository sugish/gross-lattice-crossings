import GrossCrossings.Directional.LensSphere31
import GrossCrossings.Directional.LensTies41
import GrossCrossings.Directional.LensMargin41
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Two scalar scores per complex coordinate

The real and imaginary coordinate tests are indexed by a single finite type.
Rotation acts only on the group label. Coordinates equal to zero contribute
nothing to either of their two tests.
-/

noncomputable section

namespace GrossCrossings.Directional.LensScores41

open LensSphere31

variable {q : ℕ} (p : ℕ)

private def score (x : S q) (i : Fin (q*2)) (b : C p) : ℝ :=
  let k : Fin q × Fin 2 := finProdFinEquiv.symm i
  let z := ((b⁻¹).val : ℂ) * x.val k.1
  if k.2 = 0 then z.re else z.im

private theorem continuous_score (i : Fin (q*2)) (b : C p) :
    Continuous (fun x : S q => score p x i b) := by
  let k : Fin q × Fin 2 := finProdFinEquiv.symm i
  have h : Continuous (fun x : S q => ((b⁻¹).val : ℂ) * x.val k.1) :=
    continuous_const.mul
      ((PiLp.continuous_apply 2 (fun _ : Fin q => ℂ) k.1).comp continuous_subtype_val)
  by_cases hk : k.2 = 0
  · simpa only [score, k, if_pos hk, Function.comp_def] using Complex.continuous_re.comp h
  · simpa only [score, k, if_neg hk, Function.comp_def] using Complex.continuous_im.comp h

private theorem score_zero (x : S q) (i : Fin (q*2))
    (h : x.val (finProdFinEquiv.symm i : Fin q × Fin 2).1 = 0) :
    score p x i = 0 := by
  funext b
  simp [score, h]

private theorem score_smul [NeZero p] (c : C p) (x : S q) (i : Fin (q*2)) (a : C p) :
    score p (c • x) i (c*a) = score p x i a := by
  have hm : (((c*a)⁻¹).val : ℂ) * (c.val : ℂ) = ((a⁻¹).val : ℂ) := by
    change (((c*a)⁻¹ * c).val : ℂ) = _
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  simp only [score, smul_val, PiLp.smul_apply, smul_eq_mul, ← mul_assoc, hm]

private theorem exists_coord (x : S q) : ∃ i : Fin q, x.val i ≠ 0 := by
  by_contra! h
  exact ne_zero_of_mem_unit_sphere x (PiLp.ext h)

/-- The unnormalized weight is the positive margin over all other labels. -/
def raw (p : ℕ) [NeZero p] [Nontrivial (C p)] [Fintype (C p)] [DecidableEq (C p)]
    (x : S q) (i : Fin (q*2)) (a : C p) : ℝ :=
  LensMargin41.margin (score p x i) a

variable [NeZero p] [Nontrivial (C p)] [Fintype (C p)] [DecidableEq (C p)]

theorem continuous_raw (i : Fin (q*2)) (a : C p) :
    Continuous (fun x : S q => raw p x i a) :=
  LensMargin41.continuous_margin (F := fun x : S q => score p x i)
    (continuous_score p i) a

theorem raw_nonneg (x : S q) (i : Fin (q*2)) (a : C p) : 0 ≤ raw p x i a :=
  LensMargin41.margin_nonneg _ _

theorem raw_unique (x : S q) (i : Fin (q*2)) {a b : C p}
    (ha : 0 < raw p x i a) (hb : 0 < raw p x i b) : a = b :=
  LensMargin41.unique ha hb

theorem raw_zero (x : S q) (i : Fin (q*2)) (a : C p)
    (h : x.val (finProdFinEquiv.symm i : Fin q × Fin 2).1 = 0) :
    raw p x i a = 0 := by
  rw [raw, score_zero p x i h, LensMargin41.margin_zero]

theorem raw_smul (c : C p) (x : S q) (i : Fin (q*2)) (a : C p) :
    raw p (c • x) i (c*a) = raw p x i a :=
  LensMargin41.margin_reindex (f := score p (c • x) i) (g := score p x i)
    (Equiv.mulLeft c) (score_smul p c x i) a

/-- At each nonzero coordinate at least one of its two colors contributes. -/
theorem exists_pos_at (ho : Odd p) (x : S q) (j : Fin q) (hj : x.val j ≠ 0) :
    ∃ k : Fin 2, ∃ a : C p, 0 < raw p x (finProdFinEquiv (j,k)) a := by
  rcases LensTies41.injective_or ho hj with hr | hi
  · refine ⟨0, LensMargin41.exists_pos (f := score p x (finProdFinEquiv (j,0))) ?_⟩
    intro a b hab
    apply hr
    simpa only [score, Equiv.symm_apply_apply, if_true] using hab
  · refine ⟨1, LensMargin41.exists_pos (f := score p x (finProdFinEquiv (j,1))) ?_⟩
    intro a b hab
    apply hi
    simpa only [score, Equiv.symm_apply_apply, if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)] using hab

theorem exists_pos (ho : Odd p) (x : S q) : ∃ i a, 0 < raw p x i a := by
  obtain ⟨j, hj⟩ := exists_coord x
  obtain ⟨k, a, ha⟩ := exists_pos_at p ho x j hj
  exact ⟨finProdFinEquiv (j,k), a, ha⟩

#print axioms continuous_raw
#print axioms raw_nonneg
#print axioms raw_unique
#print axioms raw_zero
#print axioms raw_smul
#print axioms exists_pos

end GrossCrossings.Directional.LensScores41
