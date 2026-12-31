import GrossCrossings.Directional.LensCap39
import GrossCrossings.Directional.LensNormalize39
import Mathlib.Data.Fintype.EquivFin

/-!
# Disjoint target supports for pointed copies of the identity

Before normalization, translate the horizontal vector by the positive
part of the height times a label-dependent vector. At time one, a value
survives the cap only if its new horizontal norm is smaller than its
height. Translation vectors separated by at least two therefore give
disjoint supports. This construction uses no group structure on the labels.
-/

noncomputable section

namespace GrossCrossings.Directional.LensTargetBalls43

open LensSphere31 LensNormalize39 LensCap39

variable {n : ℕ}

/-- The sphere in the real direct sum of a complex space and a line. -/
abbrev Sphere (n : ℕ) := {z : E n × ℝ // normSq z = 1}

private theorem separated (G : Type*) [Finite G] (hn : 0 < n) :
    ∃ v : G → E n, ∀ i j, i ≠ j → 2 ≤ ‖v i - v j‖ := by
  let _ := Fintype.ofFinite G
  let index (i : G) : ℕ := (Fintype.equivFin G i).val
  have hi : Function.Injective index := Fin.val_injective.comp (Fintype.equivFin G).injective
  let e : E n := EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ)
  have he : ‖e‖ = 1 := by simp [e]
  refine ⟨fun i => ((2 : ℝ) * index i) • e, ?_⟩
  intro i j hij
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, he, mul_one]
  rcases lt_or_gt_of_ne (hi.ne hij) with h | h
  · have h' : (index i : ℝ) + 1 ≤ index j := by exact_mod_cast Nat.succ_le_of_lt h
    exact le_trans (by linarith) (neg_le_abs _)
  · have h' : (index j : ℝ) + 1 ≤ index i := by exact_mod_cast Nat.succ_le_of_lt h
    exact le_trans (by linarith) (le_abs_self _)

/-- Shearing the upper hemisphere leaves the south pole fixed. -/
private def shear (v : E n) (z : E n × ℝ) (t : unitInterval) : E n × ℝ :=
  (z.1 + ((t : ℝ) * max z.2 0) • v, z.2)

private theorem shear_ne (v : E n) (x : Sphere n) (t : unitInterval) :
    shear v x.val t ≠ 0 := by
  intro hz
  have h : x.val.2 = 0 := congrArg Prod.snd hz
  have hx : x.val.1 = 0 := by
    simpa [shear, h] using congrArg Prod.fst hz
  have hu := x.property
  simp [normSq, h, hx] at hu

private def move (v : E n) (z : Sphere n × unitInterval) :=
  normalize (shear v z.1.val z.2)

private theorem move_unit (v : E n) (z : Sphere n × unitInterval) :
    normSq (move v z) = 1 :=
  normSq_normalize (shear_ne v z.1 z.2)

private theorem continuous_move (v : E n) : Continuous (move v) := by
  have hx : Continuous (fun z : Sphere n × unitInterval => z.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have ht : Continuous (fun z : Sphere n × unitInterval => (z.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  exact continuous_normalize
    ((hx.fst.add ((ht.mul (hx.snd.max continuous_const)).smul continuous_const)).prodMk hx.snd)
    (fun z => shear_ne v z.1 z.2)

/-- At normalized height greater than 4/5 the horizontal norm is strictly
smaller than the height, and the comparison survives rescaling. -/
private theorem narrow {z : E n × ℝ} (hz : z ≠ 0)
    (h : cap (4/5) (normalize z) ≠ (0,-1)) : ‖z.1‖ < z.2 := by
  have hh : 4/5 < (normalize z).2 := lt_of_not_ge (fun hle => h (south _ hle))
  have hu := normSq_normalize hz
  unfold normSq at hu
  have hlt : ‖(normalize z).1‖ < (normalize z).2 := by
    by_contra! hge
    have hs := pow_le_pow_left₀ (show 0 ≤ (normalize z).2 by linarith) hge 2
    nlinarith
  have hc : 0 < (Real.sqrt (normSq z))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (normSq_pos hz))
  simp only [LensNormalize39.normalize, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
    abs_of_pos hc, smul_eq_mul] at hlt
  exact (mul_lt_mul_iff_right₀ hc).mp hlt

private theorem disjoint {v w : E n} (hvw : 2 ≤ ‖v - w‖) (x : Sphere n) :
    cap (4/5) (move v (x,1)) = (0,-1) ∨ cap (4/5) (move w (x,1)) = (0,-1) := by
  by_contra! h
  have hv := narrow (shear_ne v x 1) h.1
  have hw := narrow (shear_ne w x 1) h.2
  have hp : 0 < x.val.2 := lt_of_le_of_lt (norm_nonneg _) hv
  simp only [shear, show ((1 : unitInterval) : ℝ) = 1 from rfl, one_mul, max_eq_left hp.le] at hv hw
  have hdist : x.val.2 * 2 < x.val.2 + x.val.2 := calc
    _ ≤ x.val.2 * ‖v - w‖ := mul_le_mul_of_nonneg_left hvw hp.le
    _ = ‖x.val.2 • (v - w)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    _ = ‖(x.val.1 + x.val.2 • v) - (x.val.1 + x.val.2 • w)‖ := by
      rw [smul_sub, add_sub_add_left_eq_sub]
    _ ≤ _ := norm_sub_le _ _
    _ < _ := add_lt_add hv hw
  linarith

private def raw (v : E n) (z : Sphere n × unitInterval) :=
  interp (move v z) (cap (4/5) (move v z)) z.2

private theorem raw_ne (v : E n) (z : Sphere n × unitInterval) : raw v z ≠ 0 := by
  have hu := move_unit v z
  refine interp_ne_zero hu (sphere (by norm_num) (by norm_num) _ hu) ?_ _
  intro h
  exact ne_neg (by norm_num) (by norm_num) _ hu (neg_eq_iff_eq_neg.mp h.symm)

private def deform (v : E n) (z : Sphere n × unitInterval) :=
  normalize (raw v z)

private theorem continuous_deform (v : E n) : Continuous (deform v) := by
  have ht : Continuous (fun z : Sphere n × unitInterval => (z.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hm := continuous_move v
  have hr : Continuous (raw v) :=
    ((continuous_const.sub ht).smul hm).add
      (ht.smul ((continuous_cap n (4/5)).comp hm))
  exact continuous_normalize hr (raw_ne v)

private theorem start (v : E n) (x : Sphere n) : deform v (x,0) = x.val := by
  rw [deform, raw, interp_zero, normalize_of_unit (move_unit _ _)]
  have hx : shear v x.val 0 = x.val := by simp [shear]
  rw [move, hx, normalize_of_unit x.property]

private theorem finish (v : E n) (x : Sphere n) :
    deform v (x,1) = cap (4/5) (move v (x,1)) := by
  rw [deform, raw, interp_one]
  exact normalize_of_unit (sphere (by norm_num) (by norm_num) _ (move_unit _ _))

private theorem fixed (v : E n) (x : Sphere n) (t : unitInterval)
    (hx : x.val = (0,-1)) : deform v (x,t) = (0,-1) := by
  have hs : shear v x.val t = (0,-1) := by simp [hx, shear]
  have hu : normSq ((0 : E n), -1) = 1 := by simp [normSq]
  have hm : move v (x,t) = (0,-1) := by rw [move, hs, normalize_of_unit hu]
  have hc : cap (4/5) ((0 : E n), -1) = (0,-1) := south _ (by norm_num)
  rw [deform, raw, hm, hc, interp, ← add_smul, sub_add_cancel, one_smul, normalize_of_unit hu]

/-- Each labelled deformation starts at the identity and fixes the south
pole. At the final time, at most one label is active at each input. -/
theorem exists_balls (G : Type*) [Finite G] (hn : 0 < n) :
    ∃ H : G → Sphere n × unitInterval → E n × ℝ,
      (∀ g, Continuous (H g)) ∧
      (∀ g z, normSq (H g z) = 1) ∧
      (∀ g x, H g (x,0) = x.val) ∧
      (∀ g x t, x.val = (0,-1) → H g (x,t) = (0,-1)) ∧
      ∀ x i j, i ≠ j → H i (x,1) = (0,-1) ∨ H j (x,1) = (0,-1) := by
  obtain ⟨v,hv⟩ := separated G hn
  refine ⟨fun g => deform (v g), fun g => continuous_deform _,
    fun g z => normSq_normalize (raw_ne _ _), fun g => start _, fun g => fixed _, ?_⟩
  intro x i j hij
  simp only [finish]
  exact disjoint (hv i j hij) x

#print axioms exists_balls

end GrossCrossings.Directional.LensTargetBalls43
