import GrossCrossings.Directional.LensSphere31
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Contractible carriers for scalar actions of odd order

At even index `2*j` the last allowed coordinate is nonnegative real.
At odd index `2*j + 1` it lies in a closed half-plane containing both
that ray and its rotation by `w`. The next even carrier allows every
rotation because the new coordinate is initially zero.
-/

noncomputable section
namespace GrossCrossings.Directional.LensCells32

open LensSphere31
open scoped ComplexConjugate

variable {n : ℕ}

private def height (w : ℂ) (j : Fin n) (x : E n) : ℝ := ((1 + conj w) * x j).re

private def cone (w : ℂ) (j : Fin n) (b : Prop) (x : E n) : Prop :=
  (∀ l : Fin n, j.val < l.val → x l = 0) ∧ 0 ≤ height w j x ∧
    (b → 0 ≤ (x j).re ∧ (x j).im = 0)

private def cap (w : ℂ) (j : Fin n) (b : Prop) : Set (S n) :=
  {x | cone w j b x.val}

private def pole (j : Fin n) : S n :=
  ⟨EuclideanSpace.single j 1, by simp⟩

private theorem pole_height (w : ℂ) (hr : 0 < 1 + w.re) (j : Fin n) :
    0 < height w j (pole j).val := by
  simpa [height, pole] using hr

private theorem pole_cone (w : ℂ) (hr : 0 < 1 + w.re)
    (j : Fin n) (b : Prop) : cone w j b (pole j).val := by
  refine ⟨?_, (pole_height w hr j).le, ?_⟩
  · intro l hl
    have h : l ≠ j := fun e => (ne_of_lt hl) (congrArg Fin.val e.symm)
    simp [pole, h]
  · simp [pole]

private theorem ht_smul (w : ℂ) (j : Fin n) (a : ℝ) (x : E n) :
    height w j (a • x) = a * height w j x := by
  simp [height, Complex.mul_re]
  ring

private theorem ht_add (w : ℂ) (j : Fin n) (x y : E n) :
    height w j (x + y) = height w j x + height w j y := by
  simp [height, mul_add]

private theorem cone_smul {w : ℂ} {j : Fin n} {b : Prop} {x : E n}
    {a : ℝ} (ha : 0 ≤ a) (hx : cone w j b x) : cone w j b (a • x) := by
  refine ⟨fun l hl => by simp [hx.1 l hl], ?_, fun hb => ?_⟩
  · rw [ht_smul]
    exact mul_nonneg ha hx.2.1
  · simpa [(hx.2.2 hb).2] using mul_nonneg ha (hx.2.2 hb).1

private theorem cone_add {w : ℂ} {j : Fin n} {b : Prop} {x y : E n}
    (hx : cone w j b x) (hy : cone w j b y) : cone w j b (x + y) := by
  refine ⟨fun l hl => by simp [hx.1 l hl, hy.1 l hl], ?_, fun hb => ?_⟩
  · rw [ht_add]
    exact add_nonneg hx.2.1 hy.2.1
  · simpa [(hx.2.2 hb).2, (hy.2.2 hb).2] using add_nonneg (hx.2.2 hb).1 (hy.2.2 hb).1

private theorem cap_compact (w : ℂ) (j : Fin n) (b : Prop) :
    IsCompact (cap w j b) := by
  have hm : IsClosed {x : S n | 0 ≤ height w j x.val} := by
    apply isClosed_le continuous_const
    unfold height
    fun_prop
  have hc : IsClosed {x : S n | ∀ l : Fin n, j.val < l.val → x.val l = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) continuous_const
  have hb : IsClosed {x : S n | b → 0 ≤ (x.val j).re ∧ (x.val j).im = 0} := by
    by_cases h : b
    · simp only [h, forall_const, Set.ofPred_and]
      exact (isClosed_le continuous_const (by fun_prop)).inter
        (isClosed_eq (by fun_prop) continuous_const)
    · simp [h]
  exact (hc.inter (hm.inter hb)).isCompact

private theorem cap_contractible (w : ℂ) (hr : 0 < 1 + w.re)
    (j : Fin n) (b : Prop) : ContractibleSpace ↥(cap w j b) := by
  let p : ↥(cap w j b) := ⟨pole j, pole_cone w hr j b⟩
  let v : unitInterval × ↥(cap w j b) → E n :=
    fun z => (1 - z.1.val) • z.2.val.val + z.1.val • p.val.val
  have hv : Continuous v := by
    unfold v
    fun_prop
  have hn (z) : v z ≠ 0 := by
    rcases eq_or_lt_of_le z.1.property.1 with h | h
    · have hz := norm_eq_of_mem_sphere z.2.val
      simpa [v, ← h] using (norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero))
    · have hp : 0 < height w j (v z) := by
        unfold v
        rw [ht_add, ht_smul, ht_smul]
        exact add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.mpr z.1.property.2) z.2.property.2.1)
          (mul_pos h (pole_height w hr j))
      intro he
      simp [he, height] at hp
  let F : unitInterval × ↥(cap w j b) → ↥(cap w j b) :=
    fun z => ⟨⟨‖v z‖⁻¹ • v z, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hn z))]⟩,
      cone_smul (inv_nonneg.mpr (norm_nonneg _))
        (cone_add (cone_smul (sub_nonneg.mpr z.1.property.2) z.2.property)
          (cone_smul z.1.property.1 p.property))⟩
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨p, ⟨⟨⟨F, ?_⟩, ?_, ?_⟩⟩⟩
  · exact ((hv.norm.inv₀ fun z => norm_ne_zero_iff.mpr (hn z)).smul hv).subtype_mk _
      |>.subtype_mk _
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    simp [F, v]
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    simp [F, v]

variable {p : ℕ} [NeZero p]

private theorem re_pos (ho : Odd p) (w : C p) : 0 < 1 + (w.val : ℂ).re := by
  have hn : (1 : ℂ) + (w.val : ℂ) ≠ 0 := by
    intro h
    have hp : (w.val : ℂ) ^ p = 1 := (mem_rootsOfUnity' p w.val).mp w.property
    rw [eq_neg_of_add_eq_zero_right h, ho.neg_one_pow] at hp
    norm_num at hp
  have hs := pow_pos (norm_pos_iff.mpr hn) 2
  rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq (w.val : ℂ),
    norm_scalar] at hs
  norm_num at hs
  linarith

private theorem rotate (w : C p) (j : Fin n) (x : S n) (hx : (x.val j).im = 0) :
    height (w.val : ℂ) j (w • x).val = height (w.val : ℂ) j x.val := by
  have h : (1 + conj (w.val : ℂ)) * (w.val : ℂ) = 1 + (w.val : ℂ) := by
    rw [add_mul, one_mul, Complex.conj_mul', norm_scalar]
    simp [add_comm]
  simp only [height, smul_val, PiLp.smul_apply, smul_eq_mul]
  rw [← mul_assoc, h]
  simp [Complex.mul_re, hx]

private def idx (k i : ℕ) : Fin (k + 1) :=
  ⟨min (i / 2) k, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- At odd target indices the carrier contains its predecessor and its translate
by `w`. At positive even target indices it contains every scalar translate. -/
theorem cells {p k : ℕ} [NeZero p] (ho : Odd p) (w : C p) :
    ∃ D : ℕ → Set (S (k + 1)), (D 0).Nonempty ∧
      (∀ i : ℕ, i < 2 * k + 1 → ∀ x ∈ D i,
        x ∈ D (i + 1) ∧ w • x ∈ D (i + 1) ∧
          (Odd i → ∀ a : C p, a • x ∈ D (i + 1))) ∧
      (∀ i : ℕ, i ≤ 2 * k + 1 → IsCompact (D i) ∧ ContractibleSpace ↥(D i)) := by
  have hr := re_pos ho w
  let D (i : ℕ) := cap (w.val : ℂ) (idx k i) (i % 2 = 0)
  refine ⟨D, ⟨pole (idx k 0), pole_cone _ hr _ _⟩, ?_, fun i _ =>
    ⟨cap_compact _ _ _, cap_contractible _ hr _ _⟩⟩
  intro i hi x hx
  change cone (w.val : ℂ) (idx k i) (i % 2 = 0) x.val at hx
  by_cases hodd : Odd i
  · have hmod := Nat.odd_iff.mp hodd
    have hlt : (idx k i).val < (idx k (i + 1)).val := by
      simp only [idx]
      omega
    have hall (a : C p) : a • x ∈ D (i + 1) := by
      have hz := hx.1 _ hlt
      refine ⟨fun l hl => ?_, ?_, fun _ => ?_⟩
      · simp [hx.1 l (hlt.trans hl)]
      · simp [height, hz]
      · simp [hz]
    exact ⟨by simpa using hall 1, hall w, fun _ => hall⟩
  · have hmod := Nat.not_odd_iff.mp hodd
    have heq : idx k (i + 1) = idx k i := by
      apply Fin.ext
      simp only [idx]
      omega
    have hno : (i + 1) % 2 ≠ 0 := by omega
    have hm : w • x ∈ D (i + 1) := by
      unfold D
      rw [heq]
      refine ⟨fun l hl => by simp [hx.1 l hl], ?_, fun h => (hno h).elim⟩
      rw [rotate w _ x (hx.2.2 hmod).2]
      exact hx.2.1
    refine ⟨?_, hm, fun h => (hodd h).elim⟩
    unfold D
    rw [heq]
    exact ⟨hx.1, hx.2.1, fun h => (hno h).elim⟩

#print axioms cells

end GrossCrossings.Directional.LensCells32
