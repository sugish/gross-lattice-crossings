import GrossCrossings.Directional.LensRectFrame36
import GrossCrossings.Directional.LensArrays36
import GrossCrossings.Directional.LensConvolution36
import GrossCrossings.Directional.LensRadial36
import GrossCrossings.Directional.LensArbitrary34

/-!
# An unconditional jump at every positive prime power

A p-dimensional difference map gives a continuous, separately
homogeneous block map. Convolution of r blocks has 2r-1 output blocks.
This step is valid for every r, with no assumption on its digits.
-/

namespace GrossCrossings.Directional.LensRepeat36

open LensSphere31 LensProfile31 LensData31 LensConvolution36

variable {p : ℕ} [NeZero p]

/-- Convolution costs p(2r−1) complex coordinates. -/
theorem repeat_map (h : Difference p p p) (r : ℕ) :
    Difference p (p*r) (p*(2*r-1)) := by
  obtain ⟨B,hc,hne,he⟩ := LensRadial36.radial h
  let e := LensArrays36.blocks p r
  let d := (LensArrays36.blocks p (2*r-1)).symm
  let f : S (p*r) → Fin r → E p := fun x => e (x : E (p*r))
  let g : S (p*r) × S (p*r) → E (p*(2*r-1)) :=
    fun z => d (value B (f z.1) (f z.2))
  have cf : Continuous f := e.continuous.comp continuous_subtype_val
  have cg : Continuous g := d.continuous.comp
    ((continuous_value (r := r) B hc).comp ((cf.comp continuous_fst).prodMk
      (cf.comp continuous_snd)))
  have nf (x : S (p*r)) : f x ≠ 0 :=
    fun h0 => ne_zero_of_mem_unit_sphere x (e.map_eq_zero_iff.mp h0)
  have ng (z : S (p*r) × S (p*r)) : g z ≠ 0 :=
    fun h0 => value_ne_zero B hne (nf z.1) (nf z.2) (d.map_eq_zero_iff.mp h0)
  have hs (a b : C p) (x y : S (p*r)) :
      g (a • x, b • y) = ((a⁻¹*b).val : ℂ) • g (x,y) := by
    dsimp only [g, f]
    rw [smul_val, smul_val, map_smul, map_smul, value_smul B he, map_smul]
  refine ⟨fun z => LensShort31.toSphere (g z) (ng z), LensShort31.continuous_toSphere cg ng, ?_⟩
  intro a b x y
  apply Subtype.ext
  rw [LensShort31.toSphere_val, smul_val, LensShort31.toSphere_val, hs]
  unfold NormedSpace.normalize
  rw [norm_smul, norm_scalar, one_mul, smul_comm]

theorem gap_of_multiple (hp : p.Prime) (ho : Odd p) {q : ℕ} (hd : p ∣ q)
    (hq : p < q) (hn : ¬p ∣ (2*q).choose q) :
    T p (q-1) + ((2*p+2 : ℕ) : ℕ∞) ≤ T p q := by
  apply LensArbitrary34.gap hp.one_lt ho hn hq
  obtain ⟨r,rfl⟩ := hd
  rw [show 2*(p*r)-p = p*(2*r-1) by rw [Nat.mul_sub, Nat.mul_one, Nat.mul_left_comm]]
  exact repeat_map (LensRectFrame36.prime hp ho) r

/-- No Euler hypothesis. The bound is a constant for a fixed prime. -/
theorem all_powers (hp : p.Prime) (ho : Odd p) {a : ℕ} (ha : 1 ≤ a) :
    T p (p^a-1) + ((2*p+2 : ℕ) : ℕ∞) ≤ T p (p^a) := by
  by_cases h : a = 1
  · rw [h, pow_one]
    exact (LensInterval33.next_jump hp ho).le
  have hl : p < p^a := by
    simpa only [pow_one] using Nat.pow_lt_pow_right hp.one_lt (show 1 < a by omega)
  have hm : Difference p (p^a) (2*p^a-p) := by
    have hd : p ∣ p^a := dvd_pow_self p (by omega)
    obtain ⟨r,hr⟩ := hd
    rw [hr, show 2*(p*r)-p = p*(2*r-1) by rw [Nat.mul_sub, Nat.mul_one, Nat.mul_left_comm]]
    exact repeat_map (LensRectFrame36.prime hp ho) r
  have hq := LensDiffPlan31.from_difference hp ho (show p^a < 2*p^a-p by omega) hm
  have hb : T p (p^a-1) ≤ ((2*(2*p^a-p)-1 : ℕ) : ℕ∞) := by
    unfold T
    rw [Nat.sub_add_cancel (Nat.pow_pos hp.pos)]
    exact hq
  refine le_trans (add_le_add hb le_rfl) ?_
  rw [← Nat.cast_add, LensPowers32.at_powers hp ho,
    show 2*(2*p^a-p)-1+(2*p+2) = 4*p^a+1 by omega]

#print axioms all_powers
end GrossCrossings.Directional.LensRepeat36
