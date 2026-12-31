import GrossCrossings.Directional.LensSphere31
import GrossCrossings.Directional.LensShort31

/-!
# Pairing sparse equivariant labels on a topological space

The degree sums are complex numbers whose `p`-th powers are nonnegative
real numbers. Pair even and odd degrees using a fixed `p`-th root of `-1`
so the two contributions cannot cancel, for any positive group order.
-/

noncomputable section

namespace GrossCrossings.Directional.LensLocal37

open LensSphere31

variable {p m : ℕ} {X I : Type*} [Fintype I]

private def arrow (w : I → X → ℝ) (d : I → Fin (2 * m)) (a : I → C p)
    (k : Fin (2 * m)) (x : X) : ℂ :=
  ∑ i, if d i = k then (w i x : ℂ) * ((a i).val : ℂ) else 0

private theorem arrow_cont [TopologicalSpace X] {w : I → X → ℝ} (d : I → Fin (2 * m)) (a : I → C p)
    (hw : ∀ i, Continuous (w i)) (k : Fin (2 * m)) :
    Continuous (arrow w d a k) := by
  unfold arrow
  apply continuous_finsetSum
  intro i _
  by_cases h : d i = k
  · simp only [if_pos h]
    exact (Complex.continuous_ofReal.comp (hw i)).mul continuous_const
  · simp only [if_neg h]
    exact continuous_const

private theorem arrow_act {w : I → X → ℝ} {d : I → Fin (2 * m)} {a : I → C p}
    {x y : X} {t : C p} (σ : Equiv.Perm I) (hw : ∀ i, w (σ i) y = w i x)
    (hd : ∀ i, d (σ i) = d i) (ha : ∀ i, a (σ i) = t * a i) (k : Fin (2 * m)) :
    arrow w d a k y = (t.val : ℂ) * arrow w d a k x := by
  unfold arrow
  rw [Finset.mul_sum]
  symm
  refine Fintype.sum_equiv σ _ _ fun i => ?_
  simp only [hw, hd, ha]
  split
  · change _ = (w i x : ℂ) * ((t.val : ℂ) * ((a i).val : ℂ))
    rw [mul_left_comm]
  · rw [mul_zero]

private theorem power_pos {w : I → X → ℝ} {d : I → Fin (2 * m)} (a : I → C p)
    (hn : ∀ i x, 0 ≤ w i x)
    (hu : ∀ x i j, d i = d j → 0 < w i x → 0 < w j x → i = j)
    {i : I} {k : Fin (2 * m)} {x : X} (hd : d i = k) (hi : 0 < w i x) :
    0 < ((arrow w d a k x) ^ p).re := by
  have h : arrow w d a k x = (w i x : ℂ) * ((a i).val : ℂ) := by
    unfold arrow
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), if_pos hd]
    intro j _ hji
    split
    · rename_i hj
      have hz : w j x = 0 := le_antisymm
        (not_lt.mp (fun hp => hji (hu x j i (hj.trans hd.symm) hp hi))) (hn j x)
      rw [hz, Complex.ofReal_zero, zero_mul]
    · rfl
  rw [h, mul_pow, (mem_rootsOfUnity' p (a i).val).mp (a i).property, mul_one,
    ← Complex.ofReal_pow, Complex.ofReal_re]
  exact pow_pos hi _

variable [NeZero p]

private theorem power_nonneg {w : I → X → ℝ} {d : I → Fin (2 * m)} (a : I → C p)
    (hn : ∀ i x, 0 ≤ w i x)
    (hu : ∀ x i j, d i = d j → 0 < w i x → 0 < w j x → i = j)
    (k : Fin (2 * m)) (x : X) : 0 ≤ ((arrow w d a k x) ^ p).re := by
  by_cases h : ∃ i, d i = k ∧ 0 < w i x
  · obtain ⟨i, hd, hi⟩ := h
    exact (power_pos a hn hu hd hi).le
  have hz : arrow w d a k x = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    split
    · rename_i hd
      have he : w i x = 0 :=
        le_antisymm (not_lt.mp (fun hi => h ⟨i, hd, hi⟩)) (hn i x)
      rw [he, Complex.ofReal_zero, zero_mul]
    · rfl
  rw [hz, zero_pow (NeZero.ne p), Complex.zero_re]

private def deg (j : Fin m) (s : Fin 2) : Fin (2 * m) := ⟨2 * j.val + s.val, by omega⟩

private def raw (η : ℂ) (w : I → X → ℝ) (d : I → Fin (2 * m)) (a : I → C p)
    (x : X) : E m :=
  WithLp.toLp 2 (fun j => arrow w d a (deg j 0) x - η * arrow w d a (deg j 1) x)

private theorem raw_ne {η : ℂ} (hη : η ^ p = -1) {w : I → X → ℝ} {d : I → Fin (2 * m)}
    (a : I → C p) (hn : ∀ i x, 0 ≤ w i x) (hp : ∀ x, ∃ i, 0 < w i x)
    (hu : ∀ x i j, d i = d j → 0 < w i x → 0 < w j x → i = j)
    (x : X) : raw η w d a x ≠ 0 := by
  obtain ⟨i, hi⟩ := hp x
  let j : Fin m := ⟨(d i).val / 2, by omega⟩
  have hs : d i = deg j 0 ∨ d i = deg j 1 := by
    have he : (d i).val = 2 * j.val + 0 ∨ (d i).val = 2 * j.val + 1 := by
      dsimp only [j]
      omega
    exact he.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
  intro hz
  have h : arrow w d a (deg j 0) x - η * arrow w d a (deg j 1) x = 0 :=
    congrArg (fun v : E m => v j) hz
  have he : ((arrow w d a (deg j 0) x) ^ p).re = -((arrow w d a (deg j 1) x) ^ p).re := by
    rw [sub_eq_zero.mp h, mul_pow, hη, neg_one_mul, Complex.neg_re]
  rcases hs with h0 | h1
  · exact (power_pos a hn hu h0 hi).not_ge
      (he.le.trans (neg_nonpos.mpr (power_nonneg a hn hu _ x)))
  · exact (power_pos a hn hu h1 hi).not_ge
      (neg_nonneg.mp ((power_nonneg a hn hu _ x).trans he.le))

/-- Pair the `2 * m` degree sums and normalize. No group law on the domain
maps or their index permutations is needed for this transformation formula. -/
theorem difference [TopologicalSpace X]
    (act : C p → C p → X → X) (σ : C p → C p → Equiv.Perm I)
    (w : I → X → ℝ) (d : I → Fin (2 * m)) (a : I → C p)
    (hw : ∀ i, Continuous (w i)) (hn : ∀ i x, 0 ≤ w i x)
    (hp : ∀ x, ∃ i, 0 < w i x)
    (hu : ∀ x i j, d i = d j → 0 < w i x → 0 < w j x → i = j)
    (hst : ∀ u v i x, w (σ u v i) (act u v x) = w i x)
    (hd : ∀ u v i, d (σ u v i) = d i)
    (ha : ∀ u v i, a (σ u v i) = (u⁻¹ * v) * a i) :
    ∃ f : X → S m, Continuous f ∧ ∀ u v x, f (act u v x) = (u⁻¹ * v) • f x := by
  let η := Complex.exp (Complex.log (-1) / (p : ℂ))
  have hη : η ^ p = -1 := by
    have h : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    rw [show η = _ from rfl, ← Complex.exp_nat_mul, mul_div_cancel₀ _ h,
      Complex.exp_log (neg_ne_zero.mpr one_ne_zero)]
  have hc : Continuous (raw η w d a) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin m => ℂ)).comp
      (continuous_pi fun j => (arrow_cont d a hw (deg j 0)).sub
        (continuous_const.mul (arrow_cont d a hw (deg j 1))))
  have he (u v : C p) (x : X) :
      raw η w d a (act u v x) = ((u⁻¹ * v).val : ℂ) • raw η w d a x := by
    have h := arrow_act (x := x) (y := act u v x) (σ u v)
      (fun i => hst u v i x) (hd u v) (ha u v)
    apply PiLp.ext
    intro j
    change arrow w d a (deg j 0) (act u v x) - η * arrow w d a (deg j 1) (act u v x) =
      ((u⁻¹ * v).val : ℂ) * (arrow w d a (deg j 0) x - η * arrow w d a (deg j 1) x)
    rw [h, h, mul_sub, mul_left_comm η]
  have hne := raw_ne hη a hn hp hu
  refine ⟨fun x => LensShort31.toSphere _ (hne x), LensShort31.continuous_toSphere hc hne, ?_⟩
  intro u v x
  apply Subtype.ext
  rw [LensShort31.toSphere_val, smul_val, LensShort31.toSphere_val, he]
  unfold NormedSpace.normalize
  rw [norm_smul, norm_scalar, one_mul, smul_comm]

#print axioms difference

end GrossCrossings.Directional.LensLocal37
