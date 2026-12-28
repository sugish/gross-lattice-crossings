import GrossCrossings.Directional.HaarMarkedSection

/-! # Translation invariance of the half-open torus coordinates -/
namespace GrossCrossings.Directional.HaarMarked
open MeasureTheory Set
open scoped ENNReal
noncomputable section

private theorem split_Ico (f : ℝ → ℝ≥0∞) {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) :
    (∫⁻ x in Ico (0 : ℝ) 1, f x) =
      (∫⁻ x in Ico (0 : ℝ) c, f x) + ∫⁻ x in Ico c 1, f x := by
  have hd : Disjoint (Ico (0 : ℝ) c) (Ico c 1) :=
    Ico_disjoint_Ico.mpr ((min_le_left _ _).trans (le_max_right _ _))
  rw [← Ico_union_Ico_eq_Ico hc.1 hc.2.le, Measure.restrict_union hd measurableSet_Ico,
    lintegral_add_measure]

private theorem translate_Ico {f : ℝ → ℝ≥0∞} (hf : Measurable f) (a b c : ℝ) :
    (∫⁻ x in Ico a b, f (x + c)) = ∫⁻ y in Ico (a + c) (b + c), f y := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) c).restrict_preimage
    (measurableSet_Ico (a := a+c) (b := b+c))
  have he : (fun x => x + c) ⁻¹' Ico (a + c) (b + c) = Ico a b := by
    ext x
    simp
  rw [he] at h
  exact h.lintegral_comp hf

theorem circle {f : ℝ → ℝ≥0∞} (hf : Measurable f) (a : ℝ) :
    (∫⁻ x in Ico (0 : ℝ) 1, f (Int.fract (x + a))) = ∫⁻ x in Ico (0 : ℝ) 1, f x := by
  let c := Int.fract a
  have hc : c ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hsplit : (0 : ℝ) ≤ 1-c := sub_nonneg.mpr hc.2.le
  have hle : 1-c ≤ (1 : ℝ) := sub_le_self _ hc.1
  have he (x : ℝ) : Int.fract (x+a) = Int.fract (x+c) := by
    rw [show x+a = x+c+↑⌊a⌋ by unfold c Int.fract; ring, Int.fract_add_intCast]
  have hd : Disjoint (Ico (0 : ℝ) (1-c)) (Ico (1-c) 1) :=
    Ico_disjoint_Ico.mpr ((min_le_left _ _).trans (le_max_right _ _))
  have hlo : (∫⁻ x in Ico (0 : ℝ) (1-c), f (Int.fract (x+a))) =
      ∫⁻ x in Ico c 1, f x := by
    refine Eq.trans ?_ (show (∫⁻ x in Ico (0 : ℝ) (1-c), f (x+c)) =
      ∫⁻ x in Ico c 1, f x by simpa using translate_Ico hf 0 (1-c) c)
    apply setLIntegral_congr_fun measurableSet_Ico
    intro x hx
    have h : x+c ∈ Ico (0 : ℝ) 1 := ⟨add_nonneg hx.1 hc.1, lt_sub_iff_add_lt.mp hx.2⟩
    change f (Int.fract (x+a)) = f (x+c)
    rw [he,Int.fract_eq_self.mpr h]
  have hhi : (∫⁻ x in Ico (1-c) 1, f (Int.fract (x+a))) =
      ∫⁻ x in Ico 0 c, f x := by
    refine Eq.trans ?_ (show (∫⁻ x in Ico (1-c) 1, f (x+(c-1))) =
      ∫⁻ x in Ico 0 c, f x by rw [translate_Ico hf, show 1-c+(c-1) = 0 by ring,
        show 1+(c-1) = c by ring])
    apply setLIntegral_congr_fun measurableSet_Ico
    intro x hx
    have h : x+(c-1) ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2,hc.2]⟩
    change f (Int.fract (x+a)) = f (x+(c-1))
    rw [he,show x+c = x+(c-1)+1 by ring,Int.fract_add_one,Int.fract_eq_self.mpr h]
  rw [split_Ico f hc, ← Ico_union_Ico_eq_Ico hsplit hle,
    Measure.restrict_union hd measurableSet_Ico, lintegral_add_measure, hlo, hhi, add_comm]

def shift (m c : Mark) : Mark := (Int.fract (m.1+c.1), Int.fract (m.2+c.2))

theorem measurable_shift : Measurable (Function.uncurry shift) := by
  have hf : Measurable (Int.floor : ℝ → ℤ) := by
    apply measurable_to_countable'
    intro n
    have h : (Int.floor : ℝ → ℤ) ⁻¹' {n} = Ico (n : ℝ) (n + 1) := by
      ext x
      exact Int.floor_eq_iff
    rw [h]
    exact measurableSet_Ico
  have hc : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  have hr : Measurable (Int.fract : ℝ → ℝ) := measurable_id.sub (hc.comp hf)
  exact (hr.comp ((measurable_fst.comp measurable_fst).add
    (measurable_fst.comp measurable_snd))).prodMk (hr.comp
    ((measurable_snd.comp measurable_fst).add (measurable_snd.comp measurable_snd)))

theorem shift_mem (m c : Mark) : shift m c ∈ square :=
  ⟨⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,⟨Int.fract_nonneg _,Int.fract_lt_one _⟩⟩

/-- Lebesgue measure on the half-open square is invariant under torus translation. -/
theorem torus {f : Mark → ℝ≥0∞} (hf : Measurable f) (c : Mark) :
    (∫⁻ m in square, f (shift m c)) = ∫⁻ m in square, f m := by
  have hm : Measurable (fun m => f (shift m c)) :=
    hf.comp (measurable_shift.comp (measurable_id.prodMk measurable_const))
  rw [square, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm.aemeasurable,
    lintegral_prod _ hf.aemeasurable]
  refine Eq.trans ?_ (circle (f := fun x => ∫⁻ y in Ico (0 : ℝ) 1, f (x,y))
    hf.lintegral_prod_right' c.1)
  exact lintegral_congr fun x => circle (f := fun y => f (Int.fract (x+c.1),y))
    (hf.comp measurable_prodMk_left) c.2

/-- The translation may depend measurably on the pair. -/
theorem avg_shift {f : Pair × Mark → ℝ≥0∞} (hf : Measurable f) (c : Pair → Mark) (p : Pair) :
    avg (fun u => f (u.1,shift u.2 (c u.1))) p = avg f p :=
  torus (f := fun m => f (p,m)) (hf.comp measurable_prodMk_left) (c p)

end
end GrossCrossings.Directional.HaarMarked
