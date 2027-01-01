import GrossCrossings.Directional.LensBased44
import GrossCrossings.Directional.LensPhases40

/-! # Comparing two representatives at a common height

Both maps are first deformed to the same height before normalization.
This height is negative at south and positive on the common north locus.
The horizontal interpolation therefore only needs to avoid zero along
one level set. Every deformation fixes the common south locus.
-/

noncomputable section
namespace GrossCrossings.Directional.LensCompare45

open LensSphere31 LensNormalize39 LensBased44 LensJoinDim41 LensProductDomain43

variable {n : ℕ} {a : ℝ}

private def level (a : ℝ) (u v : E n × ℝ) : ℝ :=
  (min u.2 v.2 - a) / (1 + a)

private def slide (a : ℝ) (u v : E n × ℝ) (t : unitInterval) : E n × ℝ :=
  (u.1, (1 - (t : ℝ)) * u.2 + (t : ℝ) * level a u v)

private theorem level_south (ha : -1 < a) :
    level a ((0,-1) : E n × ℝ) (0,-1) = -1 := by
  simp only [level, min_self]
  rw [div_eq_iff (show 1 + a ≠ 0 by linarith)]
  ring

private theorem slide_ne (ha : -1 < a) (ha' : a < 1) {u v : E n × ℝ}
    (hu : normSq u = 1) (hn : u = (0,1) → v = (0,1)) (t : unitInterval) :
    slide a u v t ≠ 0 := by
  intro he
  have h₁ : u.1 = 0 := congrArg Prod.fst he
  have h₂ : (1 - (t : ℝ)) * u.2 + (t : ℝ) * level a u v = 0 := congrArg Prod.snd he
  have hp : 0 < 1 + a := by linarith
  simp only [normSq, h₁, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at hu
  rcases sq_eq_one_iff.mp hu with h | h
  · have hl : 0 < level a u v := by
      unfold level
      rw [h, hn (Prod.ext h₁ h), min_self]
      exact div_pos (sub_pos.mpr ha') hp
    rw [h] at h₂
    rcases t.property.1.eq_or_lt with ht | ht
    · simp [← ht] at h₂
    · linarith [mul_pos ht hl, t.property.2]
  · have hl : level a u v < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr ((min_le_left u.2 v.2).trans_lt (h ▸ ha))) hp
    rw [h] at h₂
    rcases t.property.1.eq_or_lt with ht | ht
    · simp [← ht] at h₂
    · linarith [mul_neg_of_pos_of_neg ht hl, t.property.2]

variable {p N m s : ℕ} [Fintype (C p)]

private theorem adjust (f g : Rep p N m n s)
    (hn : ∀ x, f.val x = (0,1) → g.val x = (0,1)) (ha : -1 < a) (ha' : a < 1) :
    ∃ u : Rep p N m n s, Rel f u ∧
      ∀ x, u.val x = LensNormalize39.normalize ((f.val x).1, level a (f.val x) (g.val x)) := by
  let R (z : B p N m × unitInterval) := slide a (f.val z.1) (g.val z.1) z.2
  have hR : Continuous R := by
    have hf := f.cont
    have hg := g.cont
    unfold R slide level
    fun_prop
  have hne (z) : R z ≠ 0 := slide_ne ha ha' (f.unit z.1) (hn z.1) z.2
  let F (z) := LensNormalize39.normalize (R z)
  have hc : Continuous F := continuous_normalize hR hne
  have hu (z) : normSq (F z) = 1 := normSq_normalize (hne z)
  have hl (b : C p) x t : F (b • x,t) = F (x,t) := by
    simp only [F, R, f.left, g.left]
  have hr b x t : F (right b x,t) = F (x,t) := by
    simp only [F, R, f.rightInv, g.rightInv]
  have hs (x : B p N m) (hx : dim x.val.1.val + dim x.val.2.val ≤ s) (t) :
      F (x,t) = (0,-1) := by
    simp only [F, R, f.low x hx, g.low x hx, slide, level_south ha]
    rw [show (1 - (t : ℝ)) * -1 + (t : ℝ) * -1 = -1 by ring]
    exact normalize_of_unit (by simp [normSq])
  let u : Rep p N m n s := ⟨fun x => F (x,1),
    hc.comp (continuous_id.prodMk continuous_const), fun _ => hu _,
    fun _ _ => hl _ _ _, fun _ _ => hr _ _ _, fun x hx => hs x hx _⟩
  refine ⟨u, ⟨F,hc,hu,hl,hr,?_,fun _ => rfl,hs⟩,?_⟩
  · intro x
    simp [F, R, slide, normalize_of_unit (f.unit x)]
  · intro x
    simp [u, F, R, slide]

/-- Horizontal interpolation is tested only where the smaller height equals
the cutoff. The maps can have arbitrary values elsewhere away from the poles. -/
theorem compare (f g : Rep p N m n s)
    (hn : ∀ x, f.val x = (0,1) ↔ g.val x = (0,1)) {a : ℝ}
    (ha : -1 < a) (ha' : a < 1) (c : Path ((1 : ℂ), (0 : ℂ)) (0, 1))
    (h : ∀ x, min (f.val x).2 (g.val x).2 - a = 0 → ∀ t,
      (c t).1 • (f.val x).1 + (c t).2 • (g.val x).1 ≠ 0) : Rel f g := by
  obtain ⟨u,hu,hu'⟩ := adjust f g (fun x => (hn x).mp) ha ha'
  obtain ⟨v,hv,hv'⟩ := adjust g f (fun x => (hn x).mpr) ha ha'
  refine hu.trans (Rel.trans ?_ hv.symm)
  let R (z : B p N m × unitInterval) : E n × ℝ :=
    ((c z.2).1 • (f.val z.1).1 + (c z.2).2 • (g.val z.1).1, level a (f.val z.1) (g.val z.1))
  have hc : Continuous R := by
    have hf := f.cont
    have hg := g.cont
    unfold R level
    fun_prop
  have he (z) : R z ≠ 0 := by
    intro hz
    have hl : level a (f.val z.1) (g.val z.1) = 0 := congrArg Prod.snd hz
    exact h z.1 ((div_eq_zero_iff.mp hl).resolve_right (by linarith)) z.2 (congrArg Prod.fst hz)
  refine ⟨fun z => LensNormalize39.normalize (R z), continuous_normalize hc he,
    fun z => normSq_normalize (he z), ?_, ?_, ?_, ?_, ?_⟩
  · intro b x t
    simp only [R, f.left, g.left]
  · intro b x t
    simp only [R, f.rightInv, g.rightInv]
  · intro x
    simp [R, hu' x]
  · intro x
    simp [R, hv' x, level, min_comm]
  · intro x hx t
    simp only [R, f.low x hx, g.low x hx, smul_zero, zero_add, level_south ha]
    exact normalize_of_unit (by simp [normSq])

#print axioms compare

end GrossCrossings.Directional.LensCompare45
