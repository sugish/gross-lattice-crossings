import GrossCrossings.Directional.LensJoinContract43
import GrossCrossings.Directional.LensFactorLift42
import GrossCrossings.Directional.LensJoinLift42

/-!
# Relative nullhomotopies before orbit separation

On one join, contract the k-skeleton in the (k+1)-skeleton. On the
product, contract only the first factor. This keeps invariance under
the second group, but also leaves a possible top-dimensional second
factor. Its endpoint value requires a separate hypothesis.
-/

namespace GrossCrossings.Directional.LensUpstairs43

open LensSphere31 LensJoinDim41 LensNormalize39 LensFactorLift42 LensJoinModel41

variable {p N n m k s : ℕ} [Fintype (C p)]

/-- No invariance is required or asserted on the contracting factor. -/
theorem factor (hs : s+1 < k) (hkm : k < m) (hkN : k+1 < N)
    {f : X p N m → E n × ℝ} (hf : Continuous f) (hu : ∀ x, normSq (f x) = 1)
    (hl : ∀ x, dim x.val.val < k → f x = (0,-1)) :
    ∃ H : X p N k × unitInterval → E n × ℝ,
      Continuous H ∧ (∀ z, normSq (H z) = 1) ∧
      (∀ x, H (x,0) = f ⟨x.val,x.property.trans hkm.le⟩) ∧
      (∀ x, H (x,1) = (0,-1)) ∧ ∀ x, dim x.val.val ≤ s → ∀ t, H (x,t) = (0,-1) := by
  obtain ⟨v,hv,C,hC,h₀,h₁,hd⟩ := LensJoinContract43.contract p N k hkN
  let F (z : X p N k × unitInterval) : X p N m :=
    ⟨C z,(hd z.1 z.2).trans ((Nat.succ_le_succ z.1.property).trans hkm)⟩
  refine ⟨f ∘ F,hf.comp (hC.subtype_mk _),fun z => hu (F z),?_,?_,?_⟩
  · intro x
    exact congrArg f (Subtype.ext (h₀ x))
  · intro x
    apply hl
    change dim (C (x,1)).val < k
    rw [h₁ x,hv]
    omega
  · intro x hx t
    exact hl (F (x,t)) (lt_of_le_of_lt ((hd x t).trans (Nat.succ_le_succ hx)) hs)

variable [NeZero p]

/-- The input is defined through at least k+1. Above height k-1 the
only extra vanishing condition concerns a vertex times a k-face. -/
theorem pair (hs : s+1 < k) (hkm : k < m) (hkN : k+1 < N)
    {f : ↥(lowSet p N m) → E n × ℝ} (hf : Continuous f) (hu : ∀ x, normSq (f x) = 1)
    (he : ∀ (b : C p) (x y : ↥(lowSet p N m)), MovesBy 1 b x.val y.val → f y = f x)
    (hl : ∀ x, ht x.val < k → f x = (0,-1))
    (hend : ∀ x, dim x.val.1 = 0 → dim x.val.2 = k → f x = (0,-1)) :
    ∃ H : ↥(lowSet p N k) × unitInterval → E n × ℝ,
      Continuous H ∧ (∀ z, normSq (H z) = 1) ∧
      (∀ (b : C p) (x y : ↥(lowSet p N k)), MovesBy 1 b x.val y.val →
        ∀ t, H (y,t) = H (x,t)) ∧
      (∀ x, H (x,0) = f (LensJoinLift42.incl hkm.le x)) ∧
      (∀ x, H (x,1) = (0,-1)) ∧ ∀ x, ht x.val ≤ s → ∀ t, H (x,t) = (0,-1) := by
  obtain ⟨v,hv,C,hC,h₀,h₁,hd⟩ := LensJoinContract43.contract p N k hkN
  let a (x : ↥(lowSet p N k)) : X p N k :=
    ⟨⟨x.val.1,x.property.1.1⟩,(Nat.le_add_right _ _).trans x.property.2⟩
  have ha : Continuous a :=
    (continuous_subtype_val.fst.subtype_mk _).subtype_mk _
  let U (z : ↥(lowSet p N k) × unitInterval) := C (a z.1,z.2)
  have hU : Continuous U := hC.comp ((ha.comp continuous_fst).prodMk continuous_snd)
  have hdim (x : ↥(lowSet p N k)) (t : unitInterval) :
      dim (U (x,t)).val + dim x.val.2 ≤ ht x.val + 1 := by
    have h : dim (U (x,t)).val ≤ dim x.val.1 + 1 := hd (a x) t
    unfold ht
    omega
  let F (z : ↥(lowSet p N k) × unitInterval) : ↥(lowSet p N m) :=
    ⟨((U z).val,z.1.val.2),⟨(U z).property,z.1.property.1.2⟩,
      (hdim z.1 z.2).trans ((Nat.succ_le_succ z.1.property.2).trans hkm)⟩
  have hF : Continuous F :=
    ((continuous_subtype_val.comp hU).prodMk
      (continuous_subtype_val.comp continuous_fst).snd).subtype_mk _
  refine ⟨f ∘ F,hf.comp hF,fun z => hu (F z),?_,?_,?_,?_⟩
  · intro b x y h t
    have hxy : a y = a x := by
      refine Subtype.ext (Subtype.ext ?_)
      funext i g
      simpa only [one_mul] using h.1 i g
    apply he b (F (x,t)) (F (y,t))
    refine ⟨?_,h.2⟩
    intro i g
    change (C (a y,t)).val i (1*g) = (C (a x,t)).val i g
    rw [hxy, one_mul]
  · intro x
    exact congrArg f (Subtype.ext (Prod.ext (congrArg Subtype.val (h₀ (a x))) rfl))
  · intro x
    have hx : dim (F (x,1)).val.1 = 0 := by
      change dim (C (a x,1)).val = 0
      rw [h₁ (a x),hv]
    have hy : dim (F (x,1)).val.2 ≤ k :=
      (Nat.le_add_left _ _).trans x.property.2
    rcases hy.eq_or_lt with h | h
    · exact hend (F (x,1)) hx h
    · apply hl (F (x,1))
      rw [ht,hx,zero_add]
      exact h
  · intro x hx t
    exact hl (F (x,t)) (lt_of_le_of_lt ((hdim x t).trans (Nat.succ_le_succ hx)) hs)

#print axioms factor
#print axioms pair

end GrossCrossings.Directional.LensUpstairs43
