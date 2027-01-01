import GrossCrossings.Directional.LensTupleClear44
import GrossCrossings.Directional.LensTupleRelative44
import GrossCrossings.Directional.LensEndFix43

/-! # Strong relative wedge theorem on a pair of finite joins

A finite family of invariant homotopies can be separated without
changing any point already in the wedge. The label group acts on
itself by left multiplication, independently of the two base actions.
We use only the dimension of the product skeleton plus one for time.
-/

namespace GrossCrossings.Directional.LensTuple44

open LensSphere31 LensNormalize39 LensProductDomain43 LensTupleAction44 LensOrbitFold40

attribute [local instance] labelAction labelSMul continuous_label

variable {L : Type*} [Group L] [Fintype L] {p N m n : ℕ} [Fintype (C p)]

theorem relative (hd : m+1 < 4*n)
    (f : L → B p N m × unitInterval → E n × ℝ)
    (hc : ∀ i, Continuous (f i)) (hu : ∀ i z, normSq (f i z) = 1)
    (hl : ∀ i (a : C p) x t, f i (a • x,t) = f i (x,t))
    (hr : ∀ i b x t, f i (right b x,t) = f i (x,t)) :
    ∃ H : L → (B p N m × unitInterval) × unitInterval → E n × ℝ,
      (∀ i, Continuous (H i)) ∧ (∀ i z, normSq (H i z) = 1) ∧
      (∀ i (a : C p) x t u, H i ((a • x,t),u) = H i ((x,t),u)) ∧
      (∀ i b x t u, H i ((right b x,t),u) = H i ((x,t),u)) ∧
      (∀ i z, H i (z,0) = f i z) ∧
      (∀ i z, f i z = (0,-1) → ∀ u, H i (z,u) = f i z) ∧
      (∀ z, (∀ i j, i ≠ j → f i z = (0,-1) ∨ f j z = (0,-1)) →
        ∀ i u, H i (z,u) = f i z) ∧
      ∀ z i j, i ≠ j → H i (z,1) = (0,-1) ∨ H j (z,1) = (0,-1) := by
  let _ : TopologicalSpace L := ⊥
  let _ : DiscreteTopology L := ⟨rfl⟩
  let F (z : (B p N m × L) × unitInterval) := f z.1.2 (z.1.1,z.2)
  have hcF : Continuous F := by
    have h : Continuous (fun z : L × (B p N m × unitInterval) => f z.1 z.2) :=
      continuous_prod_of_discrete_left.mpr hc
    exact h.comp ((continuous_snd.comp continuous_fst).prodMk
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  have hlF (a : C p) (x : B p N m) (i t) : F ((a • x,i),t) = F ((x,i),t) := hl i a x t
  have hrF (a : C p) (x : B p N m) (i t) : F ((right a x,i),t) = F ((x,i),t) := hr i a x t
  obtain ⟨a,ha,hdist,hsep,haL,haR⟩ := LensTupleClear44.clear hd F hcF hlF hrF
  obtain ⟨H,hH,hv,h0,hfix,hs,hL,hR⟩ := LensTupleRelative44.separate F hcF
    (fun z => hu z.1.2 _) hlF hrF a ha hdist hsep haL haR
  refine ⟨fun i z => H (((z.1.1,i),z.1.2),z.2),fun i => ?_,fun _ _ => hv _,
    fun i b x t => hL b x i t,fun i b x t => hR b x i t,
    fun i z => h0 ((z.1,i),z.2),fun i z h => hfix ((z.1,i),z.2) (.inl h),?_,?_⟩
  · exact hH.comp ((((continuous_fst.comp continuous_fst).prodMk continuous_const).prodMk
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
  · rintro ⟨x,t⟩ hx i u
    have ho (b c : L) (hne : b ≠ c) :
        F (b • (x,i),t) = (0,-1) ∨ F (c • (x,i),t) = (0,-1) :=
      hx (b*i) (c*i) (fun h => hne (mul_right_cancel h))
    simpa only [one_smul] using LensEndFix43.fixed_orbit L hfix (x,i) t ho 1 u
  · rintro ⟨x,t⟩
    exact (sparse_iff (fun i x => H (((x,i),t),1))).mp (hs t) x

#print axioms relative
end GrossCrossings.Directional.LensTuple44
