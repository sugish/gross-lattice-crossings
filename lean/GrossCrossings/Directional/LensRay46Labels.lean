import GrossCrossings.Directional.LensRay46Indep

/-! # Equivariant linear test functions on one finite join

The formula with all labels makes continuity and equivariance immediate.
For counting zeros, the same formula reduces to one label per active slot.
-/

noncomputable section
namespace GrossCrossings.Directional.LensRay46Avoid

open LensSphere31 LensJoinAction41 LensJoinDim41 LensFactor45

variable {p N n : ℕ} [Fintype (C p)]

def test (side : Bool) (v : Fin N → Fin n → ℂ) (x : J p N) (i : Fin n) : ℂ :=
  ∑ j, ∑ g, x.val j g • (((χ side g).val : ℂ) * v j i)

theorem test_cont (side : Bool) (v : Fin N → Fin n → ℂ) :
    Continuous (test (p := p) side v) :=
  continuous_pi fun i => continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun g _ => by
      have hw : Continuous (fun x : J p N => x.val j g) :=
        (continuous_apply g).comp ((continuous_apply j).comp continuous_subtype_val)
      exact hw.smul (continuous_const (y := ((χ side g).val : ℂ) * v j i))

theorem test_act (side : Bool) (v : Fin N → Fin n → ℂ) (a : C p) (x : J p N) (i : Fin n) :
    test side v (act a x) i = ((χ side a).val : ℂ) * test side v x i := by
  have mul (g : C p) : ((χ side (a * g)).val : ℂ) =
      ((χ side a).val : ℂ) * ((χ side g).val : ℂ) := by
    have h : χ side (a*g) = χ side a * χ side g := by cases side <;> simp [χ, mul_comm]
    rw [h]
    rfl
  unfold test
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft a)
    (fun g => (act a x).val j g • (((χ side g).val : ℂ) * v j i))]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Equiv.coe_mulLeft, act_apply, mul, mul_assoc, mul_smul_comm]

/-- Every unused slot receives the identity label. -/
def label (x : J p N) (j : Fin N) : C p := by
  classical
  exact if h : ∃ g, 0 < x.val j g then h.choose else 1

theorem only_label (x : J p N) (j : Fin N) {g : C p} (hg : g ≠ label x j) :
    x.val j g = 0 := by
  refine le_antisymm (le_of_not_gt fun h => ?_) (x.property.nonneg j g)
  have he : ∃ k, 0 < x.val j k := ⟨g,h⟩
  have hl : 0 < x.val j (label x j) := by
    rw [label, dif_pos he]
    exact he.choose_spec
  exact hg (x.property.single j g _ h hl)

theorem mass_label (x : J p N) (j : Fin N) : mass x j = x.val j (label x j) :=
  Finset.sum_eq_single (label x j) (fun _ _ h => only_label x j h)
    (fun h => (h (Finset.mem_univ _)).elim)

theorem mass_off (x : J p N) {j : Fin N} (hj : j ∉ active x.val) : mass x j = 0 :=
  le_antisymm (le_of_not_gt (fun hp => hj (mem_active.mpr hp))) (mass_nonneg x j)

theorem mass_total (x : J p N) : ∑ i ∈ active x.val, mass x i = 1 :=
  (Finset.sum_subset (Finset.subset_univ _) (fun _ _ h => mass_off x h)).trans x.property.sum_one

theorem ext_label {x y : J p N} (h : label x = label y)
    (hm : ∀ i, mass x i = mass y i) : x = y := by
  apply Subtype.ext
  funext i g
  by_cases hg : g = label x i
  · rw [hg, ← mass_label, hm, h, ← mass_label]
  rw [only_label x i hg, only_label y i (h ▸ hg)]

theorem test_sum (side : Bool) (v : Fin N → Fin n → ℂ) (x : J p N) (i : Fin n) :
    test side v x i = ∑ j ∈ active x.val,
      mass x j • (((χ side (label x j)).val : ℂ) * v j i) := by
  rw [Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by
    rw [mass_off x hj, zero_smul])]
  unfold test
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mass_label]
  exact Finset.sum_eq_single (label x j) (fun _ _ h => by rw [only_label x j h, zero_smul])
    (fun h => (h (Finset.mem_univ _)).elim)

theorem zero_sum {side : Bool} {v : Fin N → Fin n → ℂ} {x : J p N}
    {I : Finset (Fin n)} (h : ∀ i ∈ I, test side v x i = 0) :
    ∑ j ∈ active x.val, mass x j • project side I (label x j) (v j) = 0 := by
  funext i
  rw [Finset.sum_apply]
  exact (test_sum side v x i.val).symm.trans (h i.val i.property)

#print axioms test_act
#print axioms zero_sum

end GrossCrossings.Directional.LensRay46Avoid
