import GrossCrossings.Directional.FiveFrames
import Mathlib.Tactic.Ring

/-!
# Uniqueness of the type under unimodular transformations

The columns of the inverse matrix are computed by Cramer's rule. If two
models gave the same configuration, composing one map with the inverse of
the other would identify the two standard models. The last finite test is
only over these five models.
-/

namespace GrossCrossings.Directional.Five

theorem normalize_opp (x : Vec) : normalize (opp x) = normalize x := by
  obtain ⟨a,b,c⟩ := x
  by_cases h : Positive (opp (a,b,c)) <;> by_cases k : Positive (a,b,c) <;>
    simp only [normalize, h, k, if_true, if_false] <;>
    simp [Positive, opp] at * <;> omega

theorem act_normal (a b c x : Vec) :
    normalize (act a b c (normalize x)) = normalize (act a b c x) := by
  unfold normalize at * -- split the input sign first
  by_cases hx : Positive x
  · rw [if_pos hx]
  · rw [if_neg hx]
    have h : act a b c (opp x) = opp (act a b c x) := by
      simp only [opp, act, Prod.mk.injEq]
      constructor
      · ring
      · constructor <;> ring
    rw [h]
    exact normalize_opp _

theorem compose (a b c x y z v : Vec) :
    act a b c (act x y z v) = act (act a b c x) (act a b c y) (act a b c z) v := by
  simp only [act, Prod.mk.injEq]
  constructor
  · ring
  · constructor <;> ring

theorem det_mul (a b c x y z : Vec) :
    det (act a b c x) (act a b c y) (act a b c z) = det a b c * det x y z := by
  simp only [act, det]
  ring

def dual (a b c x : Vec) : Vec := (det x b c, det a x c, det a b x)

theorem dual_act {a b c : Vec} (h : det a b c = 1) (x : Vec) :
    act (dual a b c e₁) (dual a b c e₂) (dual a b c e₃) (act a b c x) = x := by
  have he : act (dual a b c e₁) (dual a b c e₂) (dual a b c e₃) (act a b c x) =
      (det a b c * x.1, det a b c * x.2.1, det a b c * x.2.2) := by
    simp only [dual, act, det, e₁, e₂, e₃, Prod.mk.injEq]
    constructor
    · ring
    · constructor <;> ring
  rw [he,h]
  simp

theorem dual_det {a b c : Vec} (h : det a b c = 1) :
    det (dual a b c e₁) (dual a b c e₂) (dual a b c e₃) = 1 := by
  have aux := det_mul (dual a b c e₁) (dual a b c e₂) (dual a b c e₃)
    (act a b c e₁) (act a b c e₂) (act a b c e₃)
  rw [dual_act h, dual_act h, dual_act h, det_mul a b c, h] at aux
  have hd : det e₁ e₂ e₃ = 1 := by decide +kernel
  simpa [hd] using aux.symm

theorem model_positive (k : Shape) : ∀ v ∈ model k, Positive v := by
  cases k <;> decide +kernel

def push (a b c : Vec) (s : List Vec) : List Vec :=
  s.map fun v => normalize (act a b c v)

theorem pullback {s : List Vec} {k : Shape} {a b c : Vec}
    (hd : det a b c = 1) (he : ∀ v, v ∈ s ↔ v ∈ image k a b c) (v : Vec) :
    v ∈ model k ↔ v ∈ push (dual a b c e₁) (dual a b c e₂) (dual a b c e₃) s := by
  simp only [push, List.mem_map, he, image]
  constructor
  · intro hv
    refine ⟨_,⟨v,hv,rfl⟩,?_⟩
    rw [act_normal,dual_act hd]
    exact if_pos (model_positive k v hv)
  · rintro ⟨_,⟨x,hx,rfl⟩,hv⟩
    rw [act_normal,dual_act hd] at hv
    have hn : normalize x = x := if_pos (model_positive k x hx)
    rwa [← hv,hn]

theorem push_image {s : List Vec} {k : Shape} {x y z : Vec}
    (he : ∀ v, v ∈ s ↔ v ∈ image k x y z) (a b c v : Vec) :
    v ∈ push a b c s ↔ v ∈ image k (act a b c x) (act a b c y) (act a b c z) := by
  simp only [push, List.mem_map, he, image]
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,hv⟩
    exact ⟨u,hu,by rwa [act_normal,compose] at hv⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨_,⟨u,hu,rfl⟩,by rw [act_normal,compose]⟩

set_option maxHeartbeats 4000000 in
theorem distinct (i j : Shape) (hne : i ≠ j) : matrices (model i) j = [] := by
  cases i <;> cases j <;> first | exact (hne rfl).elim | decide +kernel

theorem unique {i j : Shape} {s : List Vec} (hi : Represents s i) (hj : Represents s j) :
    i = j := by
  obtain ⟨a,b,c,hd,he⟩ := hi
  obtain ⟨x,y,z,hf,hg⟩ := hj
  let f := act (dual a b c e₁) (dual a b c e₂) (dual a b c e₃)
  have h : (f x, f y, f z) ∈ matrices (model i) j := by
    apply matrix_iff.mpr
    refine ⟨?_,fun v => (pullback hd he v).trans (push_image hg _ _ _ v)⟩
    unfold f
    rw [det_mul, dual_det hd, hf, one_mul]
  by_contra hne
  rw [distinct _ _ hne] at h
  contradiction

theorem subset_type {s t : List Vec} (hs : s ∈ configs) (ht : t ∈ fullSets s) (k : Shape) :
    Represents t k ↔ shape t = k := by
  have hw := subset_orbit hs ht
  exact ⟨unique hw, fun he => he ▸ hw⟩

end GrossCrossings.Directional.Five
