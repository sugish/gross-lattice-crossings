import GrossCrossings.Directional.WindowFlats
import GrossCrossings.Directional.WindowWeisner

/-!
# Supports yield distinct avoiding hyperplanes

In reverse inclusion the meet of two generated spaces is their sum.
Each nonzero coefficient of an extra vector gives a distinct hyperplane
whose sum with the extra line is the whole generated space.
-/

namespace GrossCrossings.Directional.WindowFlats

open Submodule Finset WindowWeisner WindowInversion

variable {K : Type*} [Field K] {E : Type*} [AddCommGroup E] [Module K E]
    {S : Set E}

instance : SemilatticeInf (Flat K S) where
  toPartialOrder := inferInstance
  inf X Y := ⟨X.space ⊔ Y.space, by
    refine sup_le (X.generated.trans (span_mono ?_)) (Y.generated.trans (span_mono ?_))
    · exact fun _ hx => ⟨hx.1, (show X.space ≤ X.space ⊔ Y.space from le_sup_left) hx.2⟩
    · exact fun _ hy => ⟨hy.1, (show Y.space ≤ X.space ⊔ Y.space from le_sup_right) hy.2⟩⟩
  inf_le_left X Y := (show X.space ≤ X.space ⊔ Y.space from le_sup_left)
  inf_le_right X Y := (show Y.space ≤ X.space ⊔ Y.space from le_sup_right)
  le_inf X Y Z h k :=
    sup_le (show Y.space ≤ X.space from h) (show Z.space ≤ X.space from k)

def extraLine (x : E) (hx : x ∈ S) : Flat K S where
  space := span K {x}
  generated := span_mono (by
    rintro _ h
    rw [Set.mem_singleton_iff] at h
    subst_vars
    exact ⟨hx, subset_span (Set.mem_singleton _)⟩)

variable {n : ℕ} (v : Fin n → E) (hv : ∀ i, v i ∈ S)
    (hi : LinearIndependent K v)

include hi in
theorem omit_ne (i : Fin n) : restore (K := K) v hv {i} ≠ ⊥ := by
  intro h
  have hm : v i ∈ (⊥ : Flat K S).space := subset_span (hv i)
  rw [← h] at hm
  have hn : i ∈ deleted v (restore (K := K) v hv {i}) := by
    rw [deleted_restore v hv hi]
    simp
  exact (mem_deleted v _ _).mp hn hm

theorem omit_meet (hs : span K S ≤ span K (Set.range v))
    (x : E) (hx : x ∈ S) (c : Fin n → K) (hc : ∑ j, c j • v j = x)
    (i : Fin n) (hci : c i ≠ 0) :
    restore v hv {i} ⊓ extraLine (K := K) x hx = ⊥ := by
  let W := (restore (K := K) v hv {i}).space ⊔ (extraLine (K := K) x hx).space
  have hmem : ∀ j, j ≠ i → v j ∈ W := by
    intro j hj
    have hm : v j ∈ (restore (K := K) v hv {i}).space :=
      subset_span ⟨j, by simpa using hj, rfl⟩
    exact (show (restore (K := K) v hv {i}).space ≤ W from le_sup_left) hm
  have hsum : ∑ j ∈ univ.erase i, c j • v j ∈ W := by
    exact W.sum_mem fun j hj => W.smul_mem _ (hmem j (mem_erase.mp hj).1)
  have hxW : x ∈ W :=
    (show (extraLine (K := K) x hx).space ≤ W from le_sup_right)
      (subset_span (Set.mem_singleton _))
  have he : c i • v i ∈ W := by
    rw [← hc, ← add_sum_erase _ _ (mem_univ i)] at hxW
    exact (W.add_mem_iff_left hsum).mp hxW
  have hx' : v i ∈ W := by
    simpa only [smul_smul, inv_mul_cancel₀ hci, one_smul] using W.smul_mem (c i)⁻¹ he
  refine le_bot_iff.mp (show span K S ≤ W from hs.trans (span_le.mpr ?_))
  rintro _ ⟨j, rfl⟩
  by_cases h : j = i
  · exact h ▸ hx'
  · exact hmem j h

variable [Fintype (Flat K S)] [DecidableEq (Flat K S)] [DecidableEq K]

include hi hv in
theorem support_bound (hs : span K S ≤ span K (Set.range v))
    (x : E) (hx : x ∈ S) (c : Fin n → K) (hc : ∑ j, c j • v j = x) :
    (univ.filter (fun i => c i ≠ 0)).card ≤
      (avoiding (extraLine (K := K) x hx)).card := by
  refine card_le_card_of_injOn (fun i => restore (K := K) v hv {i}) ?_ ?_
  · intro i h
    exact mem_erase.mpr ⟨omit_ne v hv hi i, mem_filter.mpr
      ⟨mem_univ _, omit_meet v hv hs x hx c hc i (mem_filter.mp h).2⟩⟩
  · intro i _ j _ hij
    have h := congrArg (deleted v) hij
    simpa only [deleted_restore v hv hi, singleton_inj] using h

variable [LocallyFiniteOrder (Flat K S)] [DecidableLE (Flat K S)]

include hi hv in
/-- The strengthened induction step with an explicit extra vector.
The two induction hypotheses concern the quotient and the proper flats. -/
theorem support_lower (hs : span K S ≤ span K (Set.range v))
    (x : E) (hx : x ∈ S) (c : Fin n → K) (hc : ∑ i, c i • v i = x)
    {j k : ℕ} (hj : 1 ≤ j) (hjn : j < n)
    (hk : k+1 ≤ (univ.filter fun i => c i ≠ 0).card)
    (hq : (if j = 1 then 0 else ((n-2).choose (j-2) : ℤ)) ≤
      (-1 : ℤ)^(n-j) * quotientWeight rank j (extraLine (K := K) x hx))
    (ha : ∀ W ∈ avoiding (extraLine (K := K) x hx), ((n-2).choose (j-1) : ℤ) ≤
      (-1 : ℤ)^(n-1-j) * weight rank j W) :
    ((n-1).choose (j-1) : ℤ) + k * ((n-2).choose (j-1) : ℤ) ≤
       (-1 : ℤ)^(n-j) * weight rank j (⊥ : Flat K S) := by
  exact binomial_lower rank hj hjn _ (hk.trans (support_bound v hv hi hs x hx c hc)) hq ha

end GrossCrossings.Directional.WindowFlats
