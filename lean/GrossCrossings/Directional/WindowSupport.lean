import GrossCrossings.Directional.WindowSteps

/-!
# The signed full-rank bound for a finite configuration

The numerical gain depends on the support of a specified nonzero vector
in a basis drawn from the configuration. All estimates for proper intervals
are consequences of the geometry in WindowSteps.
-/

namespace GrossCrossings.Directional.WindowFlats

open Finset Submodule WindowInduction WindowInversion WindowWeisner

variable {K : Type*} [Field K] {E : Type*} [AddCommGroup E] [Module K E]
    {S : Set E}

def zeroFlat : Flat K S := ⟨⊥, bot_le⟩

theorem le_zeroFlat (a : Flat K S) : a ≤ zeroFlat :=
  (show (⊥ : Submodule K E) ≤ a.space from bot_le)

theorem zero_rank : rank (zeroFlat : Flat K S) = 0 := by
  change Module.finrank K (⊥ : Submodule K E) = 0
  rw [finrank_bot]

theorem full_rank {n : ℕ} (v : Fin n → E) (hv : ∀ i, v i ∈ S) (hi : LinearIndependent K v)
    (ht : span K S ≤ span K (Set.range v)) :
    rank (⊥ : Flat K S) = n := by
  have he : span K S = span K (Set.range v) := le_antisymm ht (span_mono (by
    rintro _ ⟨i, rfl⟩
    exact hv i))
  change Module.finrank K (span K S) = n
  rw [he, finrank_span_eq_card hi, Fintype.card_fin]

variable [Fintype (Flat K S)] [DecidableEq (Flat K S)] [DecidableLE (Flat K S)]
  [LocallyFiniteOrder (Flat K S)]

theorem score_top (j : ℕ) (a : Flat K S) :
    score rank j a zeroFlat = weight rank j a := by
  unfold score weight
  simp only [le_zeroFlat, true_and]

theorem signed_bound (hs : S.Finite) {j : ℕ} (hj : 1 ≤ j)
    (ht : j ≤ rank (⊥ : Flat K S)) :
    (((rank (⊥ : Flat K S) - 1).choose (j-1)) : ℤ) ≤
      (-1 : ℤ) ^ (rank (⊥ : Flat K S) - j) * weight rank j (⊥ : Flat K S) := by
  have hb := interval_bound hs (le_zeroFlat (⊥ : Flat K S))
    (show rank (zeroFlat : Flat K S) < j by rw [zero_rank]; exact hj) ht
  simpa only [Bound, zero_rank, Nat.sub_zero, score_top] using hb

omit [LocallyFiniteOrder (Flat K S)] in
theorem avoiding_eq (e : Flat K S) : other ⊥ zeroFlat e = avoiding e := by
  simp only [other, avoiding, le_zeroFlat, true_and]

omit [LocallyFiniteOrder (Flat K S)] in
theorem extra_step (hs : S.Finite) (y : E) (hy : y ∈ S) (hy0 : y ≠ 0)
    (h : (avoiding (extraLine (K := K) y hy)).Nonempty) :
    Step rank ⊥ zeroFlat (extraLine (K := K) y hy) := by
  have he : (zeroFlat : Flat K S) ⊓ extraLine y hy = extraLine y hy :=
    inf_eq_right.mpr (le_zeroFlat _)
  have hi := extend_rank hs (zeroFlat : Flat K S) hy hy0
  rw [he] at hi
  have hr := other_rank hs (⊥ : Flat K S) zeroFlat hy
  rw [he] at hr
  exact ⟨bot_le, le_zeroFlat _, hi, by rwa [avoiding_eq], hr⟩

variable [DecidableEq K]

theorem signed_support (hs : S.Finite) {n : ℕ} (v : Fin n → E)
    (hv : ∀ i, v i ∈ S) (hi : LinearIndependent K v)
    (ht : span K S ≤ span K (Set.range v)) (y : E) (hy : y ∈ S) (hy0 : y ≠ 0)
    (c : Fin n → K) (hc : ∑ i, c i • v i = y)
    {j k : ℕ} (hj : 1 ≤ j) (hjn : j < n)
    (hk : k+1 ≤ (univ.filter fun i => c i ≠ 0).card) :
    ((n-1).choose (j-1) : ℤ) + k * ((n-2).choose (j-1) : ℤ) ≤
      (-1 : ℤ)^(n-j) * weight rank j (⊥ : Flat K S) := by
  have hb := hk.trans (support_bound v hv hi ht y hy c hc)
  have hne := Finset.card_pos.mp (lt_of_lt_of_le (Nat.succ_pos _) hb)
  have hstep := extra_step hs y hy hy0 hne
  have hn := full_rank v hv hi ht
  have hl := strengthened (strict_rank hs) (interval_steps hs) hstep
    (show rank (zeroFlat : Flat K S) < j by rw [zero_rank]; exact hj)
    (show j < rank (⊥ : Flat K S) by rw [hn]; exact hjn)
  rw [zero_rank, hn, Nat.sub_zero, avoiding_eq, score_top] at hl
  refine le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right ?_
    (show (0 : ℤ) ≤ ((n-2).choose (j-1) : ℤ) by positivity))) hl
  exact le_sub_iff_add_le.mpr (by exact_mod_cast hb)

end GrossCrossings.Directional.WindowFlats
