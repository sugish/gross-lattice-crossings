import GrossCrossings.Directional.LensExchange41
import GrossCrossings.Directional.LensDiagonal41
import Mathlib.Tactic.Ring

/-!
# Exchanging two consecutive outputs of the equal-interval diagonal

The two outer parts form the original left output at time zero, and the
middle part forms the right output. The parameter of `LensExchange41`
is reversed. Every other interval is fixed throughout the homotopy.
-/

noncomputable section

namespace GrossCrossings.Directional.LensAdjacent41

open LensWeightJoin41 LensJoinCut41 LensExchange41 LensDiagonal41

variable {G : Type*} [Fintype G] {N t j : ℕ} {i : Fin t}

/-- Swap the outputs with indices j and j+1. -/
def adjacent (t : ℕ) (w : Fin N → G → ℝ) (j : ℕ) (s : unitInterval) (i : Fin t) :
    Fin N → G → ℝ :=
  if i.val = j then outer w ((j : ℝ) / t) (1 / (t : ℝ)) (unitInterval.symm s)
  else if i.val = j + 1 then middle w ((j : ℝ) / t) (1 / (t : ℝ)) (unitInterval.symm s)
  else diag t w i

theorem adjacent_left (w : Fin N → G → ℝ) (s : unitInterval) {i : Fin t} (hi : i.val = j) :
    adjacent t w j s i =
      outer w ((j : ℝ) / t) (1 / (t : ℝ)) (unitInterval.symm s) := if_pos hi

theorem adjacent_right (w : Fin N → G → ℝ) (s : unitInterval) {i : Fin t} (hi : i.val = j + 1) :
    adjacent t w j s i =
      middle w ((j : ℝ) / t) (1 / (t : ℝ)) (unitInterval.symm s) := by
  rw [adjacent, if_neg (show i.val ≠ j by omega), if_pos hi]

theorem adjacent_other (w : Fin N → G → ℝ) (s : unitInterval) {i : Fin t}
    (hi : i.val ≠ j) (hi' : i.val ≠ j + 1) :
    adjacent t w j s i = diag t w i := by
  rw [adjacent, if_neg hi, if_neg hi']

private theorem upper_right (hi' : i.val = j + 1) :
    (j : ℝ) / t + 2 * (1 / (t : ℝ)) = hi i := by
  rw [hi, hi', Nat.cast_add, Nat.cast_one]
  ring

private theorem cut_left (w : Fin N → G → ℝ) (hi' : i.val = j) :
    cut w ((j : ℝ) / t) ((j : ℝ) / t + 1 / (t : ℝ)) = diag t w i := by
  rw [diag, lo, hi, hi', add_div]

private theorem cut_right (w : Fin N → G → ℝ) (hi' : i.val = j + 1) :
    cut w ((j : ℝ) / t + 1 / (t : ℝ)) ((j : ℝ) / t + 2 * (1 / (t : ℝ))) = diag t w i := by
  rw [diag, upper_right hi', lo, hi', Nat.cast_add, Nat.cast_one, add_div]

variable {w w' : Fin N → G → ℝ}

/-- Initially every output is the corresponding diagonal cut. -/
theorem adjacent_zero (hw : Valid w) (_hj : j + 1 < t) (i : Fin t) :
    adjacent t w j 0 i = diag t w i := by
  by_cases h : i.val = j
  · rw [adjacent_left w 0 h, unitInterval.symm_zero, outer_one hw]
    exact cut_left w h
  by_cases h' : i.val = j + 1
  · rw [adjacent_right w 0 h', unitInterval.symm_zero, middle_one w]
    exact cut_right w h'
  exact adjacent_other w 0 h h'

/-- The endpoint permutes only the two designated outputs. -/
theorem adjacent_one (hw : Valid w) (hj : j + 1 < t) (i : Fin t) :
    adjacent t w j 1 i =
      diag t w (Equiv.swap (⟨j, by omega⟩ : Fin t) ⟨j+1, hj⟩ i) := by
  let l : Fin t := ⟨j, by omega⟩
  let r : Fin t := ⟨j+1, hj⟩
  change adjacent t w j 1 i = diag t w (Equiv.swap l r i)
  by_cases h : i.val = j
  · rw [adjacent_left w 1 h, unitInterval.symm_one, outer_zero hw,
      show i = l from Fin.ext h, Equiv.swap_apply_left]
    exact cut_right w (i := r) rfl
  by_cases h' : i.val = j + 1
  · rw [adjacent_right w 1 h', unitInterval.symm_one, middle_zero w,
      show i = r from Fin.ext h', Equiv.swap_apply_right]
    exact cut_left w (i := l) rfl
  have hil : i ≠ l := fun e => h (congrArg Fin.val e)
  have hir : i ≠ r := fun e => h' (congrArg Fin.val e)
  rw [Equiv.swap_apply_of_ne_of_ne hil hir]
  exact adjacent_other w 1 h h'

private theorem width_pos (hj : j + 1 < t) : 0 < 1 / (t : ℝ) :=
  one_div_pos.mpr (Nat.cast_pos.mpr (by omega))

theorem valid_adjacent (hw : Valid w) (hj : j + 1 < t) (s : unitInterval) (i : Fin t) :
    Valid (adjacent t w j s i) := by
  have ha : 0 ≤ (j : ℝ) / t := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ht : (j : ℝ) / t + 2 * (1 / (t : ℝ)) ≤ 1 :=
    (upper_right (i := ⟨j+1, hj⟩) rfl).trans_le (hi_le_one _)
  by_cases h : i.val = j
  · rw [adjacent_left w s h]
    exact valid_outer hw ha (width_pos hj) ht _
  by_cases h' : i.val = j+1
  · rw [adjacent_right w s h']
    exact valid_middle hw ha (width_pos hj) ht _
  rw [adjacent_other w s h h']
  exact valid_diag hw i

theorem continuous_adjacent {X : Type*} [TopologicalSpace X] {w : X → Fin N → G → ℝ}
    {s : X → unitInterval} (hw : Continuous w) (hs : Continuous s)
    (hj : j + 1 < t) (i : Fin t) :
    Continuous (fun x => adjacent t (w x) j (s x) i) := by
  have hs' : Continuous (fun x => unitInterval.symm (s x)) :=
    unitInterval.continuous_symm.comp hs
  by_cases h : i.val = j
  · simp only [adjacent, if_pos h]
    exact continuous_outer hw hs' _ _ (width_pos hj)
  by_cases h' : i.val = j + 1
  · simp only [adjacent, if_neg h, if_pos h']
    exact continuous_middle hw hs' _ _ (width_pos hj)
  simp only [adjacent, if_neg h, if_neg h']
  exact continuous_diag hw i

theorem adjacent_equiv (τ : Equiv.Perm G) (he : ∀ k g, w' k (τ g) = w k g)
    (j : ℕ) (s : unitInterval) (i : Fin t) (k : Fin N) (g : G) :
    adjacent t w' j s i k (τ g) = adjacent t w j s i k g := by
  by_cases h : i.val = j
  · rw [adjacent_left _ _ h, adjacent_left _ _ h]
    exact outer_equiv τ he _ _ _ k g
  by_cases h' : i.val = j + 1
  · rw [adjacent_right _ _ h', adjacent_right _ _ h']
    exact middle_equiv τ he _ _ _ k g
  rw [adjacent_other _ _ h h', adjacent_other _ _ h h']
  exact diag_equiv τ he i k g

#print axioms adjacent_zero
#print axioms adjacent_one
#print axioms valid_adjacent
#print axioms continuous_adjacent
#print axioms adjacent_equiv

end GrossCrossings.Directional.LensAdjacent41
