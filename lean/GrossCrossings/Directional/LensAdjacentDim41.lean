import GrossCrossings.Directional.LensAdjacent41
import GrossCrossings.Directional.LensExchangeCount41
import GrossCrossings.Directional.LensJoinCut41
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Ring

/-! The moving pair of adjacent branches uses three ordered pieces, including
those of zero length at the ends. Merging the two outer pieces into one
output costs at most one dimension. -/

namespace GrossCrossings.Directional.LensAdjacentDim41

variable {t j : ℕ}

/-- Replace two old intervals by three consecutive pieces. The outer
pieces go to slot j and the middle piece goes to slot j+1. -/
def owner (hj : j+1 < t) (i : Fin (t+1)) : Fin t :=
  if h : i.val ≤ j+1 then ⟨i.val, by omega⟩
  else if i.val = j+2 then ⟨j, by omega⟩ else ⟨i.val-1, by omega⟩

theorem owner_left (hj : j+1 < t) (i : Fin t) (hi : i.val ≤ j+1) :
    owner hj i.castSucc = i := by
  simp [owner,hi]

theorem owner_right (hj : j+1 < t) (i : Fin t) (hi : j+1 < i.val) :
    owner hj i.succ = i := by
  have ha : ¬i.val+1 ≤ j+1 := by omega
  simp [owner,ha,hi.ne']

theorem owner_extra (hj : j+1 < t) (i : Fin t) (hi : i.val = j) :
    owner hj ⟨j+2, by omega⟩ = i := by
  apply Fin.ext
  simp [owner, show ¬j+2 ≤ j+1 by omega, hi]

/-- Replace the cut at index j+1 by two ordered cuts u and v. -/
def mark (a : ℕ → ℝ) (j : ℕ) (u v : ℝ) (l : ℕ) : ℝ :=
  if l ≤ j then a l else if l = j+1 then u else if l = j+2 then v else a (l-1)

theorem mark_mono {a : ℕ → ℝ} (ha : Monotone a) {u v : ℝ}
    (hu : a j ≤ u) (huv : u ≤ v) (hv : v ≤ a (j+2)) :
    Monotone (mark a j u v) := by
  apply monotone_nat_of_le_succ
  intro i
  rcases lt_trichotomy i j with h | h | h
  · simp only [mark, if_pos h.le, if_pos (show i+1 ≤ j by omega)]
    exact ha (by omega)
  · subst i
    simpa [mark] using hu
  by_cases h₁ : i = j+1
  · subst i
    simpa [mark] using huv
  by_cases h₂ : i = j+2
  · subst i
    simpa [mark] using hv
  have h₃ : i+1 ≠ j+1 := by omega
  have h₄ : i+1 ≠ j+2 := by omega
  simp only [mark,if_neg h.not_ge,if_neg h₁,if_neg h₂,if_neg (show ¬i+1 ≤ j by omega),
    if_neg h₃,if_neg h₄]
  exact ha (by omega)

open LensIntervals41

/-- Each positive output weight has a contributing piece with the right label. -/
private theorem contributing {ι : Type*} [Fintype ι] [LinearOrder ι]
    (W : ι → ℝ) (a : ℕ → ℝ) (u v : ℝ) (hj : j+1 < t) (o : Fin t) (i : ι)
    (hleft : o.val = j →
      0 < overlap W (a j) u i ∨ 0 < overlap W v (a (j+2)) i)
    (hright : o.val = j+1 → 0 < overlap W u v i)
    (hother : o.val ≠ j → o.val ≠ j+1 → 0 < overlap W (a o.val) (a (o.val+1)) i) :
    ∃ r : Fin (t+1), owner hj r = o ∧
      0 < overlap W (mark a j u v r.val) (mark a j u v (r.val+1)) i := by
  by_cases he : o.val = j
  · rcases hleft he with h | h
    · refine ⟨o.castSucc,owner_left hj o (by omega),?_⟩
      simpa [mark,he] using h
    · refine ⟨⟨j+2, by omega⟩,owner_extra hj o he,?_⟩
      simpa [mark] using h
  by_cases he' : o.val = j+1
  · refine ⟨o.castSucc,owner_left hj o he'.le,?_⟩
    simpa [mark,he'] using hright he'
  have h := hother he he'
  rcases lt_or_ge o.val j with ho | ho
  · refine ⟨o.castSucc,owner_left hj o (by omega),?_⟩
    simpa only [mark, Fin.val_castSucc, if_pos ho.le, if_pos (show o.val+1 ≤ j by omega)] using h
  · refine ⟨o.succ,owner_right hj o (by omega),?_⟩
    simp only [Fin.val_succ, mark, if_neg (show ¬o.val+1 ≤ j by omega),
      if_neg (show ¬o.val+1+1 ≤ j by omega), if_neg (show o.val+1 ≠ j+1 by omega),
      if_neg (show o.val+1+1 ≠ j+1 by omega), if_neg (show o.val+1 ≠ j+2 by omega),
      if_neg (show o.val+1+1 ≠ j+2 by omega), Nat.add_sub_cancel]
    exact h

private theorem ordered {a : ℕ → ℝ} (ha : Monotone a) {u v : ℝ}
    (hu : a j ≤ u) (huv : u ≤ v) (hv : v ≤ a (j+2)) (r r' : Fin (t+1))
    (hr : r < r') : mark a j u v (r.val+1) ≤ mark a j u v r'.val :=
  mark_mono ha hu huv hv (Nat.succ_le_of_lt hr)

private theorem cuts (hj : j+1 < t) (s : unitInterval) :
    let a := fun i : ℕ => (i : ℝ) / (t : ℝ)
    let δ := 1 / (t : ℝ)
    let u := a j + (s : ℝ) * δ
    let v := u + δ
    0 < δ ∧ a j + 2*δ = a (j+2) ∧
      ∀ r r' : Fin (t+1), r < r' →
        mark a j u v (r.val+1) ≤ mark a j u v r'.val := by
  intro a δ u v
  have ht : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hd : 0 < δ := one_div_pos.mpr ht
  have ha : Monotone a := fun _ _ h =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h) ht.le
  have h2 : a j + 2*δ = a (j+2) := by
    dsimp [a,δ]
    rw [Nat.cast_add, Nat.cast_ofNat, add_div]
    ring
  have hu : a j ≤ u := le_add_of_nonneg_right (mul_nonneg s.property.1 hd.le)
  have huv : u ≤ v := le_add_of_nonneg_right hd.le
  have hv : v ≤ a (j+2) := by
    rw [← h2]
    dsimp only [v,u]
    linarith [mul_le_of_le_one_left hd.le s.property.2]
  exact ⟨hd,h2,ordered ha hu huv hv⟩

open LensWeightJoin41 LensJoinDim41 LensJoinCut41

variable {N : ℕ} {G : Type*} [Fintype G] {w : Fin N → G → ℝ}

/-- The count requires only a positive overlap certificate for each
positive output entry, separately for the two moving slots and all others. -/
theorem sum_dim_of_overlap (hw : Valid w) (hj : j+1 < t) (s : unitInterval)
    (out : Fin t → Fin N → G → ℝ) (ho : ∀ i, Valid (out i)) :
    let a := fun i : ℕ => (i : ℝ) / (t : ℝ)
    let δ := 1 / (t : ℝ)
    let u := a j + (s : ℝ) * δ
    let v := u + δ
    (∀ (o : Fin t) i g, 0 < out o i g → o.val = j →
      0 < overlap (mass w) (a j) u i ∨ 0 < overlap (mass w) v (a j + 2*δ) i) →
    (∀ (o : Fin t) i g, 0 < out o i g → o.val = j+1 →
      0 < overlap (mass w) u v i) →
    (∀ (o : Fin t) i g, 0 < out o i g → o.val ≠ j → o.val ≠ j+1 →
      0 < overlap (mass w) (a o.val) (a (o.val+1)) i) →
    (∑ i, dim (out i)) ≤ dim w + 1 := by
  intro a δ u v hleft hright hother
  obtain ⟨_, h₂, hord⟩ := cuts hj s
  apply LensExchangeCount41.exchange_dim_le_of_pos hw ho
    (fun r => mark a j u v r.val) (fun r => mark a j u v (r.val+1)) (owner hj) hord
  intro o i g h
  refine contributing (mass w) a u v hj o i ?_ (hright o i g h) (hother o i g h)
  intro he
  have e : a j + 2*δ = a (j+2) := h₂
  rw [← e]
  exact hleft o i g h he

open LensAdjacent41 LensExchange41 LensDiagonal41

/-- The exchange through the moving middle interval costs at most one
dimension, including both endpoints where an outer piece degenerates. -/
theorem sum_dim (hw : Valid w) (hj : j+1 < t) (s : unitInterval) :
    (∑ i, dim (adjacent t w j s i)) ≤ dim w + 1 := by
  have hδ : 0 < 1 / (t : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
  refine sum_dim_of_overlap hw hj (unitInterval.symm s) (adjacent t w j s)
    (valid_adjacent hw hj s) ?_ ?_ ?_
  · intro o i g h he
    rw [adjacent_left w s he] at h
    exact outer_pos hδ h
  · intro o i g h he
    rw [adjacent_right w s he] at h
    exact middle_pos hδ h
  · intro o i g h he he'
    rw [adjacent_other w s he he'] at h
    simpa only [lo,hi,Nat.cast_add,Nat.cast_one] using (cut_pos (lo_lt_hi o) h).2

#print axioms sum_dim_of_overlap
#print axioms sum_dim

end GrossCrossings.Directional.LensAdjacentDim41
