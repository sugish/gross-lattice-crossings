import GrossCrossings.Directional.LawScore
import GrossCrossings.Directional.LawSquareClass

/-!
# The full short-axis score is constant on unit square classes

Compare the score with every natural number. This identifies even the
layers at or below the tail threshold, including zero for an empty list.
Only the multiplier must be a unit. Neither input residue needs to be.
-/

namespace GrossCrossings.Directional.LongAxis

open private best best_iff from GrossCrossings.Directional.LawWinner

variable {r s d a : ℤ}

theorem lt_score_iff (hd : 3 ≤ d) (hd' : d < 300) (n : ℕ) :
    n < score d r ↔ ∃ m : ℤ, (n : ℤ) < m ∧
      ∃ A ∈ labels (r%d) d, ∃ B ∈ labels (r%d) d, FirstRow A B d m := by
  let L := (enumerate d).filter fun A => labelResidue A d == r%d
  have hL : ∀ A, A ∈ L ↔ A ∈ labels (r%d) d := by
    intro A
    rw [mem_enumerate hd hd']
    simp only [L, List.mem_filter, beq_iff_eq]
  let P := fun k : ℕ => n < k
  have hzero : ¬ P 0 := Nat.not_lt_zero n
  have hmono : ∀ a b, a ≤ b → P a → P b := fun _ _ h h' => lt_of_lt_of_le h' h
  have hmax : (∃ A ∈ L, ∃ B ∈ L, n < firstValue A B d) ↔ n < score d r := by
    refine Iff.trans ?_ (best_iff (fun A => best (fun B => firstValue A B d) L)
      L P hzero hmono)
    refine exists_congr fun A => and_congr_right fun _ => ?_
    exact best_iff (fun B => firstValue A B d) L P hzero hmono
  rw [← hmax]
  simp_rw [hL]
  have hpair (A B : ShortLabel) (ha : A ∈ labels (r%d) d) (hb : B ∈ labels (r%d) d) :
      (∃ m, FirstRow A B d m ∧ (n : ℤ) < m) ↔ n < firstValue A B d := by
    simpa only [Int.ofNat_lt] using firstValue_spec hd hd' ha hb
      (fun m : ℤ => (n : ℤ) < m) (not_lt.mpr (Int.natCast_nonneg n))
  constructor
  · rintro ⟨A,ha,B,hb,h⟩
    obtain ⟨m,hm,hn⟩ := (hpair A B ha hb).mpr h
    exact ⟨m,hn,A,ha,B,hb,hm⟩
  · rintro ⟨m,hn,A,ha,B,hb,hm⟩
    exact ⟨A,ha,B,hb,(hpair A B ha hb).mp ⟨m,hm,hn⟩⟩

theorem score_square_class (hd : 3 ≤ d) (hd' : d < 300)
    (ha : IsCoprime a d) (hrs : s ≡ a^2*r [ZMOD d]) :
    score d r = score d s := by
  have h₁ : s%d ≡ s [ZMOD d] := Int.emod_emod _ _
  have h₂ : r%d ≡ r [ZMOD d] := Int.emod_emod _ _
  have hp : s%d ≡ a^2*(r%d) [ZMOD d] :=
    h₁.trans (hrs.trans (h₂.symm.mul_left _))
  have h (n : ℕ) : n < score d r ↔ n < score d s := by
    rw [lt_score_iff hd hd', lt_score_iff hd hd']
    exact exists_congr fun _ => and_congr_right fun _ => firstRow_square_class hd hd' ha hp
  exact le_antisymm (le_of_not_gt fun h' => lt_irrefl _ ((h _).mp h'))
    (le_of_not_gt fun h' => lt_irrefl _ ((h _).mpr h'))

end GrossCrossings.Directional.LongAxis

#print axioms GrossCrossings.Directional.LongAxis.lt_score_iff
#print axioms GrossCrossings.Directional.LongAxis.score_square_class
