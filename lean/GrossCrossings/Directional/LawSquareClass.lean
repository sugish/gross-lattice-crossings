import GrossCrossings.Directional.LawSquareAction
import GrossCrossings.Directional.LawCenterScale
import GrossCrossings.Directional.LawRow

/-!
# The attainable first layers depend only on the unit square class

Recenter the two labels separately. Each may require a different sign
choice. The primitive projection rows still transform by the same
unit, so exactly the same directed differences survive at every layer.
This statement concerns the layer, not the height correction.
-/

namespace GrossCrossings.Directional.LongAxis

variable {r s d a m : ℤ} {A B A' B' : ShortLabel}

theorem rowDiff_scale (ha : IsCoprime a d) (hA : RowScale A A' a d)
    (hB : RowScale B B' a d) :
    RowDiff A B d m ↔ RowDiff A' B' d m := by
  unfold RowDiff
  exact and_congr_right fun _ => and_congr_right fun _ => scale_difference ha hA hB

theorem firstRow_scale (ha : IsCoprime a d) (hA : RowScale A A' a d)
    (hB : RowScale B B' a d) :
    FirstRow A B d m ↔ FirstRow A' B' d m := by
  unfold FirstRow
  simp only [rowDiff_scale ha hA hB]

private theorem scale_label (hd : 3 ≤ d) (hd' : d < 300)
    (ha : IsCoprime a d) (hrs : s ≡ a^2*r [ZMOD d]) (hA : A ∈ labels r d) :
    ∃ A' ∈ labels s d, RowScale A A' a d := by
  obtain ⟨C,hC,hp,hs⟩ := recenter_scale hd hd' hrs hA
  exact ⟨C,hC,scale_of_signed_shift ha hp hs⟩

private theorem move_pair (hd : 3 ≤ d) (hd' : d < 300)
    (ha : IsCoprime a d) (hrs : s ≡ a^2*r [ZMOD d])
    (h : ∃ A ∈ labels r d, ∃ B ∈ labels r d, FirstRow A B d m) :
    ∃ A ∈ labels s d, ∃ B ∈ labels s d, FirstRow A B d m := by
  obtain ⟨A,hA,B,hB,hAB⟩ := h
  obtain ⟨C,hC,hAC⟩ := scale_label hd hd' ha hrs hA
  obtain ⟨D,hD,hBD⟩ := scale_label hd hd' ha hrs hB
  exact ⟨C,hC,D,hD,(firstRow_scale ha hAC hBD).mp hAB⟩

theorem firstRow_square_class (hd : 3 ≤ d) (hd' : d < 300)
    (ha : IsCoprime a d) (hrs : s ≡ a^2*r [ZMOD d]) :
    (∃ A ∈ labels r d, ∃ B ∈ labels r d, FirstRow A B d m) ↔
    (∃ A ∈ labels s d, ∃ B ∈ labels s d, FirstRow A B d m) := by
  refine ⟨move_pair hd hd' ha hrs, ?_⟩
  obtain ⟨u,v,huv⟩ := ha
  have hu : IsCoprime u d := ⟨a,v,by rw [mul_comm a u]; exact huv⟩
  have he : u*a ≡ 1 [ZMOD d] := Int.modEq_iff_dvd.mpr ⟨v,by linarith only [huv]⟩
  have hsr : r ≡ u^2*s [ZMOD d] := by
    calc
      r = 1^2*r := by ring
      _ ≡ (u*a)^2*r [ZMOD d] := (he.symm.pow 2).mul_right r
      _ = u^2*(a^2*r) := by ring
      _ ≡ u^2*s [ZMOD d] := hrs.symm.mul_left _
  exact move_pair hd hd' hu hsr

end GrossCrossings.Directional.LongAxis

#print axioms GrossCrossings.Directional.LongAxis.rowDiff_scale
#print axioms GrossCrossings.Directional.LongAxis.firstRow_scale
#print axioms GrossCrossings.Directional.LongAxis.firstRow_square_class
