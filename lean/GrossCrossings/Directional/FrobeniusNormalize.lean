import GrossCrossings.Directional.FrobeniusBudget
import GrossCrossings.Directional.FrobeniusSample

/-!
# From the absolute tail count to the weak tail constant

For every positive threshold choose a positive scale with the prescribed
normalization. The factor four comes from the lower bound for the number
of ordered primitive tuples at the fixed last generator.
-/

open GrossCrossings.Directional.FrobeniusBudget
open GrossCrossings.Directional.FrobeniusSample
open GrossCrossings.Directional.FrobeniusWitness

namespace GrossCrossings.Directional.FrobeniusNormalize

/-- A count valid at every positive threshold bounds the actual supremum. -/
theorem upper {ι : Type*} [Fintype ι] {q : ℕ} {A : ℝ}
    (hn : 2 ≤ Fintype.card ι) (hq : 1 < q) (hA : 0 ≤ A)
    (h : ∀ R Y : ℝ, 0 < R → 0 < Y →
      R ^ Fintype.card ι * Y ^ Fintype.card ι * (q : ℝ) =
        (2 * c (Fintype.card ι)) ^ Fintype.card ι * (q : ℝ) ^ Fintype.card ι →
      ((tail ι q R).card : ℝ) ≤ Y ^ Fintype.card ι * q * A) :
    C ι q ≤ 4 * (2 * c (Fintype.card ι)) ^ Fintype.card ι * A := by
  have hq₀ : 0 < q := by omega
  have hn₀ : 0 < Fintype.card ι := by omega
  have hc := c_pos hn₀
  have hs := sample_lower hn hq₀
  have hs₀ : (0 : ℝ) < (sample ι q).card := lt_of_lt_of_le (by positivity) hs
  apply csSup_le (Set.nonempty_Ioi.image _)
  rintro _ ⟨R, hR, rfl⟩
  change 0 < R at hR
  obtain ⟨Y, hY, he⟩ := exists_Y hn₀ hq₀ hR
  rw [weak, div_le_iff₀ hs₀]
  calc
    _ ≤ R ^ Fintype.card ι * (Y ^ Fintype.card ι * q * A) :=
      mul_le_mul_of_nonneg_left (h R Y hR hY he) (by positivity)
    _ = (R ^ Fintype.card ι * Y ^ Fintype.card ι * q) * A := by ring
    _ = 4 * (2 * c (Fintype.card ι)) ^ Fintype.card ι * A *
        ((q : ℝ) ^ Fintype.card ι / 4) := by rw [he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

end GrossCrossings.Directional.FrobeniusNormalize
