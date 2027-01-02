import GrossCrossings.Directional.LensDirect46LowTest

/-! # The remaining case at p=3 and A=6

The initial witness i=24 is in the precision window. For i≥26 below
the proposed threshold the opposite end imposes precision at most three.
-/

namespace GrossCrossings.Directional.LensDirect46.Low

open LensData46 LensSpecial46 LensOpt46

private theorem prime_three : Nat.Prime 3 := by decide

private theorem six_arithmetic :
    cut 3 6 = 32 ∧ first 3 6 = 24 := by
  have hp := prime_three
  have he : e 3 4 = 2 := by
    rw [e_eq_digits hp]
    decide
  have hk : K 3 6 = 4 := by
    have hu : K 3 6 ≤ 4 := K_min (by omega)
    have hs := K_spec 3 6
    by_contra! hne
    by_cases hz : K 3 6 = 0
    · simp [hz,e] at hs
    rw [low_e hp (by omega) (by omega)] at hs
    omega
  unfold cut first gamma
  rw [hk,he]
  decide

theorem six (d : ℕ) :
    (initial 3 6 d ↔ cut 3 6 ≤ d) ∧
    (LensData46.full 3 6 d ↔ cut 3 6 ≤ d) := by
  have hp := prime_three
  obtain ⟨hc,hi⟩ := six_arithmetic
  have htest {i n : ℕ} (hi : i+1 < 3^(2+1)) (hn : n ≤ 6) :
      (¬ (3:ℤ)^(n+1) ∣ C 3 6 i) ↔ 6 ≤ n + E 3 i :=
    LensThreshold46.test hp (by decide : 2*2+1 ≤ 6) hi hn
  have hu : cut 3 6 ≤ d → LensData46.head 3 6 d := by
    intro hd
    have hs := first_spec hp le_rfl 6
      (LensBlock46.first hp le_rfl) (LensBlock46.peak hp le_rfl)
    rw [hi] at hs
    refine ⟨24, by omega, ?_⟩
    exact (htest (by decide : 24+1 < 3^(2+1)) (by decide : 24/(3*(3-1)) ≤ 6)).mpr hs.ge
  have hl : LensData46.full 3 6 d → cut 3 6 ≤ d := by
    rintro ⟨i,hid,hn⟩
    by_contra! hd
    by_cases ha : i+1 < 3^(2+1)
    · have hprec : min (i/(3*(3-1))) ((d-i)/(3-1)) ≤ 6 := by omega
      exact hd.not_ge (cut_le_full hp le_rfl (LensBlock46.upper hp le_rfl)
        (LensBlock46.first hp le_rfl) hid ((htest ha hprec).mp hn))
    · apply hn
      exact C_dvd hp (by omega : i+1 < 3^4) (by omega) (by decide)
  rw [initial_iff_head hp.pos]
  exact ⟨⟨fun h => hl (LensThreshold46.head_full h),hu⟩,
    ⟨hl,fun h => LensThreshold46.head_full (hu h)⟩⟩

#print axioms six

end GrossCrossings.Directional.LensDirect46.Low
