import GrossCrossings.Directional.LensCombine46
import GrossCrossings.Directional.LensBlock46
import GrossCrossings.Directional.LensOpt46

/-! # Sharp digit threshold for the two coefficient searches

All coefficients here are integer sums, not truncated valuations. Theorems
about maps or motion planners require a separate topological comparison.
-/

namespace GrossCrossings.Directional.LensThreshold46

open LensData46 LensOpt46

variable {p A i d L : ℕ}

theorem test (hp : p.Prime) (hA : 2*L+1 ≤ A) (hi : i+1 < p^(L+1))
    {n : ℕ} (hn : n ≤ A) :
    (¬ (p : ℤ)^(n+1) ∣ C p A i) ↔ A ≤ n + E p i := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ht := LensCombine46.t_bound hp i
  have hp2 := hp.two_le
  have hw : ¬ p ∣ p-1 := fun h => (Nat.le_of_dvd (by omega) h).not_gt (by omega)
  exact LensCombine46.criterion hp hA hi hn
    (LensFraction46.factorial_le (by omega : 0 < i+1-(p-1)*t p i) hw _)

theorem head_full (h : LensData46.head p A d) : full p A d := by
  obtain ⟨i,hi,hn⟩ := h
  have hq : i/(p*(p-1)) ≤ (d-i)/(p-1) := by
    rw [← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right (by omega)
  exact ⟨i, (Nat.le_add_right ..).trans hi, by rwa [min_eq_left hq]⟩

theorem precision (hp3 : 3 ≤ p) (hi : i ≤ d) (hd : d ≤ (p^2-1)*A) :
    min (i/(p*(p-1))) ((d-i)/(p-1)) ≤ A := by
  let n := min (i/(p*(p-1))) ((d-i)/(p-1))
  have h₁ : p*(p-1)*n ≤ i := le_trans
    (Nat.mul_le_mul_left _ (min_le_left _ _)) (Nat.mul_div_le _ _)
  have h₂ : (p-1)*n ≤ d-i := le_trans
    (Nat.mul_le_mul_left _ (min_le_right _ _)) (Nat.mul_div_le _ _)
  have hx : p*(p-1)+(p-1) = p^2-1 := by
    rw [Nat.mul_sub, Nat.mul_one, sq]
    have := Nat.le_mul_of_pos_left p (show 0 < p by omega)
    omega
  have hW : 0 < p^2-1 := by rw [← hx]; omega
  apply Nat.le_of_mul_le_mul_left _ hW
  change (p^2-1)*n ≤ _
  rw [← hx, Nat.add_mul]
  rw [← hx] at hd
  omega

/-- The tail relations cannot lower the first successful index. -/
theorem lower (hp : p.Prime) (hp3 : 3 ≤ p) (hA : 2*L+1 ≤ A)
    (hL : 1+(p^2-1)*A < p^(L+1)) (h : full p A d) : cut p A ≤ d := by
  by_cases hd : d ≤ (p^2-1)*A
  · obtain ⟨i,hi,hh⟩ := h
    exact LensOpt46.cut_le_full hp hp3 (LensBlock46.upper hp hp3) (LensBlock46.first hp hp3)
      hi ((test hp hA (by omega : i+1 < p^(L+1)) (precision hp3 hi hd)).mp hh)
  · exact (cut_le hp hp3 (by omega : 1 ≤ A)).trans (by omega)

theorem upper (hp : p.Prime) (hp3 : 3 ≤ p) (hA : 2*L+1 ≤ A)
    (hL : 1+(p^2-1)*A < p^(L+1)) (hd : cut p A ≤ d) : LensData46.head p A d := by
  have hc := cut_le hp hp3 (by omega : 1 ≤ A)
  obtain ⟨i,hi,hh⟩ := (LensOpt46.head_iff hp hp3 (by omega : 1 ≤ A)
    (LensBlock46.upper hp hp3) (LensBlock46.first hp hp3) (LensBlock46.peak hp hp3)
    (d := cut p A)).mpr le_rfl
  have hq : i/(p*(p-1)) ≤ (cut p A-i)/(p-1) := by
    rw [← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right (by omega)
  have hi₀ : i ≤ cut p A := (Nat.le_add_right ..).trans hi
  have hn := precision hp3 hi₀ hc
  rw [min_eq_left hq] at hn
  exact ⟨i, hi.trans hd, (test hp hA (by omega : i+1 < p^(L+1)) hn).mpr hh⟩

theorem thresholds (hp : p.Prime) (hp3 : 3 ≤ p) (hA : 2*L+1 ≤ A)
    (hL : 1+(p^2-1)*A < p^(L+1)) (d : ℕ) :
    (LensData46.head p A d ↔ cut p A ≤ d) ∧ (full p A d ↔ cut p A ≤ d) := by
  have hu := upper (d := d) hp hp3 hA hL
  have hl := lower (d := d) hp hp3 hA hL
  exact ⟨⟨fun h => hl (head_full h),hu⟩,⟨hl,fun h => head_full (hu h)⟩⟩

#print axioms thresholds
end GrossCrossings.Directional.LensThreshold46
