import GrossCrossings.Directional.ArrivalDensity

/-!
# Centered integer windows

Translate the exact interval [-⌊r⌋,⌊r⌋] to [0,2⌊r⌋]. Rounding is
included in both the lower side estimate and the upper volume bound.
-/
namespace GrossCrossings.Directional.Arrival
open Finset
noncomputable section

def side (r : Fin 6 → ℝ) (i : Fin 6) : ℕ := 2 * ⌊r i⌋₊ + 1
def offset (r : Fin 6 → ℝ) (i : Fin 6) : ℤ := -(⌊r i⌋₊ : ℤ)

theorem translate_signed (r : Fin 6 → ℝ) (z : Fin 6 → ℤ)
    (hz : ∀ i, |(z i : ℝ)| ≤ r i) :
    ∃ x ∈ box (side r), value (offset r) x = detDiff z := by
  have ha (i : Fin 6) : |z i| ≤ (⌊r i⌋₊ : ℤ) := by
    have h : (z i).natAbs ≤ ⌊r i⌋₊ := Nat.le_floor (by simpa using hz i)
    simpa using (show (↑(z i).natAbs : ℤ) ≤ (⌊r i⌋₊ : ℤ) by exact_mod_cast h)
  let x : Fin 6 → ℕ := fun i => (z i + (⌊r i⌋₊ : ℤ)).toNat
  have he (i : Fin 6) : (x i : ℤ) = z i + (⌊r i⌋₊ : ℤ) := by
    unfold x
    rw [Int.toNat_of_nonneg]
    have := (abs_le.mp (ha i)).1
    omega
  refine ⟨x, (mem_box ..).mpr ?_, ?_⟩
  · intro i
    have := (abs_le.mp (ha i)).2
    have hx := he i
    unfold side
    omega
  · have hf : (fun i => (x i : ℤ) + offset r i) = z := by
      funext i
      simp [he,offset]
    rw [value, hf]

theorem lower_radius {C T δ : ℝ} (hc : 0 ≤ C) (ht : 0 ≤ T)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (i : Fin 6) :
    C*T*δ^2 ≤ radii C T δ i := by
  have h : δ^2 ≤ δ := by nlinarith
  unfold radii
  split
  · exact mul_le_of_le_one_right (by positivity) (h.trans hd')
  · split
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left h (by positivity)

theorem count_centered {L : ℕ} {C T δ P : ℝ}
    (hL : 126^5 ≤ L) (hLP : (L:ℝ) ≤ P) (hP : P ≤ (L:ℝ)^30)
    (hc : 0 ≤ C) (ht : 0 ≤ T) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hT : T^3 = P) (hr : (L:ℝ) ≤ C*T*δ^2)
    (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime ∧ P < p)
    (hz : ∀ p ∈ S, ∃ z : Fin 6 → ℤ, detDiff z = 2*(p:ℤ) ∧
      ∀ i, |(z i : ℝ)| ≤ radii C T δ i) :
    (S.card : ℝ) * Real.log P ≤ 900 * (3*C)^6 * P^2 * δ^7 := by
  let r := radii C T δ
  have hr' (i : Fin 6) : (L:ℝ) ≤ r i := hr.trans (lower_radius hc ht hd hd' i)
  have hB (i : Fin 6) : L ≤ side r i := by
    have := Nat.le_floor (hr' i)
    unfold side
    omega
  have hb (i : Fin 6) : (side r i : ℝ) ≤ radii (3*C) T δ i := by
    have h1 : (1:ℝ) ≤ r i := le_trans (by exact_mod_cast (le_trans (by decide : 1 ≤ 126^5) hL))
      (hr' i)
    have hf := Nat.floor_le (le_trans (zero_le_one' ℝ) h1)
    have he : radii (3*C) T δ i = 3 * r i := by
      unfold r radii
      split
      · ring
      · split <;> ring
    rw [he, side]
    push_cast
    linarith
  apply count_window hL hLP hP hT hB hb S (offset r) hp
  intro p h
  obtain ⟨z,he,hz'⟩ := hz p h
  obtain ⟨x,hx,hv⟩ := translate_signed r z hz'
  exact ⟨x,hx,hv.trans he⟩

end
end GrossCrossings.Directional.Arrival
