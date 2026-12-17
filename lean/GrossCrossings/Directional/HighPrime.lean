import GrossCrossings.Directional.HighGram

/-!
# Powers for the prime projection and its sparse extension

Quantities are logarithmic exponents to base P. The analytic
estimates are inputs. ε permits small losses in the lower bounds
on the interval lengths. The two short lengths have sum 2H on
this scale whenever a sum constraint is used.
-/

namespace GrossCrossings.Directional.HighPrime
open GrossCrossings.Directional
noncomputable section

def G : ℝ := 3328 / 10000
def H : ℝ := 249875 / 1000000
def J : ℝ := 24975 / 100000
def T : ℝ := 250125 / 1000000
def B : ℝ := 1 / 12

/-- The long-variable bound (4) and its sparse counterpart. -/
theorem long_variable {d m : ℝ} (hd : d ≤ G) (hm : m ≤ 1 / 3) :
    m + (1 / 2 + d) / 2 - (1 / 2 + H) ≤ -(17 / 120000) ∧
    1 / 3 + (1 / 2 + G) / 2 - (1 / 2 + H) = -(17 / 120000) ∧
    m + 1 / 4 - (1 / 2 + H) + 1242 / 10000 ≤ -(5081 / 120000) ∧
    1 / 3 + (1 / 4 : ℝ) - 749875 / 1000000 + 1242 / 10000 < 0 := by
  unfold G at hd
  unfold H G
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem proper_powers :
    1 - (1 / 8 + J + H) + J + G = 957925 / 1000000 ∧
    1 - (1 / 8 + J + H) + J + G < 1 := by
  unfold G H J
  constructor <;> linarith

/-- Orthogonality loss in the two short factors. -/
def boxes (x y g : ℝ) : ℝ := (max 0 (g - x) + max 0 (g - y)) / 2

theorem small {x y g : ℝ} (hx : 1 / 3 - T ≤ x) (hy : H ≤ y) (hg : g ≤ 1 / 10) :
    1 / 8 + g - J + boxes x y g ≤ -(16 / 1000) := by
  unfold T at hx
  unfold H at hy
  unfold J boxes
  rcases le_total 0 (g - x) with h | h
  · rw [max_eq_right h, max_eq_left (by linarith : g - y ≤ 0)]
    linarith
  · rw [max_eq_left h, max_eq_left (by linarith : g - y ≤ 0)]
    linarith

theorem middle {x y g : ℝ} (hx : 1 / 3 - T ≤ x) (hy : H ≤ y)
    (hxy : x + y = 2 * H) (hl : 1 / 10 ≤ g) (hu : g ≤ 28 / 100) :
    max (g / 2) (H - g / 2) - J + boxes x y g ≤ -(11 / 1000) := by
  unfold T at hx
  unfold H at hy hxy
  unfold H J boxes
  rcases le_total 0 (g - x) with h₁ | h₁ <;>
    rcases le_total 0 (g - y) with h₂ | h₂ <;>
    rcases le_total (g / 2) (249875 / 1000000 - g / 2) with h₃ | h₃ <;>
    (first | rw [max_eq_left h₁] | rw [max_eq_right h₁]) <;>
    (first | rw [max_eq_left h₂] | rw [max_eq_right h₂]) <;>
    (first | rw [max_eq_left h₃] | rw [max_eq_right h₃]) <;> linarith

/-- The exponent of [g/H² + g/(HX)] [1+g/Y] after the shift. -/
def shifted (x y g : ℝ) : ℝ := max (g - 2 * H) (g - H - x) + max 0 (g - y)

theorem shift {x y g d : ℝ} (hx : 1 / 3 - T ≤ x) (hy : H ≤ y)
    (hxy : x + y = 2 * H) (hl : 28 / 100 < g) (hu : g ≤ G)
    (hd : 0 ≤ d) (hdg : d + g ≤ 1 / 2) :
    g < 1 / 3 ∧ 29875 / 1000000 < H - d ∧ 0 < d + g - H ∧
    shifted x y g ≤ max (G - 1 / 3 + 25 / 100000) (2 * G - 749625 / 1000000) ∧
    1 / 8000 + shifted x y g / 2 ≤ -(1 / 60000) := by
  unfold T at hx
  unfold H at hy hxy
  unfold G at hu
  have h : shifted x y g ≤ -(17 / 60000) := by
    unfold shifted H
    simp only [max_add, add_max, max_le_iff]
    repeat' first | constructor | linarith
  unfold G H
  exact ⟨by linarith, by linarith, by linarith, le_max_of_le_left (by linarith), by linarith⟩

/-- The four products from (1/(HA) + 1/g)(g/B³ + √g), AB = H. -/
def eighthPower (g : ℝ) : ℝ :=
  max (-(2 * H - B)) (-g) + max (g - 3 * B) (g / 2)

theorem eighth {g : ℝ} (hl : G ≤ g) (hu : g ≤ 1 / 2) :
    eighthPower g ≤ -(1664 / 10000) ∧
    eighthPower g / 8 + 1 / 8000 ≤ -(20675 / 1000000) := by
  unfold G at hl
  have h : eighthPower g ≤ -(1664 / 10000) := by
    unfold eighthPower H B
    simp only [max_add, add_max, max_le_iff]
    repeat' first | constructor | linarith
  exact ⟨h, by linarith⟩

/-- No fourth-moment improvement is needed at this packet size.
The bound permits an error ε in both lower endpoints. -/
theorem gram {x y w ε : ℝ} (he : 0 ≤ ε)
    (hx : 1 / 3 - T - ε ≤ x) (hy : H - ε ≤ y) (hw : w ≤ 8265 / 100000) :
    let raw := -(20675 / 1000000) + (max 0 (w - x / 2) + max 0 (w - y / 2)) / 2
    HighGram.exponent x y w ≤ raw ∧ raw ≤ -(73 / 480000) + ε / 2 ∧
    (ε < 73 / 240000 → raw < 0) := by
  unfold T at hx
  unfold H at hy
  intro raw
  have h : raw ≤ -(73 / 480000) + ε / 2 := by
    unfold raw
    rcases le_total 0 (w - x / 2) with h₁ | h₁ <;>
      rcases le_total 0 (w - y / 2) with h₂ | h₂ <;>
      (first | rw [max_eq_left h₁] | rw [max_eq_right h₁]) <;>
      (first | rw [max_eq_left h₂] | rw [max_eq_right h₂]) <;> linarith
  exact ⟨add_le_add_left (min_le_left _ _) _, h, by intro hε; linarith⟩

theorem squares (α : ℝ) :
    let s := min (6 / 100) (16 * α - 4)
    let δ := (s - 4 / 1000) / 32
    δ = min (175 / 100000) ((α - 25025 / 100000) / 2) ∧
    (0 < δ ↔ 25025 / 100000 < α) ∧ 1 / 8000 - s / 32 = -δ := by
  dsimp
  have h : (min (6 / 100) (16 * α - 4) - 4 / 1000) / 32 =
      min (175 / 100000) ((α - 25025 / 100000) / 2) := by
    rcases le_total (6 / 100) (16 * α - 4) with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]
      linarith
    · rw [min_eq_right h, min_eq_right (by linarith)]
      linarith
  refine ⟨h, ?_, by linarith⟩
  rw [h, lt_min_iff]
  exact ⟨fun ⟨_, hα⟩ => by linarith, fun hα => ⟨by linarith, by linarith⟩⟩

end
end GrossCrossings.Directional.HighPrime
