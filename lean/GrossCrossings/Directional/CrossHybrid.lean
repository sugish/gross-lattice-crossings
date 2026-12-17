import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The hybrid double sum in a Mellin band

All quantities here are exponents to base P. The inputs are the
character-pair estimate, the completion and separation factors, and
the individual and fourth moment estimates for the input.
-/

namespace GrossCrossings.Directional.CrossHybrid
noncomputable section

/-- From the three Heath-Brown terms to the squared off-diagonal
norm. Here ℓ is the exponent of the height difference, n is the
length exponent after Poisson and τ is the total band exponent. -/
theorem slab {ℓ τ d h f n u ε : ℝ} (m : ℝ) (hd : 0 ≤ d)
    (hh : h ≤ 1 / 2) (hf : f ≤ 1 / 2) (hl : ℓ ≤ τ)
    (hn : n ≤ ε + d + h + ℓ - u) :
    let c := τ - ℓ - (2 * d + h + ℓ)
    let M := m + ℓ
    c + (M + 2 * n) ≤ 2 * ε + m + 1 / 2 + 2 * τ - 2 * u ∧
    c + (2 * M + n) ≤ ε + 2 * m + 2 * τ - u ∧
    c + (5 * M / 4 + (f + ℓ) / 2 + n) ≤ ε + 5 * m / 4 + 1 / 4 + 7 * τ / 4 - u := by
  dsimp
  refine ⟨?_, ?_, ?_⟩ <;> linarith

def loss (δ τ : ℝ) : ℝ := max 0 (τ - δ) / 2
def cut (δ τ η : ℝ) : ℝ := (τ + δ) / 2 + loss δ τ + η
def region (δ τ η : ℝ) : Prop :=
  max (95 * τ / 100 - δ / 5) (45 * τ / 100 + 3 * δ / 10) ≤ 49875 / 1000000 - η

/-- The third term gives the boundary of the displayed region. -/
theorem cone_iff (δ τ η : ℝ) :
    region δ τ η ↔ cut δ τ η ≤ 49875 / 1000000 + δ / 5 + τ / 20 := by
  unfold region cut loss
  rw [max_le_iff]
  rcases le_total 0 (τ - δ) with h | h
  · rw [max_eq_right h]
    exact ⟨fun h' => by linarith [h'.1], fun h' => by constructor <;> linarith⟩
  · rw [max_eq_left h]
    exact ⟨fun h' => by linarith [h'.2], fun h' => by constructor <;> linarith⟩

/-- The equal-character term, the two Schur comparisons and the tail. -/
theorem ranges {δ τ η : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1246 / 10000)
    (he : 0 < η) (he' : η ≤ 1 / 1000) (h : region δ τ η) :
    let b := loss δ τ
    let a := cut δ τ η
    τ ≤ 665 / 10000 ∧ 2 * τ < 1 / 2 - δ ∧ b ≤ 2625 / 100000 ∧
    a < 8 / 100 ∧ 2 * a - δ / 4 < 12475 / 100000 ∧
    4 * (28 / 1000) + 1 / 2000 + 3 * τ / 2 - 1 / 4 ≤ -(3775 / 100000) ∧
    -(28 / 1000) + b ≤ -η ∧ -a + (τ + δ) / 2 + b = -η := by
  have hc := (cone_iff δ τ η).mp h
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  have hb : loss δ τ ≤ 2625 / 100000 := by
    unfold loss
    rcases le_total 0 (τ - δ) with h' | h'
    · rw [max_eq_right h']
      linarith
    · rw [max_eq_left h']
      linarith
  have ha : cut δ τ η = (τ + δ) / 2 + loss δ τ + η := rfl
  dsimp
  refine ⟨?_, ?_, hb, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The maximum D on each dyadic level has exponent D. The three
fourth roots below are the three terms from the squared norm. -/
theorem weighted {δ τ η m D : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1246 / 10000)
    (he : 0 < η) (he' : η ≤ 1 / 1000) (h : region δ τ η)
    (hm : m ≤ 4 * cut δ τ η + 1 / 2000) (hD : D + m / 4 ≤ 1 / 8000) :
    let b := loss δ τ
    let u := 1 / 2 - δ
    D + b + (m + 1 / 2 + 2 * τ - 2 * u) / 4 ≤ -η ∧
    D + b + (2 * m + 2 * τ - u) / 4 ≤ -η ∧
    D + b + (5 * m / 4 + 1 / 4 + 7 * τ / 4 - u) / 4 ≤ -η := by
  have hc := (cone_iff δ τ η).mp h
  obtain ⟨_, _, _, ha, hb, _, _, _⟩ := ranges hd hu he he' h
  have hcut : cut δ τ η = (τ + δ) / 2 + loss δ τ + η := rfl
  dsimp
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem examples :
    (∀ δ : ℝ, 0 ≤ δ → δ ≤ 1246 / 10000 → region δ (273 / 10000) (2 / 10000)) ∧
    (∀ δ : ℝ, 0 ≤ δ → δ ≤ 1241 / 10000 → region δ (2765 / 100000) (2 / 10000)) ∧
    region 0 (5225 / 100000) (2 / 10000) ∧
    region (662 / 10000) (662 / 10000) (2 / 10000) := by
  unfold region
  simp only [max_le_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro δ hl hu
    constructor <;> linarith
  · intro δ hl hu
    constructor <;> linarith
  · constructor <;> linarith
  · constructor <;> linarith

end
end GrossCrossings.Directional.CrossHybrid
