import GrossCrossings.Directional.LensEvaluation30
import GrossCrossings.Directional.LensFill30
import GrossCrossings.Directional.LensGrid30
import GrossCrossings.Directional.LensActions30
import GrossCrossings.Directional.LensPick30
import GrossCrossings.Directional.LensSupport30

/-! A five-colour obstruction on the product of two three-spheres.
All chains are built at the scale supplied by the alleged colouring. -/
namespace GrossCrossings.Directional.LensObstruction30
open LensFlag30 LensChain30 LensActions30

theorem vanish {Y : Type*} (col : Y → Fin 5) (val : Y → ZMod 3)
    (s : List Y) (hs : ∀ x ∈ s, ∀ y ∈ s, col x = col y → val x = val y)
    (hlen : s.length = 6) :
    let ℓ := LensPick30.L col val
    odd ℓ (even ℓ (even ℓ b0)) s = 0 := by
  let ℓ := LensPick30.L col val
  let Good := fun t : List Y => ∀ x ∈ t, ∀ y ∈ t, col x = col y → val x = val y
  have her : ∀ t u, Good t → (∀ x ∈ u, x ∈ t) → Good u :=
    fun _ _ ht h x hx y hy => ht x (h x hx) y (h y hy)
  have hl : ∀ t u, Good t → (∀ x ∈ u, x ∈ t) →
      (u.map col).toFinset = (t.map col).toFinset → ℓ u = ℓ t :=
    fun t u h => LensPick30.L_eq col val t h u
  let van := fun (n : ℕ) (c : Co Y) =>
    ∀ t : List Y, Good t → t.length = n → (t.map col).toFinset.card < n → c t = 0
  have h₀ : van 1 b0 := by
    intro t _ ht hc
    obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp ht
    simp at hc
  have h₂ : van 3 (even ℓ b0) :=
    LensSupport30.even_vanish her hl b0_closed h₀
  have h₄ : van 5 (even ℓ (even ℓ b0)) :=
    LensSupport30.even_vanish her hl (even_closed ℓ b0 3) h₂
  have h₅ : van 6 (odd ℓ (even ℓ (even ℓ b0))) :=
    LensSupport30.odd_vanish her hl (even_closed ℓ (even ℓ b0) 5) h₄
  apply h₅ s hs hlen
  exact lt_of_le_of_lt (Finset.card_le_univ _) (by simp)

theorem obstruction {ε : ℝ} (he : 0 < ε) (col : X → Fin 5) (val : X → ZMod 3)
    (ha : ∀ x, col (G x) = col x ∧ col (H x) = col x ∧
      val (G x) = val x + 1 ∧ val (H x) = val x - 1)
    (hs : ∀ x y, dist x y < ε → col x = col y → val x = val y) : False := by
  let ℓ := LensPick30.L col val
  have hg : Shift ℓ G 1 :=
    LensPick30.L_map col val G 1 (fun x => (ha x).1) (fun x => (ha x).2.2.1)
  have hh : Shift ℓ H (-1) :=
    LensPick30.L_map col val H (-1) (fun x => (ha x).2.1)
      (fun x => by rw [(ha x).2.2.2, sub_eq_add_neg])
  obtain ⟨x₀,hx₀⟩ := LensActions30.nonempty
  have hf : ∀ i j, i ≤ 3 → j ≤ 2 → 0 < i + j → LensGrid30.Fills (D i j) := by
    intro i j hi hj _ r hr
    obtain ⟨hc, hct⟩ := cells i j hi hj
    exact LensFill30.fill hc hct hr
  obtain ⟨A,ha₀,hsmall,hbd⟩ := LensGrid30.build_grid (D := D)
    isometry_G isometry_H cube_G cube_H commute hx₀ step_G step_H hf he
  apply LensEvaluation30.eval_ne_zero (ε := ε) hg hh ha₀ hbd
    (fun i j hi hj => (hsmall i j hi hj).mono (Set.subset_univ _) le_rfl)
  apply hsmall 3 2 le_rfl le_rfl
  intro t ht
  exact vanish col val t (fun x hx y hy => hs x y (ht.2.2 x hx y hy)) ht.1

end GrossCrossings.Directional.LensObstruction30
