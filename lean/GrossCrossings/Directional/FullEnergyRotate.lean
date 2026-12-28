import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Reduction to a vector on the first coordinate axis

One integral change of coordinates sends the prescribed vector to its
content on the first axis. It preserves every signed area and subgroup
index, so the same map can be used for all the lattices being counted.
-/

namespace GrossCrossings.Directional.FullEnergy

private def bezoutEquiv (a b u v : ℤ) (h : a * u + b * v = 1) :
    (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun p := (a * p.1 + b * p.2, u * p.2 - v * p.1)
  invFun p := (u * p.1 - b * p.2, v * p.1 + a * p.2)
  left_inv := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> dsimp
    · linear_combination x * h
    · linear_combination y * h
  right_inv := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> dsimp
    · linear_combination x * h
    · linear_combination y * h
  map_add' := by
    intro p q
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

/-- Oriented integral reduction of one nonzero vector, preserving indices
of all additive subgroups, including those of infinite index. -/
theorem rotate (X Y : ℤ) (h : X ≠ 0 ∨ Y ≠ 0) :
    ∃ e : (ℤ × ℤ) ≃+ (ℤ × ℤ), e (X,Y) = (↑(Int.gcd X Y),0) ∧
      (∀ x y : ℤ × ℤ, (e x).1 * (e y).2 - (e x).2 * (e y).1 = x.1*y.2 - x.2*y.1) ∧
      (∀ H : AddSubgroup (ℤ × ℤ), (H.map e.toAddMonoidHom).index = H.index) := by
  let d : ℤ := Int.gcd X Y
  obtain ⟨u,hu⟩ : d ∣ X := Int.gcd_dvd_left X Y
  obtain ⟨v,hv⟩ : d ∣ Y := Int.gcd_dvd_right X Y
  have hd : d ≠ 0 := by
    intro hz
    simp only [hz,zero_mul] at hu hv
    exact h.elim (fun hx => hx hu) (fun hy => hy hv)
  let a := Int.gcdA X Y
  let b := Int.gcdB X Y
  have hbez : d = X * a + Y * b := Int.gcd_eq_gcd_ab X Y
  have hdet : a * u + b * v = 1 := by
    apply mul_left_cancel₀ hd
    rw [hu,hv] at hbez
    linear_combination -hbez
  refine ⟨bezoutEquiv a b u v hdet, ?_, ?_,
    fun H => H.index_map_equiv (bezoutEquiv a b u v hdet)⟩
  · change (a * X + b * Y, u * Y - v * X) = (d,0)
    apply Prod.ext <;> dsimp
    · linear_combination -hbez
    · rw [hu,hv]
      ring
  · intro x y
    change (a * x.1 + b * x.2) * (u * y.2 - v * y.1) -
        (u * x.2 - v * x.1) * (a * y.1 + b * y.2) = _
    linear_combination (x.1*y.2 - x.2*y.1) * hdet

end GrossCrossings.Directional.FullEnergy
