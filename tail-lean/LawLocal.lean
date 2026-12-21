import Mathlib
import LawLocalBase

/-!
# From a long-axis congruence to a signed divisor

The restriction modulo 24 leaves four residue classes for the odd
divisor. Completing the square gives one witness modulo the entire odd
divisor, hence the same witness at all of its prime factors.
-/

namespace LowerLaw

theorem root_of_odd_divisor {p d w b u v : ℤ} {D : ℕ}
    (hD : d = 24*b - w^2) (hc : d ∣ p + 6*u^2 - w*u*v + b*v^2)
    (ho : D % 2 = 1) (hdiv : (D : ℤ) ∣ d) :
    ∃ y : ℤ, (D : ℤ) ∣ y^2 + 6*p := by
  let z : ℤ := ((D : ℤ) + 1) / 2
  have hz : (D : ℤ) = 2*z - 1 := by dsimp [z]; omega
  let A : ℤ := 12*u - w*v
  have hA : d ∣ A^2 + 24*p := by
    have he : A^2 + 24*p = 24*(p + 6*u^2 - w*u*v + b*v^2) - d*v^2 := by
      dsimp [A]
      rw [hD]
      ring
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_right hc _) (dvd_mul_right _ _)
  refine ⟨z*A, ?_⟩
  have he : (z*A)^2 + 6*p =
      z^2*(A^2 + 24*p) - (D : ℤ)*(6*p*((D : ℤ) + 2)) := by
    rw [hz]
    ring
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_right (hdiv.trans hA) _) (dvd_mul_right _ _)

private theorem split_long {p d w b u v : ℤ} {x : ℝ}
    (hp : p % 24 = 1) (hd : 300 ≤ d) (hD : d = 24*b - w^2)
    (hw : 1 ≤ w ∧ w ≤ 6) (hcut : (d : ℝ) < (w : ℝ)^2*x)
    (hc : d ∣ p + 6*u^2 - w*u*v + b*v^2) :
    ∃ D : ℕ, (D : ℤ) ∣ d ∧
      ((D % 24 = 13 ∧ (D : ℝ) < 3*x) ∨ (D % 24 = 17 ∧ (D : ℝ) < x) ∨
       (D % 24 = 19 ∧ (D : ℝ) < 3*x) ∨ (D % 24 = 23 ∧ (D : ℝ) < 25*x)) := by
  have hd' : (300 : ℝ) ≤ d := by exact_mod_cast hd
  rcases GrossCrossings.Directional.tail_local hp hD hw hc with
    ⟨hw', hm⟩ | ⟨rfl, hdiv, hm⟩ | ⟨rfl, hdiv, hm⟩ | ⟨rfl, hdiv, hm⟩ | ⟨rfl, hdiv, hm⟩
  · have he : (d.toNat : ℤ) = d := by omega
    have he' : (d.toNat : ℝ) = d := by exact_mod_cast he
    refine ⟨d.toNat, by rw [he], Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩))⟩
    rcases hw' with rfl | rfl <;> norm_num at hcut <;> linarith only [hd', he', hcut]
  · let D := (d/4).toNat
    have he : d = 4*(D : ℤ) := by dsimp [D]; omega
    have he' : (d : ℝ) = 4*(D : ℝ) := by exact_mod_cast he
    refine ⟨D, he ▸ dvd_mul_left _ _, Or.inr (Or.inl ⟨by dsimp [D]; omega, ?_⟩)⟩
    norm_num at hcut
    linarith only [he', hcut]
  · let D := (d/3).toNat
    have he : d = 3*(D : ℤ) := by dsimp [D]; omega
    have he' : (d : ℝ) = 3*(D : ℝ) := by exact_mod_cast he
    refine ⟨D, he ▸ dvd_mul_left _ _, Or.inl ⟨by dsimp [D]; omega, ?_⟩⟩
    norm_num at hcut
    linarith only [he', hcut]
  · let D := (d/8).toNat
    have he : d = 8*(D : ℤ) := by dsimp [D]; omega
    have he' : (d : ℝ) = 8*(D : ℝ) := by exact_mod_cast he
    norm_num at hcut
    have hlt : (D : ℝ) < 3*x := by linarith only [hd', he', hcut]
    refine ⟨D, he ▸ dvd_mul_left _ _, ?_⟩
    rcases hm with hm | hm
    · exact Or.inl ⟨by dsimp [D]; omega, hlt⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by dsimp [D]; omega, hlt⟩))
  · let D := (d/12).toNat
    have he : d = 12*(D : ℤ) := by dsimp [D]; omega
    have he' : (d : ℝ) = 12*(D : ℝ) := by exact_mod_cast he
    refine ⟨D, he ▸ dvd_mul_left _ _, Or.inr (Or.inr (Or.inl ⟨by dsimp [D]; omega, ?_⟩))⟩
    norm_num at hcut
    linarith only [he', hcut]

theorem long_to_D {p d w b u v : ℤ} {x : ℝ}
    (hp : p % 24 = 1) (hd : 300 ≤ d) (hD : d = 24*b - w^2)
    (hw : 1 ≤ w ∧ w ≤ 6) (hcut : (d : ℝ) < (w : ℝ)^2*x)
    (hc : d ∣ p + 6*u^2 - w*u*v + b*v^2) :
    ∃ D : ℕ,
      ((D % 24 = 13 ∧ (D : ℝ) < 3*x) ∨ (D % 24 = 17 ∧ (D : ℝ) < x) ∨
       (D % 24 = 19 ∧ (D : ℝ) < 3*x) ∨ (D % 24 = 23 ∧ (D : ℝ) < 25*x)) ∧
      (∀ q : ℕ, q.Prime → q ∣ D → ∃ y : ℤ, (q : ℤ) ∣ y^2 + 6*p) := by
  obtain ⟨D, hdiv, hres⟩ := split_long hp hd hD hw hcut hc
  have ho : D % 2 = 1 := by
    rcases hres with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  obtain ⟨y, hy⟩ := root_of_odd_divisor hD hc ho hdiv
  refine ⟨D, hres, ?_⟩
  intro q _ hq
  exact ⟨y, (show (q : ℤ) ∣ (D : ℤ) by exact_mod_cast hq).trans hy⟩

end LowerLaw

#print axioms LowerLaw.root_of_odd_divisor
#print axioms LowerLaw.long_to_D
