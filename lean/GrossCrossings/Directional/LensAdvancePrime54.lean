import GrossCrossings.Directional.LensStopFull53
import Mathlib.Data.Nat.Choose.Dvd

/-! # The first prime-power source

For Q = k = p the width is p-1. The only positive Cartan row has
a = 1 and i = 0, and both sides vanish for every list. The divisibility
of the interior entries of Pascal row p gives a signed integral lift.
This argument also works at p = 2.
-/

namespace GrossCrossings.Directional.LensAdvance54

open Finset LensRelative52 LensContradiction47 LensStop53

variable {p : ℕ}

theorem prime_cartan (hp : p.Prime) (f : ℕ → ℤ) : Cartan p p p f := by
  intro a i ha hi
  have hw : width p p = p-1 := by unfold width; omega
  rw [hw] at hi
  have ht := hp.two_le
  have he : a = 1 := by
    by_contra h
    have hm := Nat.mul_le_mul_left (p-1) (show 2 ≤ a by omega)
    omega
  subst a
  rw [Nat.mul_one] at hi
  have he : i = 0 := by omega
  subst i
  rw [hw]
  simp [sum_range_succ _ 1]

theorem prime_system (hp : p.Prime) : System p p p := by
  let g (i : ℕ) : ℤ := (-1 : ℤ)^i * ((p.choose (p-1-i) / p : ℕ) : ℤ)
  refine ⟨fun _ => 0,g,prime_cartan hp _,prime_cartan hp _,?_⟩
  intro i hi
  unfold width at hi
  have hd : p ∣ p.choose (p-1-i) := hp.dvd_choose_self (by omega) (by omega)
  unfold Lift g
  rw [sub_zero,mul_left_comm,← Nat.cast_mul,Nat.mul_div_cancel' hd]

#print axioms prime_cartan
#print axioms prime_system

end GrossCrossings.Directional.LensAdvance54
