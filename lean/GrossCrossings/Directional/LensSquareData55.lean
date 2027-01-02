import GrossCrossings.Directional.LensAdvanceSelected54

/-! # Integer lifts at the square exponent

A single recurrence supplies both lists. The second list is the first
one shifted by p, so the same flatness condition applies to both.
-/

namespace GrossCrossings.Directional.LensSquare55

open LensStop53 LensRelative52 LensContradiction47

def Flat (p : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ i, ¬ p ∣ i → red p f (i+(p-1)) = red p f i

def d (p n : ℕ) : ℤ := (-1:ℤ)^(n-1) * (((p^2).choose n / p : ℕ) : ℤ)

private def seed (p i : ℕ) : ℤ :=
  if 1 < p ∧ p-1 ≤ i then
    seed p (i-(p-1)) + d p (i-(p-1))
  else 0
termination_by i
decreasing_by omega

private theorem seed_step {p : ℕ} (hp : p.Prime) (i : ℕ) :
    seed p (i+(p-1)) = seed p i + d p i := by
  rw [seed, if_pos ⟨hp.one_lt, by omega⟩, Nat.add_sub_cancel]

/-- At `Q = k = p²` the only modular input needed to lift both lists
is vanishing of the increments away from the multiples of `p`. -/
theorem data {p : ℕ} (hp : p.Prime)
    (hd : ∀ n, ¬ p ∣ n → (d p n : ZMod p) = 0) :
    ∃ f g : ℕ → ℤ, Flat p f ∧ Flat p g ∧
      ∀ i < width (p^2) (p^2), Lift p (p^2-1) (p^2) f g i := by
  have hf : Flat p (seed p) := by
    intro i hi
    unfold red
    rw [seed_step hp, Int.cast_add, hd i hi, add_zero]
  refine ⟨seed p, (fun i => seed p (i+p)), hf, ?_, ?_⟩
  · intro i hi
    change red p (seed p) (i+(p-1)+p) = red p (seed p) (i+p)
    rw [Nat.add_right_comm i (p-1) p]
    apply hf
    intro h
    exact hi (by simpa only [Nat.add_sub_cancel] using Nat.dvd_sub h (dvd_refl p))
  · intro i hi
    have hlt : i+1 < p^2 := by unfold width at hi; omega
    have hdvd : p ∣ (p^2).choose (i+1) := hp.dvd_choose_pow (Nat.succ_ne_zero _) hlt.ne
    have hcomb : (p^2).choose (p^2-1-i) = (p^2).choose (i+1) := by
      rw [show p^2-1-i = p^2-(i+1) by omega, Nat.choose_symm hlt.le]
    dsimp only [Lift]
    rw [show i+p = i+1+(p-1) by have := hp.two_le; omega, seed_step hp,
      add_sub_cancel_left, d, Nat.add_sub_cancel, hcomb, mul_left_comm,
      ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]

#print axioms data

end GrossCrossings.Directional.LensSquare55
