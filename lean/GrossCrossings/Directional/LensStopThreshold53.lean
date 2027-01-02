import GrossCrossings.Directional.LensStopConvolution53
import GrossCrossings.Directional.LensStopLift53
import GrossCrossings.Directional.LensStopRows53
import GrossCrossings.Directional.LensStopLeft53

/-! # The last obstruction from the selected coefficient equations

For every odd prime and every exponent at least three, the obstructed rank
is the greatest rank at which the system can fail to have a solution.
A solution to these equations does not construct a section.
-/

namespace GrossCrossings.Directional.LensStop53

open LensRelative52 LensContradiction47 LensTwoCarriesGeneral47
variable {p A k s : ℕ}

theorem size (_hp : p.Prime) (h3 : 3 ≤ p) (hA : 3 ≤ A) :
    2*p^(A-1) ≤ p^A := by
  calc
    _ ≤ p*p^(A-1) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ A)]

theorem parameter (hp : p.Prime) (h3 : 3 ≤ p) (hA : 3 ≤ A) (hk : K p A < k) :
    ∃ s, p^(A-1) ≤ s + (p-1) ∧ k = 2*(p^A-p^(A-1))+s+1 := by
  have h := size hp h3 hA
  have h' : p ≤ p^(A-1) := Nat.le_self_pow (by omega) _
  unfold K at hk
  exact ⟨k-2*(p^A-p^(A-1))-1, by omega, by omega⟩

theorem vanish (hp : p.Prime) (h3 : 3 ≤ p) (hA : 3 ≤ A)
    (hs : p^(A-1) ≤ s+(p-1)) : Vanish p (p^A) (p^(A-1)) s :=
  fun _ _ ha hi => ⟨left_zero hp h3 hA hs ha hi, right_zero hp h3 hs ha hi⟩

def scale (p A : ℕ) : ℕ := (2*(p^A-p^(A-1))).choose (p^A-p^(A-1)) / p

/-- Keep the same first row even after the integral lift. -/
theorem construct (hp : p.Prime) (h3 : 3 ≤ p) (hA : 3 ≤ A) (s : ℕ) :
    let P := p^(A-1)
    let N := 2*(p^A-P)+s+1
    let f := signed (scale p A) P s
    ∃ g : ℕ → ℤ, red p g = red p f ∧
      ∀ i < width (p^A) N, Lift p (p^A-1) N f g i := by
  dsimp only
  apply correct_second
  intro i hi
  have h := size hp h3 hA
  unfold width at hi
  rw [scale, Nat.mul_div_cancel' (central_dvd hp h3 hA)]
  exact mixed hp h3 hA (by omega)

theorem above (hp : p.Prime) (h3 : 3 ≤ p) (hA : 3 ≤ A) (hk : K p A < k) :
    Coefficients p (p^A) k := by
  obtain ⟨s,hs,rfl⟩ := parameter hp h3 hA hk
  obtain ⟨g,hg,hl⟩ := construct hp h3 hA s
  have hf := rows hp h3 (size hp h3 hA) (vanish hp h3 hA hs) (scale p A)
  exact ⟨_,g,hf,by unfold Rows at hf ⊢; rw [hg]; exact hf,hl⟩

theorem last_failure (hp : p.Prime) (h3 : 3 ≤ p) (hA : 3 ≤ A) :
    IsGreatest {k | ¬ Coefficients p (p^A) k} (K p A) := by
  refine ⟨no_coefficients hp h3 hA, ?_⟩
  intro k hk
  exact le_of_not_gt (fun h => hk (above hp h3 hA h))

theorem five : ¬ Coefficients 5 125 221 ∧ ∀ k ≥ 222, Coefficients 5 125 k := by
  have hp : Nat.Prime 5 := by decide
  exact ⟨no_coefficients (A := 3) hp (by decide) le_rfl,
    fun _ h => above (A := 3) hp (by decide) le_rfl h⟩

end GrossCrossings.Directional.LensStop53
