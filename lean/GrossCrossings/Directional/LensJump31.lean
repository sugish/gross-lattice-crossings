import GrossCrossings.Directional.LensDiffPlan31
import GrossCrossings.Directional.LensFrequent31

/-!
# Unbounded jumps in reduced TC, with the geometric inputs displayed

The lower bound uses Farber–Grant. The upper bound goes from filtered Euler
data to an equivariant sphere map and then to open sets and actual planners.
In particular no jump or unboundedness hypothesis is imposed on TC.
-/

namespace GrossCrossings.Directional.LensJump31

open LensData31 LensProfile31

variable {p : ℕ} [NeZero p]

/-- Complexity just before the prime power, from the balanced filtration. -/
theorem before (hp : p.Prime) (ho : Odd p) (hD : Layers p)
    {a : ℕ} (ha : 1 ≤ a) :
    T p (p ^ a - 1) ≤ ((2 * (2 * p ^ a - (1 + (a / 2) * (p - 1))) - 1 : ℕ) : ℕ∞) := by
  have h3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨j, hj⟩ := ho
    omega
  obtain ⟨D⟩ := hD a ha
  have hd := D.difference hp h3 ha (by omega) (by omega) le_rfl
  have hc := (LensGrowth31.dimensions h3 ha).1
  unfold T
  rw [Nat.sub_add_cancel (Nat.pow_pos hp.pos)]
  exact LensDiffPlan31.from_difference hp ho (by omega) hd

/-- Additive form avoids subtraction in the extended naturals. -/
theorem gap (hp : p.Prime) (ho : Odd p) (hD : Layers p) (hG : FarberGrant p)
    {a : ℕ} (ha : 1 ≤ a) :
    T p (p ^ a - 1) + ((2 * ((a / 2) * (p - 1)) + 4 : ℕ) : ℕ∞) ≤ T p (p ^ a) := by
  have h3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨j, hj⟩ := ho
    omega
  have hc := (LensGrowth31.dimensions h3 ha).1
  refine le_trans (add_le_add (before hp ho hD ha) le_rfl) ?_
  rw [← Nat.cast_add, show 2 * (2 * p ^ a - (1 + (a / 2) * (p - 1))) - 1 +
      (2 * ((a / 2) * (p - 1)) + 4) = 4 * p ^ a + 1 by omega]
  exact hG _ _ le_rfl (LensPrime31.not_dvd_choose_pow hp h3 a)

/-- For a fixed prime, every jump threshold is exceeded beyond every cutoff. -/
theorem unbounded (hp : p.Prime) (ho : Odd p) (hD : Layers p) (hG : FarberGrant p)
    (N M : ℕ) : ∃ a : ℕ, 1 ≤ a ∧ N < p ^ a ∧
      T p (p ^ a - 1) + M < T p (p ^ a) := by
  have h3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨j, hj⟩ := ho
    omega
  refine LensFrequent31.frequently h3 (fun m => T p m) (fun _ ha => gap hp ho hD hG ha) ?_ N M
  intro a ha
  exact (lt_of_le_of_lt (before hp ho hD ha) (WithTop.coe_lt_top _)).ne

theorem flat_and_unbounded (hp : p.Prime) (ho : Odd p) (hF : HasFrame p)
    (hD : Layers p) (hG : FarberGrant p) :
    T p (p - 2) = T p (p - 1) ∧
      ∀ N M : ℕ, ∃ a : ℕ, 1 ≤ a ∧ N < p ^ a ∧ T p (p ^ a - 1) + M < T p (p ^ a) :=
  ⟨adjacent hp ho hF hG, unbounded hp ho hD hG⟩

#print axioms before
#print axioms gap
#print axioms unbounded
#print axioms flat_and_unbounded

end GrossCrossings.Directional.LensJump31
