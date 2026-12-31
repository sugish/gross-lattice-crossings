import GrossCrossings.Directional.LensFrame31
import GrossCrossings.Directional.LensPlan31
import GrossCrossings.Directional.LensPrime31

/-!
# A conditional constant interval for scalar lens spaces

The two inputs are the existence of an equivariant frame on the largest sphere
and the Farber–Grant lower bound. The frame gives the same upper bound on all
smaller spheres. The middle coefficient in row `p - 1` supplies a matching
lower bound throughout the upper half of this range.
-/

namespace GrossCrossings.Directional.LensProfile31

open GrossCrossings.Directional.LensSphere31

/-- Reduced topological complexity in real dimension `2 * m + 1`. -/
noncomputable def T (p m : ℕ) [NeZero p] : ℕ∞ := LensTC30.tc (L p (m + 1))

/-- Existence of a rank `p` equivariant frame on the unit sphere in complex dimension `p`. -/
def HasFrame (p : ℕ) [NeZero p] : Prop :=
  ∃ ρ : S p → ((Fin p → ℂ) ≃ₗ[ℂ] (Fin p → ℂ)),
    Continuous (fun z : S p × (Fin p → ℂ) => ρ z.1 z.2) ∧
    Continuous (fun z : S p × (Fin p → ℂ) => (ρ z.1).symm z.2) ∧
    ∀ (a : C p) x v, ρ (a • x) v = (a.val : ℂ) • ρ x v

/-- The Farber–Grant lower bound used here, in the reduced convention. -/
def FarberGrant (p : ℕ) [NeZero p] : Prop :=
  ∀ m k : ℕ, k ≤ m → ¬p ∣ (2 * k).choose k → ((4 * k + 1 : ℕ) : ℕ∞) ≤ T p m

variable {p : ℕ} [NeZero p]

theorem upper (hp : p.Prime) (ho : Odd p) (hF : HasFrame p) {m : ℕ} (hhi : m ≤ p - 1) :
    T p m ≤ ((2 * p - 1 : ℕ) : ℕ∞) := by
  obtain ⟨ρ, hρ, hi, he⟩ := hF
  obtain ⟨w, hw⟩ := LensPrime31.exists_ne_one hp
  have hle : m + 1 ≤ p := by
    have := hp.pos
    omega
  exact LensPlan31.from_frame ho w hw ρ hρ hi he hp.pos hle

theorem lower (hp : p.Prime) (ho : Odd p) (hG : FarberGrant p) {m : ℕ}
    (hlo : (p - 1) / 2 ≤ m) : ((2 * p - 1 : ℕ) : ℕ∞) ≤ T p m := by
  obtain ⟨j, hj⟩ := ho
  have hmid : 2 * ((p - 1) / 2) = p - 1 := by omega
  have hnd : ¬p ∣ (2 * ((p - 1) / 2)).choose ((p - 1) / 2) := by
    rw [hmid]
    exact LensPrime31.not_dvd_choose_pred hp
  have h := hG m _ hlo hnd
  rw [show 4 * ((p - 1) / 2) + 1 = 2 * p - 1 by omega] at h
  exact h

/-- The two bounds coincide on the entire interval, including both endpoints. -/
theorem profile (hp : p.Prime) (ho : Odd p) (hF : HasFrame p) (hG : FarberGrant p)
    {m : ℕ} (hlo : (p - 1) / 2 ≤ m) (hhi : m ≤ p - 1) :
    T p m = ((2 * p - 1 : ℕ) : ℕ∞) :=
  le_antisymm (upper hp ho hF hhi) (lower hp ho hG hlo)

/-- In particular the final two adjacent indices have equal reduced complexity. -/
theorem adjacent (hp : p.Prime) (ho : Odd p) (hF : HasFrame p) (hG : FarberGrant p) :
    T p (p - 2) = T p (p - 1) := by
  have := hp.two_le
  exact (profile hp ho hF hG (m := p - 2) (by omega) (by omega)).trans
    (profile hp ho hF hG (m := p - 1) (by omega) le_rfl).symm

#print axioms profile
#print axioms adjacent

end GrossCrossings.Directional.LensProfile31
