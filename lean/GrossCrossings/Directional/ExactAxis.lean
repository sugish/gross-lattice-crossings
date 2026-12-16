import GrossCrossings.Directional.AxisBound
import GrossCrossings.Directional.LimitPoints

/-!
Sharp upper estimate in the sieve class. For fixed D, the possible
large term has k = 6 and the third lift has the exact correction 150.
All geometric information is in AxisData and AxisWitness.
-/
namespace GrossCrossings.Directional

variable {D : ℕ} {p d k b W g l t u h : ℤ}

/-- The congruence p ≡ −6 forces the centered third pairing up to sign. -/
theorem axis_six_residue (hD : AxisPrime D) (hmod : (D : ℤ) ∣ p + 6)
    (a : AxisData p D 6 b W g l t u) : u^2 = W^2 := by
  obtain ⟨r,hr⟩ := hmod
  have hd : (300 : ℤ) < D := by exact_mod_cast hD.2.1
  have hdvd : (D : ℤ) ∣ (u-W)*(u+W) := by
    refine ⟨l-4*r*b+1, ?_⟩
    linarith only [a.second, a.det, congrArg (fun x : ℤ => x*b) hr]
  have hw : |W| ≤ 6 := by simpa using sq_le_sq.mp a.cross
  have hu : |2*u| ≤ (D : ℤ) := by
    have hsq : (2*u)^2 ≤ (D : ℤ)^2 := by linarith only [a.u_le]
    simpa only [abs_of_nonneg (show (0 : ℤ) ≤ D by omega)] using sq_le_sq.mp hsq
  rw [abs_le] at hw hu
  rcases (Nat.prime_iff_prime_int.mp hD.1).dvd_or_dvd hdvd with h₁|h₂
  · have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h₁ (by omega)
    rw [show u = W by omega]
  · have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h₂ (by omega)
    rw [show u = -W by omega, neg_sq]

/-- All other configurations lose at least p in the scaled upper bound. -/
theorem axis_gap_or_exact (hD : AxisPrime D) (hmod : (D : ℤ) ∣ p + 6)
    (a : AxisData p d k b W g l t u) (hm : d = D ∨ 2*(D:ℤ) ≤ d)
    (hp : (D:ℤ)*d ≤ p) (w : AxisWitness h d k g l t) :
    6*(D:ℤ)*h ≤ ((D:ℤ)+24)*p ∨
    (d = D ∧ k = 6 ∧ W^2 = 25 ∧ u^2 = 25 ∧ h ≤ l ∧
      6*(D:ℤ)*l = ((D:ℤ)+25)*p+150) := by
  have hD0 : (0 : ℤ) < D := by exact_mod_cast hD.1.pos
  have loose : (k = 6 → (D:ℤ)*W^2 ≤ 18*d) → 6*(D:ℤ)*h ≤ ((D:ℤ)+24)*p := by
    intro hc
    linarith only [axis_bound a hD0 (by decide : (0:ℤ) ≤ 18) hc w, hp]
  by_cases hk : k = 6
  swap
  · exact Or.inl (loose (fun h₆ => (hk h₆).elim))
  subst k
  rcases hm with hd | hd
  swap
  · exact Or.inl (loose (fun _ => by
      linarith only [mul_le_mul_of_nonneg_left a.cross hD0.le, hd]))
  subst d
  have hc : W^2 = 1 ∨ W^2 = 25 := by
    have hres : (D : ℤ) % 24 = 23 := by exact_mod_cast hD.2.2
    have hdet : (D : ℤ) = 24*b-W^2 := by linarith only [a.det]
    have hs : W^2 ≤ 36 := by linarith only [a.cross]
    have := sq_nonneg W
    omega
  rcases hc with h₁ | h₂
  · exact Or.inl (loose (fun _ => by rw [h₁]; linarith only [hD0]))
  have small : 6*(h-D) ≤ p → 6*(D:ℤ)*h ≤ ((D:ℤ)+24)*p := by
    intro hsmall
    linarith only [mul_le_mul_of_nonneg_left hsmall hD0.le, hp, a.prime_pos]
  rcases w with h₃ | h₃ | ⟨h₃,_⟩ | ⟨_,h₃⟩
  · exact Or.inl (small (by linarith only [h₃, a.prime_pos]))
  · exact Or.inl (small (by linarith only [h₃, a.first_bound, hD0]))
  · contradiction
  · have hu := (axis_six_residue hD hmod a).trans h₂
    refine Or.inr ⟨rfl,rfl,h₂,hu,h₃,?_⟩
    have hb : 24*b = (D:ℤ)+25 := by linarith only [a.det, h₂]
    linarith only [a.second, hu, congrArg (fun x : ℤ => x*p) hb]

theorem exact_axis_bound (hD : AxisPrime D) (hmod : (D : ℤ) ∣ p + 6)
    (a : AxisData p d k b W g l t u) (hm : d = D ∨ 2*(D:ℤ) ≤ d)
    (hp : (D:ℤ)*d ≤ p) (w : AxisWitness h d k g l t) :
    6*(D:ℤ)*h ≤ ((D:ℤ)+25)*p+150 := by
  rcases axis_gap_or_exact hD hmod a hm hp w with h₁ | ⟨_,_,_,_,h₂,h₃⟩
  · linarith only [h₁,a.prime_pos]
  · linarith only [h₃, mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (6:ℤ)*D by positivity)]

end GrossCrossings.Directional
