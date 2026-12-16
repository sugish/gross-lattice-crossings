import GrossCrossings.Directional.Limits
import GrossCrossings.Directional.ClusterShape

/-!
# Connecting the geometric data to the shape of the spectrum

Two lower estimates concern a vector at the first strict excess H.
A vector off the shortest axis costs at least 4pk/d. If H exceeds d+g
and k is 6 or 7, the shared plane is saturated on both sides and some
vector realizing the excess must lie outside it. This costs at least
4pb/d. These geometric assertions are inputs. The upper bounds continue
to use AxisWitness. Indices at least 8 need no plane saturation input.
-/
open Filter Topology

namespace GrossCrossings.Directional

/-- Reduced data for an axis of any length. -/
structure EntranceData (p H d k b W g l t u : ℤ) : Prop where
  pos : 0 < k
  red : k ≤ b
  cross : W^2 ≤ k^2
  det : d = 4*k*b-W^2
  first : d*g = 4*p*k+t^2
  second : d*l = 4*p*b+u^2
  t_nonneg : 0 ≤ t
  t_le : 2*t ≤ d
  u_le : 4*u^2 ≤ d^2
  minimum : d ≤ g
  witness : AxisWitness H d k g l t
  off_axis : d < H → 4*p*k ≤ d*H
  off_plane : d+g < H → (k = 6 ∨ k = 7) → 4*p*b ≤ d*H

/-- Strengthen ExtremalData at a single maximizing direction. Keep the
same shortest-norm obstruction and supply lift data even at d < 300. -/
def RefinedExtremal (p H : ℕ) [Fact p.Prime] : Prop :=
  ∃ d : ℕ, 0 < d ∧ (d < p → legendreSym p (-(d:ℤ)) ≠ 1) ∧
    ∃ k b W g l t u : ℤ, EntranceData p H d k b W g l t u

theorem RefinedExtremal.extremal {p H : ℕ} [hp : Fact p.Prime]
    (refined : RefinedExtremal p H) : ExtremalData p H := by
  obtain ⟨d, hd, hloc, k,b,W,g,l,t,u,a⟩ := refined
  refine ⟨d,hd,hloc,fun hlong => ⟨k,b,W,g,l,t,u,?_,a.minimum,a.witness⟩⟩
  exact ⟨by exact_mod_cast hp.out.pos, by exact_mod_cast hlong, a.pos, a.red,
    a.cross, a.det, a.first, a.second, a.t_nonneg, a.t_le, a.u_le⟩

variable {p H d k b W g l t u : ℤ}

private theorem EntranceData.t_sq (a : EntranceData p H d k b W g l t u) :
    4*t^2 ≤ d^2 := by
  have hn := a.t_nonneg
  have ht := a.t_le
  linarith only [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ d+2*t by omega)]

/-- No lower bound on the axis length is needed for this volume estimate. -/
theorem EntranceData.volume (a : EntranceData p H d k b W g l t u) (hd : 0 < d) :
    27*d^3 ≤ 256*p^2 := by
  have hr : 3*k^2 ≤ d := by
    linarith only [a.det, a.cross, mul_le_mul_of_nonneg_left a.red a.pos.le]
  have hs : 3*d^2 ≤ 16*p*k := by
    linarith only [a.first, a.t_sq, mul_le_mul_of_nonneg_left a.minimum hd.le]
  have h₀ : 0 ≤ 3*d^2 := by linarith only [sq_nonneg d]
  apply le_of_mul_le_mul_left _ hd
  linarith only [mul_le_mul hs hs h₀ (h₀.trans hs),
    mul_le_mul_of_nonneg_left hr (sq_nonneg p)]

/-- At large indices the global lower bound supplied by the two
completions automatically puts H above the second slope. -/
theorem EntranceData.large_index (a : EntranceData p H d k b W g l t u)
    (hp : 0 < p) (hd : 0 < d) (lower : p ≤ 6*H) (hk : 8 ≤ k) :
    4*p*b ≤ d*H := by
  have hb : 0 ≤ b := a.pos.le.trans a.red
  have hs : 24*b ≤ d := by
    linarith only [a.det, a.cross, mul_le_mul_of_nonneg_left a.red a.pos.le,
        mul_le_mul_of_nonneg_right hk hb]
  linarith only [mul_le_mul_of_nonneg_left hs hp.le, mul_le_mul_of_nonneg_left lower hd.le]

/-- A numerical band with integer width at most 2d² after scaling by d.
The branch H ≤ d+g includes the nonsaturated half-difference case. -/
theorem EntranceData.band (a : EntranceData p H d k b W g l t u)
    (hp : 0 < p) (hd : 0 < d) (lower : p ≤ 6*H) : EntranceBand p H := by
  refine ⟨d, hd, a.volume hd, ?_⟩
  rcases le_or_gt H d with hsmall | hax
  · exact Or.inl hsmall
  right
  rcases le_or_gt H (d+g) with hfirst | hother
  · refine ⟨k,b,W,k,⟨a.pos,a.red,a.cross,a.det,Or.inl rfl⟩,a.off_axis hax,?_⟩
    linarith only [a.first, a.t_sq, sq_nonneg d, mul_le_mul_of_nonneg_left hfirst hd.le]
  have hpair : 6 ≤ k ∧ H ≤ l := by
    have hn := a.t_nonneg
    rcases a.witness with h | h | ⟨_,h⟩ | h
    · omega
    · omega
    · omega
    · exact h
  refine ⟨k,b,W,b,⟨a.pos,a.red,a.cross,a.det,Or.inr ⟨hpair.1,rfl⟩⟩,?_,?_⟩
  · by_cases hk : 8 ≤ k
    · exact a.large_index hp hd lower hk
    · exact a.off_plane hother (by omega)
  · linarith only [a.second, a.u_le, sq_nonneg d, mul_le_mul_of_nonneg_left hpair.2 hd.le]

theorem RefinedExtremal.band {p H : ℕ} [hp : Fact p.Prime]
    (refined : RefinedExtremal p H) (lower : p ≤ 6*H) : EntranceBand p H := by
  obtain ⟨d,hd,_,_,_,_,_,_,_,_,a⟩ := refined
  exact a.band (by exact_mod_cast hp.out.pos) (by exact_mod_cast hd)
    (by exact_mod_cast lower)

/-- The same arithmetic input and covering of types as limits_of_geometry
suffice, with the refined extremal data replacing the earlier data. -/
theorem shape_of_geometry {B : ℕ → ℕ}
    (classes : ∃ P, ∀ p ≥ P, Nat.Prime p → PlaneSupply p)
    (geometry : ∃ P, ∀ p ≥ P, ∀ [Fact (Nat.Prime p)], Covers p (B p) ∧ RefinedExtremal p (B p)) :
    liminf (primeRatio B) throughPrimes = 1/6 ∧
    (primeSpectrum (primeRatio B)).Infinite ∧
    (primeSpectrum (primeRatio B)).Countable ∧
    (∀ t : ℝ, 1/6 < t → Set.Finite (primeSpectrum (primeRatio B) ∩ Set.Ici t)) ∧
    (∀ x : ℝ, 1/6 < x → x ∈ primeSpectrum (primeRatio B) → AxisSlope x) ∧
    (∀ x : ℝ, AccPt x (𝓟 (primeSpectrum (primeRatio B))) ↔ x = 1/6) := by
  obtain ⟨N,hN⟩ := geometry
  obtain ⟨hlim,hmany⟩ := limits_of_geometry (B := B) classes
    ⟨N, fun p hp _ => ⟨(hN p hp).1,(hN p hp).2.extremal⟩⟩
  obtain ⟨P,hP⟩ := classes
  have lower : ∀ p ≥ max P N, ∀ [Fact (Nat.Prime p)], p ≤ 6*B p := by
    intro p hp h
    exact via_plane h.out (hP p (by omega) h.out) (hN p (by omega)).1
  have approx : SlopeApprox (primeRatio B) := by
    apply approximate_bands
    refine ⟨max P N, ?_⟩
    intro p hp h
    let : Fact p.Prime := ⟨h⟩
    exact (hN p (by omega)).2.band (lower p hp)
  have real_lower : ∃ T : ℕ, ∀ p ≥ T, p.Prime → (1/6 : ℝ) ≤ primeRatio B p := by
    refine ⟨max P N, ?_⟩
    intro p hp h
    let : Fact p.Prime := ⟨h⟩
    rw [primeRatio, div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr h.pos), one_mul, mul_comm]
    exact_mod_cast lower p hp
  obtain ⟨hc,hacc⟩ := spectrum_shape approx real_lower hmany
  exact ⟨hlim, hmany.mono (fun _ hx => hx.2), hc, fun _ ht => spectrum_tail approx ht,
    fun _ hx hx' => spectrum_slope approx hx' hx, hacc⟩

end GrossCrossings.Directional
