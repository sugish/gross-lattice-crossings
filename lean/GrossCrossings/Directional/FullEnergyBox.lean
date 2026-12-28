import GrossCrossings.Directional.FullEnergyBound
import GrossCrossings.Directional.FullDFTSource

/-!
# The actual dual box

Pass from the integral square with radius V to the exact box in the
finite difference calculation. The Bézout identity is a consequence
of the block primitivity hypothesis.
-/

namespace GrossCrossings.Directional.FullEnergyScale
open Finset FullDFT ReturnArithmetic

theorem bezout {a b u : ℤ} (hp : BlockUnit.Primitive a b u) :
    ∃ i j k : ℤ, i*a + j*b + k*u = 1 := by
  let d : ℤ := Int.gcd a b
  have hg : Int.gcd d u = 1 := by
    change d.natAbs.gcd u.natAbs = 1
    rw [show d = ↑(Int.gcd a b) by rfl,Int.natAbs_natCast]
    exact hp
  have he := Int.gcd_eq_gcd_ab d u
  rw [hg,Nat.cast_one] at he
  have hd : d = a * Int.gcdA a b + b * Int.gcdB a b := Int.gcd_eq_gcd_ab a b
  refine ⟨Int.gcdA a b * Int.gcdA d u,Int.gcdB a b * Int.gcdA d u,Int.gcdB d u,?_⟩
  linear_combination -he - Int.gcdA d u * hd

theorem energy_box {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b u : ℤ}, BlockUnit.Primitive a b u →
      0 < minor a b u → ∀ {V : ℝ}, 1 ≤ V → V^2 ≤ (a:ℝ) →
      (energy a b u (box V) : ℝ) ≤ C * V^(4+ε) := by
  obtain ⟨C,hC,hE⟩ := FullEnergy.budget_subpower hε
  refine ⟨C,hC,?_⟩
  intro a b u hp hd V hv ha
  have hh : 1 ≤ ⌊V⌋ := Int.le_floor.mpr (by simpa using hv)
  let v := ⌊V⌋.toNat
  have hv' : 0 < v := by unfold v; omega
  have he : (v:ℤ) = ⌊V⌋ := Int.toNat_of_nonneg (by omega)
  have hvv : (v:ℝ) ≤ V := by
    rw [← Int.cast_natCast,he]
    exact Int.floor_le V
  have ha' : (v:ℤ)^2 ≤ a := by
    exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg v) hvv 2).trans ha
  have ha₀ : 0 < a := lt_of_lt_of_le (by positivity) ha'
  have hb : 0 < b := by
    unfold minor at hd
    exact pos_of_mul_pos_right (by linarith only [hd,sq_nonneg u] : 0 < a*b) ha₀.le
  have hW (x : Vec) (hx : x ∈ box V) : FullEnergy.inBox v x := by
    rw [box,mem_product,mem_Icc,mem_Icc,← abs_le,← abs_le] at hx
    rwa [FullEnergy.inBox,he]
  have hk : energy a b u (box V) ≤ FullEnergy.budget v :=
    FullEnergy.energy hv' ha' hb hd (bezout hp) (box V) hW
  exact (Nat.cast_le.mpr hk).trans ((hE v hv').trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hvv (by positivity)) hC.le))

end GrossCrossings.Directional.FullEnergyScale
