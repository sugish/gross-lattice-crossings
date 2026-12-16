import GrossCrossings.Directional.DelayFourth
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Residue 23 and the first three fourth-order candidates

All 23 residues of r, including zero, are tested in the kernel.
The input identities for q and p are cleared of denominators.
No primality, parity or range restrictions are needed.
-/

namespace GrossCrossings.Directional.DelayResidue23

private def qValue (r : ZMod 23) : ZMod 23 :=
  2 * (13*r^4 + 2*r^2 - 3)

private def pValue (r t D : ZMod 23) : ZMod 23 :=
  6 * (12*(qValue r)^2 + 4*(r+t-D)*qValue r - (r+t)^2)

private theorem eliminate {r t D q p : ZMod 23}
    (hq : 12*q = 13*r^4 + 2*r^2 - 3)
    (hp : 4*p = 12*q^2 + 4*(r+t-D)*q - (r+t)^2) :
    p = pValue r t D := by
  have h₁ : (2:ZMod 23)*12 = 1 := by decide +kernel
  have h₂ : (6:ZMod 23)*4 = 1 := by decide +kernel
  have h : qValue r = q := by
    rw [qValue,← hq,← mul_assoc,h₁,one_mul]
  rw [pValue,h,← hp,← mul_assoc,h₂,one_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem table : ∀ r : ZMod 23,
    pValue r 1 8 ≠ 5 ∧ pValue r (-1) 4 ≠ 5 ∧
    (pValue r 1 12 = 5 ↔ r = 11) ∧ (pValue r 1 8 = 22 ↔ r = 5) := by
  decide +kernel

/-- The cases are stated as implications so the same two equations
serve for every choice of the parameters. -/
theorem cases_mod {r t D q p : ZMod 23}
    (hq : 12*q = 13*r^4 + 2*r^2 - 3)
    (hp : 4*p = 12*q^2 + 4*(r+t-D)*q - (r+t)^2) :
    (t = 1 → D = 8 → p ≠ 5) ∧
    (t = -1 → D = 4 → p ≠ 5) ∧
    (t = 1 → D = 12 → (p = 5 ↔ r = 11)) ∧
    (t = 1 → D = 8 → (p = 22 ↔ r = 5)) := by
  rw [eliminate hq hp]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := table r
  refine ⟨?_,?_,?_,?_⟩ <;> rintro rfl rfl
  · exact h₁
  · exact h₂
  · exact h₃
  exact h₄

variable {r t D q p B : ℤ}

/-- Integer input, including either signed value of t. -/
theorem cases_int (hq : 12*q = 13*r^4 + 2*r^2 - 3)
    (hp : 4*p = 12*q^2 + 4*(r+t-D)*q - (r+t)^2) :
    (t = 1 → D = 8 → (p : ZMod 23) ≠ 5) ∧
    (t = -1 → D = 4 → (p : ZMod 23) ≠ 5) ∧
    (t = 1 → D = 12 → ((p : ZMod 23) = 5 ↔ (r : ZMod 23) = 11)) ∧
    (t = 1 → D = 8 → ((p : ZMod 23) = 22 ↔ (r : ZMod 23) = 5)) := by
  have h₁ := congrArg (fun x : ℤ => (x : ZMod 23)) hq
  have h₂ := congrArg (fun x : ℤ => (x : ZMod 23)) hp
  push_cast at h₁ h₂
  obtain ⟨ha,hb,hc,hd⟩ := cases_mod h₁ h₂
  exact ⟨fun ht hD => ha (by simp [ht]) (by simp [hD]),
    fun ht hD => hb (by simp [ht]) (by simp [hD]),
    fun ht hD => hc (by simp [ht]) (by simp [hD]),
    fun ht hD => hd (by simp [ht]) (by simp [hD])⟩

theorem sharp_residue (he : 23*B = 8*p+121) : (p : ZMod 23) = 5 := by
  have h : (23:ℤ) ∣ p-5 := by
    refine ⟨3*B-p-16,?_⟩
    linear_combination -3*he
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (p-5) 23).mpr h
  push_cast at hz
  exact sub_eq_zero.mp hz

/-- At equality in the 121 correction the first two candidates are
excluded, and the third would require r = 11 modulo 23. -/
theorem sharp_exclusions (hq : 12*q = 13*r^4 + 2*r^2 - 3)
    (hp : 4*p = 12*q^2 + 4*(r+t-D)*q - (r+t)^2)
    (he : 23*B = 8*p+121) :
    ¬(t = 1 ∧ D = 8) ∧ ¬(t = -1 ∧ D = 4) ∧
      (t = 1 → D = 12 → (r : ZMod 23) = 11) := by
  obtain ⟨h₁,h₂,h₃,_⟩ := cases_int hq hp
  have h := sharp_residue he
  exact ⟨fun ha => h₁ ha.1 ha.2 h,fun ha => h₂ ha.1 ha.2 h,
    fun ht hD => (h₃ ht hD).mp h⟩

open DelayCorrection

/-- Among allowed fourth coefficients the sharp equality forces
at least the third entry. Equality identifies the pair uniquely. -/
theorem sharp_quartic (ha : Allowed t D) (hq : 12*q = 13*r^4 + 2*r^2 - 3)
    (hp : 4*p = 12*q^2 + 4*(r+t-D)*q - (r+t)^2) (he : 23*B = 8*p+121) :
    (245:ℝ)/156 ≤ quartic t D ∧
      (quartic t D = (245:ℝ)/156 ↔ t = 1 ∧ D = 12) := by
  obtain ⟨h₁,h₂,_⟩ := sharp_exclusions hq hp he
  have hl : 245 ≤ -249-130*t+52*D := by
    rcases allowed_iff.mp ha with ⟨i,ht,hD⟩|⟨i,ht,hD⟩ <;> omega
  have hR : (245:ℝ) ≤ ((-249-130*t+52*D : ℤ) : ℝ) := by exact_mod_cast hl
  rw [← quartic_scale] at hR
  refine ⟨by linarith only [hR],?_⟩
  have hv : quartic 1 12 = (245:ℝ)/156 := by norm_num [quartic]
  rw [← hv]
  exact quartic_unique ha (by norm_num [Allowed])

theorem sharp_quartic_residue (ha : Allowed t D) (hq : 12*q = 13*r^4 + 2*r^2 - 3)
    (hp : 4*p = 12*q^2 + 4*(r+t-D)*q - (r+t)^2) (he : 23*B = 8*p+121)
    (hv : quartic t D = (245:ℝ)/156) : (r : ZMod 23) = 11 := by
  obtain ⟨ht,hD⟩ := (sharp_quartic ha hq hp he).2.mp hv
  exact (sharp_exclusions hq hp he).2.2 ht hD

end GrossCrossings.Directional.DelayResidue23
