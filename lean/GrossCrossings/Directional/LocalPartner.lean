import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Local factors of the primitive partner density

At an odd prime the parity restrictions place no constraint on the three
residues. The counts and weighted averages below hold over every prime field.
They concern a single residue space and do not assert equidistribution in boxes.
-/

namespace GrossCrossings.Directional.LocalPartner

open Finset
abbrev Block (p : ℕ) := ZMod p × ZMod p × ZMod p

variable {p : ℕ} [Fact p.Prime]

/-- Coordinates in the order (a,b,u). -/
def det (x : Block p) : ZMod p := x.1 * x.2.1 - x.2.2 ^ 2

def singular (p : ℕ) [Fact p.Prime] : Finset (Block p) :=
  univ.filter (fun x => det x = 0)

private def encode (x : Block p) : ZMod p × ZMod p :=
  (x.1, if x.1 = 0 then x.2.1 else x.2.2)

private def decode (v : ZMod p × ZMod p) : Block p :=
  if v.1 = 0 then (0, v.2, 0) else (v.1, v.2^2/v.1, v.2)

/-- On a=0 the free coordinate is b. On a≠0 it is u. -/
theorem card_singular (p : ℕ) [Fact p.Prime] : (singular p).card = p^2 := by
  have h : (singular p).card = (univ : Finset (ZMod p × ZMod p)).card := by
    refine card_bij' (fun x _ => encode x) (fun v _ => decode v)
      (fun _ _ => mem_univ _) ?_ ?_ ?_
    · rintro ⟨a,u⟩ _
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      by_cases ha : a = 0
      · simp [decode, ha, det]
      · simp [decode, ha, det, mul_div_cancel₀]
    · rintro ⟨a,b,u⟩ hv
      have he := (mem_filter.mp hv).2
      change a*b-u^2 = 0 at he
      by_cases ha : a = 0
      · have hu : u = 0 := by simpa [ha] using he
        simp [decode, encode, ha, hu]
      · have hb : u^2/a = b := (div_eq_iff ha).mpr
          ((sub_eq_zero.mp he).symm.trans (mul_comm _ _))
        simp [decode, encode, ha, hb]
    · rintro ⟨a,u⟩ _
      by_cases ha : a = 0 <;> simp [decode, encode, ha]
  simpa [Fintype.card_prod, ZMod.card, sq] using h

/-- The only locally nonprimitive residue is the zero triple. -/
theorem card_nonprimitive (p : ℕ) [Fact p.Prime] :
    ((singular p).filter (fun x => x.1 = 0 ∧ x.2.1 = 0 ∧ x.2.2 = 0)).card = 1 := by
  have h : (singular p).filter (fun x => x.1 = 0 ∧ x.2.1 = 0 ∧ x.2.2 = 0) =
      {(0 : Block p)} := by
    ext ⟨a,b,u⟩
    rw [mem_filter]
    simp only [mem_singleton,
      show (0 : Block p) = (0,0,0) by rfl, Prod.mk.injEq]
    constructor
    · exact fun h => h.2
    · rintro ⟨rfl,rfl,rfl⟩
      exact ⟨mem_filter.mpr ⟨mem_univ _, show (0:ZMod p)*0-0^2 = 0 by simp⟩, rfl, rfl, rfl⟩
  rw [h, card_singleton]

/-- Primitive residues on the determinant cone. -/
theorem card_primitive_singular (p : ℕ) [Fact p.Prime] :
    ((singular p).erase 0).card = p^2 - 1 := by
  have h : (0 : Block p) ∈ singular p := mem_filter.mpr
    ⟨mem_univ _, show (0:ZMod p)*0-0^2 = 0 by simp⟩
  rw [card_erase_of_mem h, card_singular]

noncomputable section

/-- Weight for primitivity, coprimality to D, and φ(E)/E at one prime. -/
def weight (D : ℕ) (x : Block p) : ℝ :=
  if x = 0 then 0 else
    if det x = 0 then (if p ∣ D then 0 else 1 - 1/(p:ℝ)) else 1

/-- The cone incurs the coprimality or totient loss. The origin then
loses any weight still present. -/
theorem weight_sum (p D : ℕ) [Fact p.Prime] :
    ∑ x : Block p, weight D x =
      let L : ℝ := if p ∣ D then 1 else 1 / (p:ℝ)
      (p:ℝ)^3 - (p:ℝ)^2 * L - (1-L) := by
  let L : ℝ := if p ∣ D then 1 else 1/(p:ℝ)
  have hw (x : Block p) : weight D x = 1 - (if det x = 0 then L else 0)
      - (if x = 0 then 1-L else 0) := by
    by_cases hx : x = 0
    · simp [hx, weight, det]
    by_cases hd : det x = 0 <;> by_cases hp : p ∣ D <;> simp [weight, hx, hd, hp, L]
  have hc : ∑ x : Block p, (if det x = 0 then L else 0) = (p:ℝ)^2*L := by
    rw [← sum_filter]
    change ∑ _x ∈ singular p, L = _
    rw [sum_const, card_singular, nsmul_eq_mul, Nat.cast_pow]
  simp_rw [hw]
  rw [sum_sub_distrib, sum_sub_distrib, hc]
  simp [Block, Fintype.card_prod, ZMod.card, L, pow_succ, mul_assoc]

/-- Exact normalized local average, also when the prime divides D. -/
theorem local_factor (p D : ℕ) [hp : Fact p.Prime] :
    (∑ x : Block p, weight D x) / (p:ℝ)^3 =
      if p ∣ D then 1 - 1/(p:ℝ)
      else 1 - 1/(p:ℝ)^2 - 1/(p:ℝ)^3 + 1/(p:ℝ)^4 := by
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [weight_sum]
  by_cases h : p ∣ D <;> simp only [h, if_true, if_false] <;> field_simp <;> ring

end

end GrossCrossings.Directional.LocalPartner
