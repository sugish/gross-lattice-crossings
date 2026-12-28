import GrossCrossings.Directional.MixedMoment
import GrossCrossings.Directional.ReturnArithmetic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Two principal blocks of a ternary matrix

The two congruences in (T2) and the finite residue count for the odd
Euler factors in (R1). The moving-box asymptotic is a paper argument.
-/

namespace GrossCrossings.Directional.PermutationGap

open ReturnArithmetic Finset

private theorem congruence {a b u x y l n : ℤ}
    (hl : 2 ∣ l) (h : det3 a b u x y l = 2 * n) :
    n + form a b u x y / 2 ≡ 0 [ZMOD minor a b u] := by
  obtain ⟨s, rfl⟩ := hl
  rw [expansion] at h
  have he : form a b u x y = 2 * (minor a b u * s - n) := by
    linarith only [h]
  have hf : form a b u x y / 2 = minor a b u * s - n := by omega
  rw [hf, Int.modEq_iff_dvd]
  exact ⟨-s, by ring⟩

/-- Swapping coordinates 2 and 3 gives the same half-determinant and
two simultaneous congruences, regardless of the gcd of the minors. -/
theorem swap_congruences {a b u x y l n : ℤ}
    (hb : 2 ∣ b) (hl : 2 ∣ l) (h : det3 a b u x y l = 2 * n) :
    det3 a l x u y b = 2 * n ∧
    n + form a b u x y / 2 ≡ 0 [ZMOD minor a b u] ∧
    n + form a l x u y / 2 ≡ 0 [ZMOD minor a l x] := by
  have h' : det3 a l x u y b = 2 * n := by
    rw [← h, expansion, expansion]
    exact (MixedMoment.swap_identity a b u x y l).symm
  exact ⟨h', congruence hl h, congruence hb h'⟩

/-- The coordinates are the common entry a and the two remaining
pairs (b,u) and (l,x). The sixth entry y is unrestricted. -/
abbrev Residues (p : ℕ) := ZMod p × (ZMod p × ZMod p) × (ZMod p × ZMod p)

/-- Neither leading block vanishes modulo p. -/
def allowed (p : ℕ) [NeZero p] : Finset (Residues p) :=
  univ.filter fun z =>
    ¬(z.1 = 0 ∧ z.2.1 = (0,0)) ∧ ¬(z.1 = 0 ∧ z.2.2 = (0,0))

/-- Inclusion-exclusion, in additive form to avoid truncated subtraction. -/
theorem allowed_card (p : ℕ) [NeZero p] :
    (allowed p).card + 2 * p ^ 2 = p ^ 5 + 1 := by
  let L : Finset (Residues p) := {0} ×ˢ ({(0,0)} ×ˢ univ)
  let R : Finset (Residues p) := {0} ×ˢ (univ ×ˢ {(0,0)})
  have hgood : allowed p = univ \ (L ∪ R) := by
    ext z
    simp only [allowed, mem_filter, mem_univ, true_and, mem_sdiff, mem_union,
      L, R, mem_product, mem_singleton, and_true, not_or]
  have hboth : L ∩ R = {(0,(0,0),(0,0))} := by
    ext ⟨a,b,c⟩
    simp only [L, R, mem_inter, mem_product, mem_singleton, mem_univ, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb, _⟩, _, _, hc⟩
      exact ⟨ha, hb, hc⟩
    · rintro ⟨ha, hb, hc⟩
      exact ⟨⟨ha, hb, trivial⟩, ha, trivial, hc⟩
  have hL : L.card = p ^ 2 := by simp [L, ZMod.card, pow_two]
  have hR : R.card = p ^ 2 := by simp [R, ZMod.card, pow_two]
  have hu : (univ : Finset (Residues p)).card = p ^ 5 := by
    simp [Residues, ZMod.card]
    ring
  have h₁ := card_union_add_card_inter L R
  rw [hboth, card_singleton, hL, hR] at h₁
  have h₂ := card_sdiff_add_card_eq_card (subset_univ (L ∪ R))
  rw [← hgood, hu] at h₂
  omega

/-- The five-coordinate local probability, used for odd primes in (R1). -/
theorem local_density (p : ℕ) [NeZero p] :
    ((allowed p).card : ℚ) / (p : ℚ)^5 =
      1 - 2 / (p : ℚ)^3 + 1 / (p : ℚ)^5 := by
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  have he : ((allowed p).card : ℚ) + 2 * (p : ℚ)^2 = (p : ℚ)^5 + 1 := by
    exact_mod_cast allowed_card p
  field_simp
  linarith only [he]

end GrossCrossings.Directional.PermutationGap
