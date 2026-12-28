import GrossCrossings.Directional.FullDFT
import GrossCrossings.Directional.BlockUnitLinear

/-!
# Full-denominator completion for a primitive binary block

Both units are constructed over the potentially nonsquarefree modulus.
The coordinate vector is chosen simultaneously for all numerators.
-/

noncomputable section

namespace GrossCrossings.Directional.FullDFT

open Finset ReturnArithmetic

abbrev Vec := ℤ × ℤ

variable {D : ℕ} {a b u i l : ℤ}

def quadratic (D : ℕ) (a b u : ℤ) (v : Vec) : ZMod D :=
  (form a b u v.1 v.2 : ℤ)

def linear (D : ℕ) (a b u i l : ℤ) (v : Vec) : ZMod D :=
  (pairing a b u i l v.1 v.2 : ℤ)

def twoUnit (ho : Odd D) : (ZMod D)ˣ :=
  (show IsUnit (2 : ZMod D) by
    rw [← Nat.cast_two, ZMod.isUnit_iff_coprime]
    exact ho.coprime_two_left).unit

theorem twoUnit_val (ho : Odd D) : (twoUnit ho : ZMod D) = 2 := rfl

theorem unit_lift {x : ℤ} (hx : IsCoprime (D : ℤ) x) :
    ∃ A : (ZMod D)ˣ, (A : ZMod D) = (x : ZMod D) := by
  obtain ⟨c,d,h⟩ := hx
  have ht := congrArg (fun t : ℤ => (t : ZMod D)) h
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
    zero_add, Int.cast_one] at ht
  exact ⟨⟨x,d,(mul_comm _ _).trans ht,ht⟩, rfl⟩

theorem square (hD : minor a b u = D) {A : (ZMod D)ˣ}
    (hA : (A : ZMod D) = (form a b u i l : ℤ)) (v : Vec) :
    (A : ZMod D) * quadratic D a b u v = (linear D a b u i l v)^2 := by
  rw [hA, quadratic, linear, ← Int.cast_mul, ← Int.cast_pow]
  exact (ZMod.intCast_eq_intCast_iff _ _ D).mpr
    (BlockUnit.square_reduction (by rw [hD]) i l v.1 v.2)

variable [NeZero D]

/-- Explicit coordinate and its unit. -/
theorem block_completion (S : Finset Vec) (w : Vec → ℂ) (ho : Odd D)
    (hD : minor a b u = D) {A : (ZMod D)ˣ}
    (hA : (A : ZMod D) = (form a b u i l : ℤ)) (j : (ZMod D)ˣ) :
    coefficient S (quadratic D a b u) w (twoUnit ho) j =
      gauss (twoUnit ho) A j * ∑ r : ZMod D,
        packet S (linear D a b u i l) w r * phase (twoUnit ho) A j r :=
  completion S _ _ w _ _ _ (twoUnit_val ho) (fun v _ => square hD hA v)

/-- All unit frequencies use one and the same packet. -/
theorem primitive_completion (S : Finset Vec) (w : Vec → ℂ) (ho : Odd D)
    (hD : minor a b u = D) (hp : BlockUnit.Primitive a b u) :
    ∃ (i l : ℤ) (A : (ZMod D)ˣ), IsCoprime (D : ℤ) (form a b u i l) ∧
      (A : ZMod D) = (form a b u i l : ℤ) ∧ ∀ j : (ZMod D)ˣ,
      ‖gauss (twoUnit ho) A j‖^2 = (D : ℝ)⁻¹ ∧
      coefficient S (quadratic D a b u) w (twoUnit ho) j =
        gauss (twoUnit ho) A j * ∑ r : ZMod D,
          packet S (linear D a b u i l) w r * phase (twoUnit ho) A j r := by
  obtain ⟨i,l,he⟩ := BlockUnit.exists_unit hp ho
  obtain ⟨A,hA⟩ := unit_lift he
  exact ⟨i,l,A,he,hA,fun j => ⟨gauss_sq _ _ _ (twoUnit_val ho),
    block_completion S w ho hD hA j⟩⟩

end GrossCrossings.Directional.FullDFT
