import GrossCrossings.Directional.LensConeFiber59
import Mathlib.Tactic.Ring

/-! # Tensor coordinates on the total quotient

A representative uses the product character on its vector coordinate.
To express the actual tensor in the directions x and y one must therefore
conjugate the scalar coefficient. This makes the formula antilinear in the
displayed vector. It does not choose a complex-linear trivialization.
-/

noncomputable section

namespace GrossCrossings.Directional.LensCone59

open LensSphere31
open scoped ComplexConjugate

variable {p n K : ℕ}

/-- The (i,l) coordinate of the tensor in the j-th slot. -/
def rawTensor (j : Fin K) (i l : Fin n) (w : Dom n × E K) : ℂ :=
  conj (w.2 j) * w.1.2.2.1.val i * w.1.2.2.2.val l

theorem rawTensor_smul (j : Fin K) (i l : Fin n) (z : Dom n) (c : ℂ) (v : E K) :
    rawTensor j i l (z,c • v) = conj c * rawTensor j i l (z,v) := by
  change conj (c * v j) * _ * _ = _
  rw [map_mul, rawTensor]
  simp only [mul_assoc]

theorem continuous_rawTensor (j : Fin K) (i l : Fin n) : Continuous (rawTensor j i l) := by
  have hj : Continuous (fun w : Dom n × E K => w.2 j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin K => ℂ) j).comp continuous_snd
  have hi : Continuous (fun w : Dom n × E K => w.1.2.2.1.val i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) i).comp
      (continuous_subtype_val.comp continuous_fst.snd.snd.fst)
  have hl : Continuous (fun w : Dom n × E K => w.1.2.2.2.val l) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) l).comp
      (continuous_subtype_val.comp continuous_fst.snd.snd.snd)
  exact ((Complex.conjCLE.continuous.comp hj).mul hi).mul hl

private theorem nonzero_coord (x : S n) : ∃ i, x.val i ≠ 0 := by
  by_contra! h
  exact ne_zero_of_mem_unit_sphere x (PiLp.ext h)

variable [NeZero p]

/-- Invariance under every allowed change of representative, including the
full circle choices at the two cone vertices. -/
theorem tensor_move (j : Fin K) (i l : Fin n) {w w' : Dom n × E K}
    (h : fiberRel p w w') : rawTensor j i l w = rawTensor j i l w' := by
  obtain ⟨a,b,⟨_,_,ha,hb,_,_,hx,hy⟩,hv⟩ := h
  have hunit : conj (a*b) * (a*b) = 1 := by
    rw [Complex.conj_mul', norm_mul, ha, hb]
    simp
  unfold rawTensor
  rw [hv, hx, hy]
  change _ = conj ((a*b) * w.2 j) * (a * w.1.2.2.1.val i) * (b * w.1.2.2.2.val l)
  rw [map_mul]
  calc
    _ = (conj (a*b) * (a*b)) * (conj (w.2 j) * w.1.2.2.1.val i * w.1.2.2.2.val l) := by
      rw [hunit, one_mul]
    _ = _ := by ring

def tensor (p : ℕ) [NeZero p] (j : Fin K) (i l : Fin n) : Total p n K → ℂ :=
  Quot.lift (rawTensor j i l) (fun _ _ => tensor_move j i l)

@[simp] theorem tensor_mk (p : ℕ) [NeZero p] (j : Fin K) (i l : Fin n) (w : Dom n × E K) :
    tensor p j i l (Quot.mk _ w) = rawTensor j i l w := rfl

theorem continuous_tensor (p : ℕ) [NeZero p] (j : Fin K) (i l : Fin n) :
    Continuous (tensor p j i l) := by
  unfold tensor
  apply continuous_quot_lift
  exact continuous_rawTensor j i l

/-- The full coordinate family detects zero, even above a zero radius. -/
theorem tensor_zero_iff (t : Total p n K) :
    (∀ j i l, tensor p j i l t = 0) ↔ size p n K t = 0 := by
  induction t using Quot.inductionOn with
  | _ w =>
    rw [size_mk, norm_eq_zero]
    constructor
    · intro h
      obtain ⟨i,hi⟩ := nonzero_coord w.1.2.2.1
      obtain ⟨l,hl⟩ := nonzero_coord w.1.2.2.2
      apply PiLp.ext
      intro j
      have hj := h j i l
      rw [tensor_mk, rawTensor] at hj
      have hz := (mul_eq_zero.mp ((mul_eq_zero.mp hj).resolve_right hl)).resolve_right hi
      exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp hz
    · intro h j i l
      rw [tensor_mk, rawTensor, h]
      simp

#print axioms rawTensor_smul
#print axioms tensor_move
#print axioms continuous_tensor
#print axioms tensor_zero_iff

end GrossCrossings.Directional.LensCone59
