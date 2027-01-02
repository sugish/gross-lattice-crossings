import GrossCrossings.Directional.LensConeModel59

/-! # The two rank-one projectors on the disk quotient

The entries of each projector are invariant under the full circle,
including where a radial coordinate is zero. No angular representative
has to be chosen continuously.
-/

noncomputable section

namespace GrossCrossings.Directional.LensCone59

open LensSphere31
open scoped ComplexConjugate

private def entry {n : ℕ} (i j : Fin n) (x : S n) : ℂ :=
  x.val i * conj (x.val j)

private theorem entry_move {n : ℕ} (i j : Fin n) {x x' : S n} {a : ℂ}
    (ha : ‖a‖ = 1) (hx : x'.val = a • x.val) : entry i j x = entry i j x' := by
  unfold entry
  rw [hx]
  change _ = (a * x.val i) * conj (a * x.val j)
  have hu : a * conj a = 1 := by rw [Complex.mul_conj', ha]; simp
  rw [map_mul, mul_mul_mul_comm, hu, one_mul]

private theorem continuous_entry {n : ℕ} (i j : Fin n) : Continuous (entry i j) := by
  have hc (k : Fin n) : Continuous (fun z : S n => z.val k) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) k).comp continuous_subtype_val
  exact (hc i).mul (Complex.conjCLE.continuous.comp (hc j))

def projLeft (p : ℕ) [NeZero p] {n : ℕ} (i j : Fin n) : Disk p n → ℂ :=
  Quot.lift (fun z : Dom n => entry i j z.2.2.1) (by
    rintro z z' ⟨a,b,_,_,ha,_,_,_,hx,_⟩
    exact entry_move i j ha hx)

def projRight (p : ℕ) [NeZero p] {n : ℕ} (i j : Fin n) : Disk p n → ℂ :=
  Quot.lift (fun z : Dom n => entry i j z.2.2.2) (by
    rintro z z' ⟨a,b,_,_,_,hb,_,_,_,hy⟩
    exact entry_move i j hb hy)

@[simp] theorem projLeft_mk (p : ℕ) [NeZero p] {n : ℕ} (i j : Fin n) (z : Dom n) :
    projLeft p i j (Quot.mk _ z) = z.2.2.1.val i * conj (z.2.2.1.val j) := rfl

@[simp] theorem projRight_mk (p : ℕ) [NeZero p] {n : ℕ} (i j : Fin n) (z : Dom n) :
    projRight p i j (Quot.mk _ z) = z.2.2.2.val i * conj (z.2.2.2.val j) := rfl

theorem continuous_projLeft (p : ℕ) [NeZero p] {n : ℕ} (i j : Fin n) :
    Continuous (projLeft p i j) := by
  unfold projLeft
  apply continuous_quot_lift
  exact (continuous_entry i j).comp continuous_snd.snd.fst

theorem continuous_projRight (p : ℕ) [NeZero p] {n : ℕ} (i j : Fin n) :
    Continuous (projRight p i j) := by
  unfold projRight
  apply continuous_quot_lift
  exact (continuous_entry i j).comp continuous_snd.snd.snd

#print axioms continuous_projLeft
#print axioms continuous_projRight

end GrossCrossings.Directional.LensCone59
