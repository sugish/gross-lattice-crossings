import GrossCrossings.Directional.LensConeModel59

/-! # Projection and fiber norm in the two-disk quotient

The coordinate change on the fiber is multiplication by a product
of unit scalars. Forgetting the vector and taking its norm therefore
both descend continuously, including at either cone vertex.
-/

noncomputable section

namespace GrossCrossings.Directional.LensCone59

open LensSphere31

def projection (p n K : ℕ) [NeZero p] : Total p n K → Disk p n :=
  Quot.lift (fun w : Dom n × E K => Quot.mk (baseRel p) w.1) (by
    rintro w w' ⟨a,b,h,_⟩
    exact Quot.sound ⟨a,b,h⟩)

def size (p n K : ℕ) [NeZero p] : Total p n K → ℝ :=
  Quot.lift (fun w : Dom n × E K => ‖w.2‖) (by
    rintro w w' ⟨a,b,h,he⟩
    rw [he, norm_smul, norm_mul, h.2.2.1, h.2.2.2.1, one_mul, one_mul])

@[simp] theorem projection_mk (p : ℕ) [NeZero p] {n K : ℕ} (w : Dom n × E K) :
    projection p n K (Quot.mk _ w) = Quot.mk (baseRel p) w.1 := rfl

@[simp] theorem size_mk (p : ℕ) [NeZero p] {n K : ℕ} (w : Dom n × E K) :
    size p n K (Quot.mk _ w) = ‖w.2‖ := rfl

theorem continuous_projection (p n K : ℕ) [NeZero p] : Continuous (projection p n K) := by
  unfold projection
  apply continuous_quot_lift
  exact continuous_quot_mk.comp continuous_fst

theorem continuous_size (p n K : ℕ) [NeZero p] : Continuous (size p n K) := by
  unfold size
  apply continuous_quot_lift
  exact continuous_snd.norm

#print axioms continuous_projection
#print axioms continuous_size

end GrossCrossings.Directional.LensCone59
